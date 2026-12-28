import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<90 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x3383224f1329100421080201af143c031e0502318a018040200404318a0180411f1805032eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,543) else (0x36ef01083801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a701de0207070a060401872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b24028072103050900,485)) else (if page<3 then (0x199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907033192743b18191f060236da0c44030336da0c35030436e605300f1c050232c542021c570729070401c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c30419100403600197080c04320f070333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f0309050900,579) else (if page<4 then (0x33ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b300c050d00,602) else (0x31b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca074907035b30fc02cd027c071f020f090430a403e10207070a071908035623018703045b34b8020634a83d01a2030501c01f081104030187029032d57a3a050401872f34bb02640708241607070b0231a93001873a07010624080130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f0901319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f090602328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040332a55940241b09180318090101fe0109050310040d0c2501160c01039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e14050a00,606)))) else (if page<8 then (if page<6 then (0x33a31812025a18040849090136de080c030336da150318040236e31309030805020180610f0c034806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c0906032d32bb14020268144c0102150707020f0f0201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f180503030c0903150719070232c62f08060201a008112b090132f003e70718040436de0807091805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050331895001801205070a070401e30d080720050232f003a641071424060301b7280818040230a502f16011012f0f24050900,600) else (if page<7 then (0x80802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e0180601110501018037190c0616010609090402d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e01070204142007051c0b023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f06111108182201820901018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702184b050d00,551) else (0x1b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180802070400,378))) else (if page<9 then (0x35ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c0a0201f730e7754b20030d050a090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d25100804080800,630) else (if page<10 then (0x610104100f020201c02718180701090700019e162ef002a36818180a15690a0161480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e090132d20180610f080c06021b02834e019207090f070333fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f78040201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330a402a301be0230050402a301c0012f0807060232ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060204e12fda01bc241c030904101f030e201018081000,532) else (0x39f0105039b0105300c0222203006040385012120040c0222080136de1110080719060336ef1008071108071f0801594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702058f31bd3b12030b110704379903041701020c070236fb1b0a17030408070a09000180010132a91d4203021010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100f077d0502400103200402020202040301201f020231e8470204300f01090400,386))))) else (if page<16 then (if page<13 then (if page<12 then (0x3d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a0702038c0c41030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152405027c3b18111807083010151c03110d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a2300c02220a0600,452) else (0x397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210c0e00,435)) else (if page<14 then (0x3180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e300e0109180e0700,372) else (if page<15 then (0x180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418090201f62fda02019d230a030c0203020a1005020b067812012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f030204380601500a26262a050104872f8603a9096127060103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a2207108100700,563) else (0x5b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a0806090f09010180403f0a07110e110800,433)))) else (if page<19 then (if page<17 then (0x404020140020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060236e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c110400,513) else (if page<18 then (0x2040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380804150400,450) else (0x31e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c050901400103200404170400,469))) else (if page<20 then (0x8023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a0180180300,469) else (if page<21 then (0x201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120023e190400,411) else (0x1fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202601e021b0400,434)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c0344060433af01fc0c0f384c060332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090101e01c03030638060101e01c03030e050201e01c0309040301e01f030608301c0700,497) else (0x35af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022f85028b01c0030532ac0180403f04043191552b400f30060435aa202060200a060335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f09080907200900018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030535ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c060235af019b200a0711060140010302100202080810030120200203010180601f090906290702019d3191018040480810011f090032b201801e0300,497)) else (if page<25 then (0x4004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b01a90c0102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f0a0401f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e06032d01f92fd6026a740c061633111f0c050729100132e90180630c10090809270901019e2f85028b5543283f070230a3028b5553180f30070231d702da063a191828172109010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c1009031403060902713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050231bc3702b7030732c4690282030e2a5030080330e701a52024291320401f09080f110d020180403f030401c7041c18030e060232c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c032d34e93f08380180060535b03b450a3003060810200a00,629) else (if page<26 then (0x40020225040037040c04080703020c640a010503180501040b04080304080a630e0136de0d07030403941503180425060135ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f030331f51d03042605053280180817080a26070320202003010180010340021e03010180041c210400,429) else (0x3381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c09012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404250300,327)))) else (if page<30 then (if page<28 then (0x32d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0133c6225e030132ff1046030233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c2007013291186818040132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c030232a93d3112040133b8010432d7350e72040231b801f80303100210600e090132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a0204280600,477) else (if page<29 then (0x21e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a030333ae4f4003020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb0104019d32e0020432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b024001031002060301400103100404290400018731fa100302019d329007090189050133c4010232d40102019d01032d32a90202329301023383430180280400,464) else (0x329118373709050601349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad70040201b430a302f210306b0602338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b377030334e57202032f34bd026b10050231d90187020334dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe010433df79020434b9010634a90e7801070140070110010308023e030131d901870803030233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d7018006012020290700,436))) else (if page<31 then (0x4332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc03091820050130a303ad0261040232fc02060a0810070a07100708090147050f1101019d3290040183040232857502050e050134ab0104019d3390020432fa02080b04016f31db460709071251080232857c040a04013592051a40052c0600,434) else (if page<32 then (0x1f00f03021c0502018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b03060531d001856b01020c06040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff030204040302bc32ee0838410f060532f37c010e070218070201f00f050517050235af7c0f09031520070135ad7e0f0918011f07017131e66b0f0918060301f00f090315031d070101f00f06221905011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f040201ff030607110f060202e833f60810040401ff060a030401ff050407180811070102bd2f32fe050408010906121d0504181010100132f10e061c4e220e12080233856a010e130e01110e09012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08024330b701a2021c3f0603018041023c0a050201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301802e0300,505) else (0x2ee902e73f11070907125609012fa00188020e01c0171809071102550c01019c32904f030230a103a3020333ae18370302019d309101ff0603182f070231de01f00708061a060231fa171010180502019d2f8602d20708121707110907110116400f0110023e03011004020202023c03011008020202060202040438030133eb01ff09181f101007021b01cf01fc01020309020e300a0102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d28060302e05b1f030332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007015b5b702c31f601180a0e090712470f0e010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b0701012e2d2d34a02020501917060a0c0133c43737030235b208061032301e20080201f831ce184f040333fb0104019d32e0020432ca010433c637300709050101800103400808030134a217092048380a063109002d2e31d902d10e340e285109012f861901f16040070e0b50090101f00f03020438060103da31f91e1a0711010f070709310c015b33b301866a0708060433b301866a0906031e20300900,539))))) else (if page<39 then (if page<36 then (if page<34 then (0x1c03b03011c14060231d702e00310080720070401a33f070710050331b60108019d309b01f80303120d070302b803152a040501cb3807170404019d31f91a0c0905051e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f0802019b1c190703170502080a0a0201c038072808050201c038072e02050231a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101c00f080a1701060e05500a0101b52d31a402a4400a070721010e02410d0171329b4b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a3503020505121908030a350307170b0e070332ee08080511191107090f0a470a0d01712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a06050101804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da01082fa002ba350a0e09071256310a00,510) else (if page<35 then (0x3e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e050534b96b020b013506032e35ab027c07050536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c040302e8338f7602070202030208070d01030137100004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b51360800,529) else (0x8010302103003012d34b96b060807042f08012d2f33cf081a025416092a0a0135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334ab08066a16050334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070201872d35a4060810061a08022d33a901ff03052f33ab018d720819060334a20f31480f050401990707010712060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a0601612601a61a1905020201070c040759090f017132f24c0302400103083808370400,541))) else (if page<37 then (0x1f807060b30050132fe20044d07142d070134c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705035b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06380a0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501070708290a07070907120a0202a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131370700,523) else (if page<38 then (0x35af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c30380700,465) else (0x1c02619070307070306180a0231d20201be02201f060332ec490e101148060102e608080511190a0707090f0b0330a202d308030619030b0a0902019d31d80708100217070a07090502110147100101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c11070101fe0105090a20093e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f3c0800,497)))) else (if page<42 then (if page<40 then (0x5c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af018912140c050134a2110f20411f060333d85101930418050233846e041f1105022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a261907020107100902019d309101c03f05040c0c08020301050a0e1b07070401fd16290502110960080134a2070e221917060233cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080232ee152a18100851070132ec30140c0718034e08015d01c0112e090810164a09012d01b3019d31d137080502020b04090c0331ad01d00a0e040501d0030e0703061848400900,550) else (if page<41 then (0x70708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a0601463e7b122a0901060b10160711270e0101ff03050c240501021e0202041c020208180202101020030101fc03030618050235af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c0183111017410800,474) else (0x124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400,332))) else (if page<43 then (0x18001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080303338579070120050133c8160a08711f060110010308021e030110010308041c030101f708060a1805011010020231d101fb073509570603180802022eea01ce7c73222c02070233d4130186030334d001045b34ce1f030334e801045b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f05013395010432f41f0140040201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c0701368b0728070919480700,386) else (if page<44 then (0x4080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f060130e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040101f00c03091805012ff133039220190708101509011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030201cb2f8501bb01c00719100f090139024c0d0001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400,476) else (0x1e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e0105410206020f050119040633bc061103080e01050416100f0901390a0130b71b018301e0100f41010d2c0a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e03012008084d0400,389))))))) else (if page<67 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then (0x2f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d1018903035b31dd01e0100f0a060431d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f030204050201f00f06031805010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e0220030110010302081803016001031010104f0400,358) else (0x5b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502540400,367)) else (if page<48 then (0x180010104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c02025d070032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c0601349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed02020180010320040202020204590400,374) else (if page<49 then (0x3da31df1a28100711010f07100b01048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe01050408105e0700,513) else (0x601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030102bc33cf0728040203da31f91721071101160802020e0202040c0202080810610400,349)))) else (if page<53 then (if page<51 then (0x31d101f80e081002200f310e0a0134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c02043709022d35aa02032d35a8020334e57202032f34bd026b040308080803011002060301100402020202040301038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801020c0408650400,419) else (if page<52 then (0x401010273020035e1010101e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e301806a0400,396) else (0x181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090131cf1001f5031810101030090134a301021211051e1b01230a0131993401fc0102241d2102210a0134a30e08120f12070721100a0101e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a2670301349e01032f33f10261040103dd2ed8039146040108730200,466))) else (if page<54 then (0x33e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050150020e019f11102f0907110a0202d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121607a0600,450) else (if page<55 then (0x2d32fb01c0030632a101be02300405319601e70405040531c401c02e020807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e1007035b02a52ed701b3019f1f06052ed7019a01b807183a06040198019f0718023806042f8501b301c0172105045b32af01b707231706041001c02803060708090702171107063e010701b6082c0308038606011b07050706010708121707030707090709030703021a040803020c0e021e1a070502840e1122040602d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e019060533050330e21b01833801a503100f29090430a201b101dc1d04040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d0605019d2eeb1b01bb0196310f0a100f0a03141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a080316121703070710070512120c03070709070809031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e07030601110803051b06011106061a080612200601060b060302b61e122104045602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a01860200,587) else (0x1ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f050331c604080304290304080903200b020702b63707040507030503070a013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c080302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de021008030441080201b728080a04045001a807210f11010e080301990707081205050106120f28050401910e0121160a06040f01a00708320807210101870a00,468))))) else (if page<61 then (if page<58 then (if page<57 then (0x6021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f09100f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e12002062efd02cd2008040601b2019b1311190b06070805308a01c0200804030907080302ca3f0502030710010609030185019f07180439060401d70a1a030402b329030d120204070302ca460307110303070331e80e0209060f021d02080a01870c00,548) else (0x1c020020501c007191e010513070102a71806010e05030708061b07050301e0070909063006025b319702bc0c0c02020f080401ff0a0e0a07052b0702019f180c1428050207080622081117070202d10806123005032d32fb01c038040432a101be2119040401cd01db0703050e10019f3b06010707080301f107030410050201f10707050b050201c80718013905036001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a618022f050402c931020502fe07180b070e0604101117030502bf0611020f0811070501e920020602d0090f1108050502fa010602ee0106100f12030633941702080406380702060c1217070307070704121e0307020509070301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e01031e021001870400,463)) else (if page<59 then (0x401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba150901112706020c12200a180502010c15270e0a060201c0350a050c07060201c00f110717011801870800,477) else (if page<60 then (0x31f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c0050531f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707031001b01028040501bf1001b03008070907110901321404030a041007011801a83f05040107070504090f0c01050304030e1f060301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72402041f1a030201091504080302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f07027c1001ae10190205030e0e02080c0231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c1022d030501c30429030c030601880800,577) else (0x2bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102b329070920050202a0130f1a03020a0117090a0202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c020100807050120020603014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d2101880700,435)))) else (if page<64 then (if page<62 then (0x1c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0130ff2d029d070f122807100f018a0b00,461) else (if page<63 then (0x1e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c0071907180302018c0800,375) else (0x1c02019060208060104872f8603a909070501328302ec12020705060101b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e01050408018e0700,426))) else (if page<65 then (0x284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b070120010310080202020602020404380301050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f0818060240010310080202071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a03030801910700,399) else (if page<66 then (0x2af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102ca0106051c01110a04060c060a0d01241d020109120109080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202432eac018b01ff11010f0708020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030601940700,423) else (0x4001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f062204042e32cc08100110190710090101c01f1907030d060102af281904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010080401276401c016101905020b0f070b01400103200206030131d902cd041820240602018b0201c03d0502040602110a020b02a425031d0606040b0902400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2180601113001960700,390)))))) else (if page<78 then (if page<72 then (if page<69 then (if page<68 then (0x22002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e410701349101031808020233d001045b33ce1f030302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff030528082801990700,367) else (0x1fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050c0f24070101fe01091b040301fe01180c1d2306014001020420019b0300,426)) else (if page<70 then (0x20e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c1023c040402cc020908101b090703018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f05040830019e0700,435) else (if page<71 then (0x2af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120103001a10400,373) else (0x1ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090132ab01f807070812210702020e0201291001ec030d170409100406090c016f31e0400302083802026f329002033010020233ab0104019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3080601212001a60700,399)))) else (if page<75 then (if page<73 then (0x818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315182001a90700,389) else (if page<74 then (0x818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f03061823060110010304202001ad0400,403) else (0x1f80714041805020b02a50703040810070302b70302020a0e1111080101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c2001b10400,404))) else (if page<76 then (0x1fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc020121040201f903031e032006014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e0220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405181101b80900,473) else (if page<77 then (0x801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e030201fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe010504182001be0700,346) else (0xc0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c70600102001c50300,317))))) else (if page<84 then (if page<81 then (if page<79 then (0x2b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c03030110100201cb0400,331) else (if page<80 then (0x1fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb18040201d40500,336) else (0x2020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e1040034f301011c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd0400,324))) else (if page<82 then (0x28a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034e301013381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e030108040c01e90400,310) else (if page<83 then (0x1e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200,276) else (0x1c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e802b10200,278)))) else (if page<87 then (if page<85 then (0x1910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d90200,278) else (if page<86 then (0x196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d010101990101019502fb0200,278) else (0x6201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d0200,235))) else (if page<88 then (0x3c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016603c70200,216) else (if page<89 then (0x19b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f03ed0200,239) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200038233d10200,145)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5727 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5727, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5727,0xdd5e7441b00ba058028013208804381e00e2061,52,0x29e2df063308a4108c22ac44c0d8b14ec05c05540bdb074a15442a7855012f6258440583ed1004531ca73163c2c96591854b053021d431609890703028227a062196412c7c52e8b2f001027a44fdc9f00cad187e58fc55f8a8019a43110a210c5a⟩,
⟨3135,0x6eaf3a20d8058028013208804381e00e2061,53,0x7ce16681dd457a82fc0fd6319802b004f14e84a7c13481700fec394c554080b22002f9c4bc965f195a5184a2f945e1a0e30fca210c5a29cc54bcb1e164b2c8c58fc55f8a9621d431609890a0f0e0605044f40c432c8258f8a5d165e00202a006690c44⟩,
⟨2050,0x37579d106c028013208804381e00e2061,28,0xf4217f03c208ab10f043f8880060d100419204228c3f29a843a89890a0f0e0605044f40c432c8258f8a5d165e00202a006690c44⟩,
⟨2050,0x1babce88360140099044021c0e2061,34,0x5bb092b173429c853a855b13f42ed80b80944156e2aa84010a0f18b014c04f413121886316800814e62a2c54f0b2f16412c7c592cb23163f152c2a006690c44⟩,
⟨3135,0x6f5f37427e133092c12004901d8090028005,6,0x418ad7074a15544bd8530⟩,
⟨3135,0x1bd7cdd09f812008003881a80a004901800a4010005,24,0x1a002b5c0c787a70f54064461f801300c227ac0a0844911441cb812882470fe61ad83fb152f04880484a5d0743⟩,
⟨3139,0x69bb3a224b04801c4062029,5,0x3a512f60f6438e963c⟩,
⟨5727,0x1babce8e6e81b00c105b829814009904b024010e08003c01c40d405002480c0052008,31,0x55e081e95a810c84c8044712bb18d2296813892ac14de1fb49cf0b340d6c30fc3f987f629cc54bc0a090be04881cb812894ba2cbc1d0c0908010⟩,
⟨2050,0xdd5e7441b00a004c821c0e2061,43,0x222c83295a41e7656c04ee92ac25ea355c6a98c4218823570b2f889c0e5c094462190be13d027ac0a40743024205043818dd61ba037606ea82af1004378400814ba2cbc58f0b20963e152c2a006690c44⟩,
⟨5727,0xf907903a81b20c105b82c01520a004c821c082037,4,0x1ca64fbc51c0909⟩,
⟨5728,0x3e01e40ea07003641900be05c02dc1600a90500264110087,11,0x3b38834957826ae56709ec8dab1ca63900af20e57⟩,
⟨4013,0x37579d1cdd09281e40ec07503801b20b705802a4140099048022010e08003c01c40d0066028012406e030,36,0x1f5a3e308cf87d725de3d588a80a382cc00e940610af202d21fac3f7165018d234c8b2f8de100205350a73152f2cbc5918b1f8abf17a227ac85f13121b5836a4b110e56⟩,
⟨5729,0x6eaf58e24a07983b01d40e006c83201740b705802a414009904382000e206a03401980a0030,15,0x4b6495607ee1ca64d5c633145e27c04f48989161c2c443958af20e57⟩,
⟨4013,0xdd5e7444940ba05b82c0140099044021c0f0071034018406e030,46,0x7d00f8c233e2bc87ab07eb2ca059806348d321f5a597cb308c59123a31686f0963c2c965918b1f8abf141e42f89890e561b521c0c0a094ba14e805c0a73001017a220083f28a9619b61f88a97965e1500334862209eb⟩,
⟨5729,0x1babce887f01e80ec070836417809904001e00e206803301840a0030,6,0x3f712ef18d2315062910d7⟩,
⟨4013,0x37579d112502dc1600a004c822010e07803881a00c2030,39,0x59809f7945e22cc394c9530fad11445040b308cdb14e81f883f2817018b45398a978abf152c2f444010a0f217c4c486d60da92b64588872b0703028227aca5d165e00202a006690c44⟩,
⟨4013,0x1babce8892816e0b0050026411008703c01c40c2030,24,0x11445040b2f90d718d22ab85580cad1f5a510862d163f157e20089890703028227aca5d165e00202a006690c44⟩,
⟨5729,0x7042000fd07603701780b805802a414c088,7,0x46c89778eeb2c425668ad895b2⟩,
⟨5730,0x6f5c0e803b01c00dc048014,3,0x10b442a0961⟩,
⟨4013,0xdd5e7444940b0050026411008703c01c40c2030,65,0x15d72c462cc09ff937f27f02cc46ab87ce0fa61dd4b310af219021fac3f702fc18d2013c0298cdb19c029d053b004b0fc41f940b80125157433045f40d3021a65184b280c5418a4313862990d7120422aca08089c253e3eb46788c5a00205398a97965e152c2a006690c442c9c592cb23163f17a2200850789eb⟩,
⟨4013,0x6eaf3a224a058028013208804381c40c2030,46,0x9560e53253e50403f690d303522fa0a6d8b7618be32285cd0a7214ea347449f8170124227e85db0944156e3eb4a210c5a00265398a9e164b2c8c58fc54b0bd110044c485078703028227aca5d165e00202a006690c44⟩,
⟨5731,0x3757ac8ce883e41820b7058828013208a03f81c40d006102080dc060028,34,0xb1292ef1e7244b082e146a0c8c2bc86a985f30f4e1eb83d086c20fa65350b2296392c785918b1f8a311466407c38187e5152c336c3f1152f2cbc2a006690c44⟩,
⟨5731,0x37579d107c83581a80c105b82c414c0a004c825811407103401980c806102080dc060028,30,0x98092e32c504ef4ad315a520ee4aec6ab966318cc319c62d164b2c8c58fc85f0a3214664a408f6070319c01f94a97965e152c2a006690c44⟩,
⟨5731,0xdd5e7441f20d906082dc1620a6050026412c08a03881a00cc06102080dc060028,31,0x58a0ad3130120ee4b9895d8d570fa61b083d507ee2cc6433c8689645141e42f85190a33252047b038187e219c01f94a97965e152c2a006690c44⟩,
⟨5732,0x1babd2167442000f8075030417c0bb05c02dc16209604382000f007103781b40d40680330140060028,21,0x16282b4c4c0471e92e62572355c3e98c8f0d8433043d507ee191631a4b27164b2c8c58fc9480ce0⟩,
⟨5731,0x1babce8892816e0b1050026410e07803881a00c2030,34,0x45114102cc6435cb320a740fc41f940b80c5a1bc25398a979645152c2f444010a0f217c28c851991ec262439007458703028227aca5d165e00202a006690c44⟩,
⟨5732,0xdd5e7444940db05b828013208804381fc0e206f036018406e030,28,0x1b0243d0198864605f617cc09107a10d841f4ca6a16452c7258f051891ec203e3eb49890703028227aca5d165e00202a006690c44⟩,
⟨5732,0x37579d112503e416e0a004c822010e07103781a40c2030,34,0x97193012576355cb320ca319c028c88f6162b217a39743818141297459780080cad2c7e2afc5400cd21888510862d0cb214663eb44f593121144504086b8802⟩,
⟨5733,0x9281ec0e805f02dc1640a9053026412c088,6,0xacd95a71db441dc85f1312⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨5731,0xdd5e7444940b7050026411008703c01c40c2030,59,0x19182ff8ed325e4351c4d188bf283a355c95c12bb1a3a599466d87ff2cc822ac451141021ae42f4b128c691cba2ab85580cad1964598c9480e8b1c80510862d152f2aa058e4b1e163f157e2a584010a0f146428c451991ec203e3eb49890703028227aca5d165e00202a006690c44⟩,
⟨5731,0x6eaf3a224a050026411008703c01c40c2030,60,0x25fe58986ab96200fa64b8897086c20fdc0bf0634804f19b6338053a004b0fc41f940b80125157433045f40d3028c2434c62990d71204504044e129f2cc633c462d14e62a5e591454b164e2c965918b1f8bd11004283c5190a3323d83eb49890703028227aca5d165e00202a006690c44⟩,
⟨4013,0x37579d1125028013208804381c40c2030,50,0xb13162026024bcc97307ed0352536c66d8ce018be354c68d0a7214ea347449f87e20fca05c049089fb13f42ed84a20ab72cc647b05198a3114643eb400994e62a5e54f054b0bd110044c485078703028227aca5d165e00202a006690c44⟩,
⟨5731,0x1bd7d6383e41d40d906082dc1600a9050026410e06a03301680ac04101e00e006e032,9,0xb7c029e2f6c63313f72cbe433c8688010⟩,
⟨5731,0x6f5f3a224a06c82dc1520a004c821c10007803501980c205002380ec06e031,24,0x29e2dd86348d322cc629c4315882818b2215048e8c5a00205458b2596462c7e2f444228808102818ec4f59312⟩,
⟨5731,0x6eaf3a224a07a02f016e0a004c821c0f0071033018408e031,57,0xb3016624e144cb92f0286a355c6a993d61a3a4ab00bc90d3103859408b30c691a6431506290c4e18a6435c86814101144598c62d15502c965918b1f8a9617a2200850790be10304c484058a762b645758b110e562c26395c4228703028227aca5d165e00202a006690c44⟩,
⟨1561,0x1babce883e41e80ec06082f016e0b0050026410e07103081680ac04101f00e006e020,33,0x6191aa62df09770bdb28be4fdcb2f90cf21a23168b2596462c7e588872b0703028252e80080bff0c54316448e8a0f17a2200854b0a8019a43110a8b165e⟩,
⟨1561,0x6eaf3a224a07602dc140099044021c0f007103381840ac037,37,0x91c2cc0207064f8d321a6818644140c59123a3168a8b164b2c8c58fc55f8a9617a2200885f0808103018ec9890dac1b521c0c0a089eb297459780080a8019a431104228fad⟩,
⟨1561,0xdd5e7444940b7050026411008703c01c40d0061,44,0x27ac4ab040e11661a64315086b90d02820228830c8cdb16a6299853a0c9e2cc63168a978a0f217c4c480b814e6152c2f444010dac1b5256c872b16131cae21147d68703028227aca5d165e00202a006690c44⟩,
⟨1561,0x6eaf3a224a05b828013208804381c40d0061,29,0x81c191429d468e89fa176c18646d4944218b454f09890a0f0e0605044f594ba108a3eb40b814e62cbc004054b0a8019a431105e88802⟩,
⟨1561,0x37579d1125028013208804381c40d0061,43,0x31a4471014f17d02df08699653108c435c86710d012042150a0808a411384a7c30c817019e2316800814c729cc54f0b2f164b2c8c58fc54b0a8019a42f444010a0f1010206040a131210163eb462209eb⟩,
⟨1561,0x1babce88928140099044021c0e2061,28,0x2cbe4a7c451141021ae31a45570ab7156032b430c88451f5a1c0c0a0931213d6510862d001029745978b1f8abf150033486220802⟩,
⟨4013,0x1babcdd092c3f80f4076036c1780800308104070030,8,0xc084bb82a6910c221014c08750a3a⟩,
⟨5731,0x3757a6ece888c03f80f907a03a81b40d906002f013208003881bc0da068033014006e030,17,0xd570fa651b83b692f30f541fb8633145f21a85350b2f0cd22c965918b1f8cdb⟩,
⟨4013,0x6eaf3a20b7058028013208804381e00e2068030810406e030,57,0xfa01f18467c32392230c1a1f5088007840eda2bc8b3007aa0fd65184b280c691a64598c7d688ab18b45350b1e164b2c8c58fc55f90ea18b0283c51d061914e81f940b814e6152c2f444010cdb0fc454bc85c8dac1b52395cb110e560e060504a5d165e00202a006690c44⟩,
⟨5731,0x3757a6ece8892c3f80f406d82f00e206f0368184082030,18,0x3ba87ae0f96354c30692ee0a9a4430884097a29a85978b1e053021d4283c51d0cdb⟩,
⟨5732,0x1e60ea05e02dc1600a9050026410e036,12,0x20c839c0716959810ec38eca2f1436285842e472008a2⟩,
⟨4013,0x37579d105b82c0140099044021c0f00710340184082030,55,0x37c88758ec220042bc83f587ee2ca031a469910d42cc8191c3069100136436a84510fad18b45350b1e16462c7e43a862c0a0f147429d00b814e617a2200872b956b2af85608b3196221cac36a46d60703028252e800807e20fca54bcb2f0a961500334830c8c44⟩,
⟨5731,0x6b1c2f00ea04001e40de06802d016008e041,7,0x2dd85cd0a72126027e85db0944⟩,
⟨5734,0x358e0f907503681b209903501980c805a,6,0x62e8d0221aa2f6c86890cf⟩,
⟨5735,0x1a6ece8850018008002080dc060020,5,0x7a10f0817f030688ab⟩,
⟨5736,0x1a6ece8e5d82e014007c83a81b40d906002e81600a9050026412208804001c40de06d03401980b405002080dc060010,22,0x819839f233e264c59892230fb21f383ea07840eda2bc83d507eb2ccc4358669164b2c8c58fc66d88ab⟩,
⟨4013,0xdd5e7441600a004c822010e0710340184082030,63,0x40cc1cf919f13262cc491187d90f9c1f503c2076d15e41ea83f5965018d234c8b3405720a9a191c32483c40b28170cb3388ab11383eb4b318cdb14e81c0c2ad87e20fca28e80a08a0f18b452e8a6a15162a5e54f0b1e164b2c8c58fc29810ea18b018640b814e62cbc004054b0a8019a431105e88802⟩,
⟨5736,0x1bd703401600a004901b80c005200a,2,0x39702ba⟩,
⟨5737,0x3757a6ece8892c1f20ea06c82dc1600a9050026411008704001c40d006602d0140080030,28,0x12f41dd4b3307d30f601fb86ab8f56263e4c804e909d42b6436a472b0de12c783348b2596462c7e42f84f416412c7c1fd8a97965e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨5737,0x6eaf3a20f905b82c0140099044021c10007103401980c2030,36,0x14de4e7859a0ad71a00059c451018f04ea59a00a1805702421c0cb3487f60ab6316800980612a2c54bc2980c580c3205c0a73165e00202a585400cd218882f444010fad⟩,
⟨5738,0x6eaf3a224b07c830416e0b0050026410e08103881a00c2030,21,0x7032cd0394c43c92ac257645b06ab8d531884310403080102cbc2a585400cd218882f4440110be⟩,
⟨5737,0x1babce883e416e0b0050026411008703881a00c2030,20,0x14e859a43fb166a2a5e18640b814e62cbc004054b0a8019a42f4440109e81f5a3110b20963e⟩,
⟨324,0x6f5f3a20f803881a80cc06102d0124052005,4,0x2880520a730a96⟩,
⟨5738,0x37579d105b82c0140099044021c10007103401980c2030,40,0xf121dd472587d3233e1ec06ab8f5622964c084e909d42b6436a472b070302881fd82ad8c5a1bc20040a8b152f2cbc2a585400cd217a220082980c580c3242f84f40fad18885904b1f1669⟩,
⟨5738,0x1babce882dc1600a004c822010e07103401980c2030,33,0x16600e064ab00a194611aae31a46990c42188059a862d001029cc5978b2596462c7e2afc54b0a8019a42f444010c580c3242f84f40fad18885904b1f1669⟩,
⟨5737,0xdd5e74416e0b0050026411008703881a00c2030,43,0x91002b81250e063304b300d30255851846ab8d32188431003fb0a740d6859a8b348c5a297454bc55f964e2c965918b1f8c580c3205c0a73165e00202a585400cd217a2200885f09e81f5a3110b20963e⟩,
⟨5738,0xdd5e9bb3a226612583f81b608003881a00a0030,15,0x1e9c57a877516681f4c3f68d570fec1fcca97965e12f458f088610ea⟩,
⟨5739,0x2000ff07d03b81bc0c105f02c0140040,4,0x2b6a58ac4ec12ff⟩,
⟨5738,0x3757a6ece889984960f907503641600a9050026411008003881a00cc06402d0140080030,29,0xefa2b344870ad915b022d2493092c966b264059a8884910c25c859986330cd22c965918b1f90ea217c27a0b20963e19c01fd8a97965e⟩,
⟨5738,0x37579d1133092c1f20d905802a414009904402000e20680330184080030,32,0x28be4350979910b2c4256d4ad8916928d44c7c97a87ee2cd4336c3f9855b18b45458a97965e152c2a006690bd10a6043a862c10be13d03110b20963e⟩,
⟨5740,0x24b07e83e41d40db06082a4140040,6,0x4e6910c22104b90875146a⟩,
⟨5741,0x1bab12583e41b20c105802a414009904081c40c2040,28,0x208841708cf911225e248b06a8129728be4350b3616212bcc56d4ad8916c28d44bd46ab8d53188431046ae0cf118b4316085f10cf⟩,
⟨5738,0x1babce889984960f906c82c01520a004c82200e2068030811c080030,13,0xa742cd41fd8b36952f2cbc2a585400cd213d03110b20963e⟩,
⟨5742,0x1babd3767444cc24b07f02000e2068028013006002c,11,0x155456b877516681f4c3f68d570a601fd8a97965e⟩,
⟨5742,0x1babd3767444cc24b07c03041700b0050022010e08003881a00cc06102c012406e030,48,0x14e22dd85a8843b17fe59848b613212cdc3a3002992f5191e09ac64087aa02d21fac3f70cc118d234c0471146119b623c83f9855b19e23168a8b152f2a783348b27164b2c8c58fc2980c5802e053983819668152c59780308010⟩,
⟨2017,0xdd5e7441600a004c822010e07103401980c2030,67,0x3d403f0910119b64bc097793cb26ae37d484d0ece233e41908d90eeb2c425784acd15761d1856c4ad915b0191e45b066092f51aae322c6a98c42188031046ae166e18b4378455f964e2c965918b1f90ea18b042f84f416412c7c59a838196681138018494f96691f5a05c0a73165e00202a585400cd218882f4430c8802⟩,
⟨2017,0x6eaf3a20b0050026411008703881a00c2030,67,0x3e34587922315ae34fc7450d4622023bac97912ef285c4684b10959a283056ccad895b22b6045b0a3092f51aae34c86a98c421880357066b8cdb16681fd83f90a6214e832783f0966a0e0659a044e129f2cd242f84f40fad18b40184a9796412c7c592cb23163f21d418640b814e62cbc004054b0a8019a431105e88802⟩,
⟨4013,0xd37674449614807c83a81b209903881980b405002480c4052005,10,0x4bd16660e3a050cb1e0cd22c965918b1f8bd1⟩,
⟨5737,0x3757a6ece8892c1f20ea06c830416e0b0054828013208804382000e20680330140092031,40,0x1f402bc87c58b0a19b62d4c3e283a50eea0fa8887078918ce392cacc8179233e1ec077d0d531eac452c9f6131f13a4274c8b18a3a1bc20040a97965e2c783348b23163f217e36a4ad90e56⟩,
⟨5737,0x37579d107c82dc1600a004c822010e08003881a00cc061,59,0x51b89780d5717fe26845a88a7114e42df00a78d53115605e4b32145f17b6599886a05550a9e15404bd0961101627a0b3496221cae36a46d60e562aa058f0b20963e2c965918b1f817021a2433c3818fad0ab654585e8853018b01f8430c8802152c2a0066914e62cbc004062d0c44⟩,
⟨3076,0x1bd7133092c1f408003f81f40e206f03081600a0031,10,0x5820b5115ea301059a082f16885458aa48c58⟩,
⟨5738,0x3591a6ecff67472ec26612585c01f40c105802a414008804001f40e206e0340140074010,15,0xe7c3c39033273c467c57a8af20f202c2866d87a916a65918b1f83a5⟩,
⟨5738,0x6eaf3a226612583e41b20c105802a414009904402000e206803301900c2031,40,0x2cd649649900d570f7c30103e28ce02cd459086a9895b07d459b0884910c25c825e89fc966618ce3168a97963c2c7c592cb23163f21d4156ca8b165e17a214c054b0a8019a4311062c0a3a⟩,
⟨5738,0x37579d107c83041600a004c822010e08003881a00cc061,45,0x105c222441108cf92f11aa04a5ca2f922c2c42579873795b122d259b0a35131f25ea354c0bc966a147433c486790bf0e063eb42ad951617a214c062c07e10c32200854b0a8019a45398b2f001018b4311094f9669⟩,
⟨5737,0x1babce883e41600a004c822010e08003881a00cc061,40,0x29e2df05ed96661148153c4bd09611156202c4f4166a113859a42ad8c5a298e5458b1e16412c7c592cb23163f0a60316030c817029cc59780080a96150033486220bd10fc243448678802⟩,
⟨4013,0xdd5e7441f20b0050026411008703881a00cc061,23,0x15447d6871d0e0659b44f4081e2cd2316800814e62cbc5904b1f0a961500334862208020a6043a830c87e1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5737,0x34dd9d11258520250071034019c0b005002480c4052005,12,0x15ae059c2aa88a204ea1c7409f00570a602cd05310170⟩,
⟨2243,0xdd5e9bb3a224b07c83b01d40d9064030416e0b0054828013208804381c40ce031,42,0x99391951f4050741d293f7221c230c1f50f8c1c96566445a8876233e3be86a98d571eac452c9f6131f26404fbc4e909d322c656ecad9157c1cae36a46d60e561bc25540b2f163c219e42fc64f0a3a⟩,
⟨5738,0x6f5c0fa06102c0154088014,3,0x10ec5cd8b96⟩,
⟨5742,0x1babd63892c1f20ec07303681b20c1058028013208703081680ac049,22,0x979945f2c4239bcad89169263e4bd46a9966a02d003545be13d517b63168008165e17a2434486790bf⟩,
⟨2243,0x37579d113f03e41820b0054828013208804381c40da06703081680ac031,22,0x5850d5315ea59b0886166e253e230c51d0c5a2c965918b1f8abf15003348622080221d4186464f0cdb⟩,
⟨5743,0x2000fd07c83d01d80da06c82dc1600a90500264110087,7,0x517c97990d42c44395c6d48e56⟩,
⟨2243,0xdd5e7441f20b0050026411008704001c40d0061,60,0x108c22ac44e166f28dc354cb35016801aa355c5be099527aa2f6c2aa854f0aa025e840589e81186336c5a9855b18b4531ca8b152f2aa058f0b20963e2c965918b1f853018b043448678c9e14e8299859a0a6202e01c0cb348fad0fc218645e88802152c2a0066914e6297459780080c44⟩,
⟨2243,0x6eaf3a20f9058028013208804381c40d0061,21,0x166d13d0207846187032cd23eb400814ba29cc5978b20963e152c2a006690c4417a2200830c87e1⟩,
⟨2453,0x6f5f3a20f803e81c40d006602c0124082005,4,0x18d205e44fd953c⟩,
⟨4013,0x6f5f3a20f807503681b20b70548280132091044021c10007103781a00cc05a024811c082031,25,0x1b22aee37d06d10b3120d229845c58b76173005e05ed165018d234c8b31883400260040a9e164b2c8c58fc5e88a76⟩,
⟨5744,0x1ac70bc03a810007903881a80d006602d016008e041,7,0x2dd85cd0a72125627e85db0944⟩,
⟨4013,0xdebeb233a20fd07c03a81b40d905d02dc1600a9050026c132091044021c10007103401980ca05a0280124082031,19,0x37c88758ec220042bc85840b531f5a5608abe156b1cac54bcb23163f02e053980080bd1⟩,
⟨2453,0x3757a6ece8892c1f00ea06c82c01520a004c822010e08003881a00cc05a0280124082031,34,0x5bb014f114822ac44e0fad2ca031a469916701aa626541d2854f12f625e84b0897910160fb4a63953c2c783348b2596462c7e14c0875017029cc59780080bd1⟩,
⟨4013,0x92c1f00ea07003641900c105b82c01520a004c822010e040,19,0x4d5c9ed13ce21d6392c8cf8f56229627488b195e42b6455f072b8da91cac378487510b9⟩,
⟨5745,0xdebec8b58e24b05b02000ea06503081600a004702000dc030010,18,0x2a2837608d418ac2a1049614e229c84520b761730217c4a594c70ab654582980c58⟩,
⟨5746,0x133092c2c008003081600a004c023810007603101600a0030010,16,0xc560ddc53714ac273c2cd0a5f8ad7071215202a005550f9214c08750c58⟩,
⟨5747,0xcd203b019a0bc05c02c015a0a90530220038010,8,0x74a161c7d00fac1f165664775919f⟩,
⟨5748,0x34dd9d1133092c1820b805802b81580a0044021c098010,11,0x4e786fa0af51d780e94880912222c6489c91190ea⟩,
⟨324,0xdd5e7441600a004c822010e08003881a00cc061,70,0x2d0843b16ec29c42a116732ce81f503ba967215e42c203cd8cdb02ca59c497a80531d1803086a9804b191e05a40bc8cc118d234c047114612ca023c844e129f1f5a27a04ca90b90e0605102ad851a19e23168a8b153c2c7258f0b20963e157e5938b2596462c7e14c062c061902e05398b2f0010152c2a006690c4417a220083f088c3⟩,
⟨324,0x6eaf3a20b0050026411008703881a00cc061,68,0x24b23cd4911910125e04f2c9ab8df521343b388cf90641de83bac74616212bc25668abb0d1a0e065074ada95b32b6256c8ad8017802863220a308830217c4bd46ab8c691a6427a06a98c42188020d440f0c411ab8051062d0de100205398b2f16412c7c592cb23163f157e2a585400cd218882f4440110ea18b018643f088c3⟩,
⟨2453,0x18c0b705802a414809904b0238110087,6,0xace01b01ce03a2c0098010⟩,
⟨5749,0x69bb3a224b0bc058026c0f806c82c0152099044021c0e206803381840ac050027011c082031,39,0x2118455889c132a468463b109a198237d05d20d3016622f68a309650074a34c82a7855012f625e85db055b10160fb45078c5a2c783348b27164b2c8c58fc5e8853018b029d863c8a75⟩,
⟨5746,0xdeb892c16c08003381840b0055028011c08804001d80dc06202c0140060028010,10,0x4a58434108c59c82a78550298e5458298129f⟩,
⟨5750,0x6eac4fc24b05b02000e206d03381840b405802b015409804401f00e806e02c0130060028006,23,0x10ec23385a1033414c42f288bc1aae5264a460d462a442bd456b878b298e55402980c79253e354cb35165e⟩,
⟨5746,0x1babd3767444960f805b02000e206803381840b004902000c4030005,40,0x108c217c4a584342cec1f083ba9672018405a006a8b760f3623c85a9855b19e2316800994c72a2c54bc669164b2c8c58fc2980c580d6829d0533166929742cd0531017029cc597854b089c⟩,
⟨324,0x37579d1058028013208804381c40d0061,72,0x1f86453c875910120d24bc88858ed41d9c50986fc0e441dda3bac8d096212b3455d8a0c157a2b0c518497a95b12b6456c06ab8d321aa620c06210c4018823570b390fad13d059d485c87032cd229985310c9e0288230c3f0851a18b452e8a6395162a785904b1f164b2c8c58fc55f90ea18b018640b814e62cbc004054b0a8019a431105e88802⟩,
⟨2017,0xdeb899849608003881a80d0064028013008e0300148090010006,8,0x14de4e7859a0ad71a00063c3fb152f⟩,
⟨2243,0xdd5e7444960f9050026410e0710340184060029,37,0x87913ba4ab095d92f51aae354c6210c411ab81f840b3889c114409d44f416680286015c090814100260184a5d16412c7c05c0a73165e00202a585400cd218882f4440110bf⟩,
⟨5737,0x34dd9d112585802800b105482000de06102c014008e041,19,0x543ca6685b10b5c29b4538854913501f2c2a816670c5618343240a3a108a156c2980c58⟩,
⟨5746,0x69bb3a224b0b8058029014007c836416209904001c40d00660308124050005,27,0x5a40611666074a4b909738706203e27a0b3487f60ab63168b1e0cd22c8258f8b2596462c7e14c062c0170152c2f444228703⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨5746,0xdd5e7444960f9058828013208703881a00cc061,35,0x5a40611666074a2f9c9738706203e59b04f40d53141e3104b3907031186316800814d429cc5458a97965e2c785904b1f0a8019a43110b2596462c7e2f444010845⟩,
⟨5749,0x6f5f3a20f803881a80cc06102c0124052005,5,0xc6902860520a730a96⟩,
⟨5737,0x1a6ece8892c2e01600a0044016208003881a00c2058024811c050005,24,0x6b818ac2df007c079405301d2856322444b9c383101f13d059a43fb163c2c8258f854b053021d431604228703⟩,
⟨5746,0x6eaf3a224b058828013208703881a00cc061,31,0xe9406112e702d21c1880f8c6913d0310050796690e0659d4b39148629a85458a97963c2c8258f80b814e62cbc004054b0a8019a431105e88802⟩,
⟨5751,0x6eaf3a224b07c82c414009904381c40d0061,31,0x272488091000e0c51a846190ea13d01f94b20963e19b635706a98cd70fe41fd853a167202e053980080bd110042114a97965e152c2a006690c44⟩,
⟨5752,0x9401a00920300148098048005,2,0x1220057⟩,
⟨324,0x1babce8828013208804381c40d0061,49,0x9c9220244003831678285c31d80928cc11a60518469916771aa631006ae0cd719b627a03fb07f20fca29d035a0c792ce421140a2017018b40040a5d14e62a5e5978b20963e152c2a006690c442c9c592cb23163f17a220088750619⟩,
⟨5746,0x6eaf3a20b005002641100870388184082030,53,0xd5325e0169c9f796220a68394c6d48dac1cac15244d9089d2cce18ac315060d12b61534886110825c825e8b33055b1474283c62d14d42a2c5978b1e163e2c965918b1f8a9617a2200829810ea18b018646348ab715602ab8381874302882a006690c44⟩,
⟨5751,0x6eaf3a20b7058028013208804381c40c2030,76,0x3f801481df05be074a05307d0033115e43e2c5850cdb0ffe1f4c8cf87be1aae3d5892a132013a4274cacc95b21df2395c6d48e561bc20040a43152f196432b455f944218ce42fc8ae913427f2256c972097a2c78354cb3616660ab659b4a8b165e17a214c054b0c581004592cb23163f13d05904b1f0c69156e2ac055707030e8605105400cd2188859c830c8c5a⟩,
⟨5753,0x6f5c0fa06c01800b404800c,2,0x3d182fb⟩,
⟨5754,0x6b234dd9fece889984960fa07403781940b805802a412208703881bc07402c,16,0x165c40ccaec8df427143d105988b34233e1f383c807751bc25918b1f8ce0⟩,
⟨5755,0x1a40ce883a01600a90500270132091044021c05a028,9,0x159a1d743bd06f986ca0f7c1ec03ca163e⟩,
⟨5756,0x6b234dda40ce8899849617007d03a01bc0ca06082e01600a004e026412208804382000fa07102800e8060028,17,0xfa015e43e2cacc8b0a19b63a143ff919f2cf41e1c3c8167b2c8c58fc3819642⟩,
⟨5746,0x37579d1058028013208804381c40c2030,58,0x1ae062b00f80ef82df03a5029859f094f96771aa6256cb36110922184418972097a27f244d08ae96660ab659b44f4167200205218a8b152f2cbc58f0b20963e2c965918b1f8a9617a2200829810ea18b018646590c6718b41c0c3a190bf18d22adc5580aae02882a006690c44⟩,
⟨5751,0x2fc08003f81cc0dc03e,3,0x268c6800cff⟩,
⟨5746,0x1babce882c0140099044021c0e2061,76,0x2cd405a05ba0c622cee113c6d108b92274355c3c1132027de27484e995b32af056a8acd959c2b303a148cf87c20fa81e1c3c807751aa659ecb361642074a27a04ad83ea10164b904bd13f922684574b33055b106420ccb390c5a00205458aa8165e2c785904b1f164b2c8c58fc54b0bd1100414c062c061919641c0c3a190bf18d22adc5580aae02882a006690c44⟩,
⟨5756,0x34dd9d1125858028011007c83641620a904c81c40cc0640308124082005,27,0x488c80d901c029816f8972113422ba1524b33062b0c1a156c3240a3a141e3168b1e0cd22c965918b1f8a9617a214c062c0845⟩,
⟨324,0xdd5e744140099044021c0e2061,31,0x59985f392e40e0c27a0b3e16720e0631a43a18aae156e2ac00a2061918b40040a4314d42a2c5978b1e16412c7c2a006690c442c965918b1f8802⟩,
⟨324,0x6eaf3a20a004c821c0e2061,25,0x6b42cea09104618c4302e027ac3a1812102821c0c6eb0dd0055e05105e88802152c2a006690010188852e8a73165e⟩,
⟨1561,0x34db9a207c83601600a9050026412208804381c40c2051,16,0x2b3655dc77a0ed9243a37e06fa94632ca037ac5b0156b1c10316885f8b6d⟩,
⟨2050,0xdd589281f20b0050026411008703881a00c2048,29,0x165f253e2288a0813f721ae2a0c30c8809074a200c5a903f8141e4c484f58c5a188854bcb2f16362c70051069c096f1988331466a0a80⟩,
⟨2243,0x2e007103581a00c2030,5,0xb5e0fe4200c6620cc5⟩,
⟨5746,0x375624b07c83601600a8050026411008703881ac0d0061,42,0x5ac09a013642fb06ab8b5213a44c7c99008301b262744ada155e2aec55e0aba9574074a12c86d8072207b220ec372051a18b45540b1b1638217e331466393fb12b64ba00a2096f1888230ca97965e⟩,
⟨5749,0x3757a6ed1f87001700a004081c40c2031,3,0x27a0418081e⟩,
⟨1561,0x6eac1f20b0050026411008703881a00c2048,21,0x3a50c3210145a916751cb259c84618a8927f62008622152f2cbc58d8b1c0144217e334c66a0a80⟩,
⟨2050,0x37560f907a82000d6041,3,0x2858a350d1a⟩,
⟨5746,0x4001f20f407403601a00b00500264122087,4,0x2c324b3470610bf⟩,
⟨5757,0xdd589281f20b005002641100870388184090030,42,0x2ee11670b7256d0ac3156d2ad23b106fa129f1664504054610d71506432cb3906110c882ce05b687ff1a7042fc6620cc519a832c830c8c3e26240e941fc152f2cbc58d8b1c01441004283c4f58a80⟩,
⟨5758,0x1b52d3683681b00b705802a4140099044021c0e2069,6,0x72f8ef4195a3a2c72a8cb2⟩,
⟨5759,0x69b44940f907503681b00b00548280132091044021c0e2069,10,0x6568dad1bbc504094f967e288437846591312⟩,
⟨5760,0x19d007c83c81d40e406082dc1600a9050026410e031,4,0x283a4ae072b8841⟩,
⟨5759,0x34db9d012503e41e80ea06c02c01520a004c824411008703881a4090031,19,0x3d00b0a164c259a2a3098b8dde28204a7cb400a2a27ee4f68b3f8de1217e32c84f59312⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5757,0x6eac4940f9058028013208804381c40c2048,28,0x2cbe4a7c4511410195a435c865967f101259f440103a507f0283c98909eb28843168622152f2cbc58d8b1c014412de33505400619⟩,
⟨5759,0x19d012585c02800710358184082030,12,0x15ae2cd04510b3815f617e03ff864a141e33106628cc7⟩,
⟨5760,0x1bab12583e41b00b0050026411008703881ac0c2030,33,0x99d13642d604e90bec1aae30f83ff931f264035704e415b42aec55e06d809e82cfe316862214d42a5e5540b2f1638217e334c6620cc521d44fec9740144⟩,
⟨1561,0x37560f9058028013208804381c40c2048,25,0xdc01cbe36c490686be0e4e5a00b0c8da415124ba09fd90ea2cfa32c830c8c5a1888051085f896f0f5a1f4866a0a80⟩,
⟨5757,0x6eac4940f906c028013208804381c40c2048,41,0x5cf0b2c1ed02e005891c8038fc25a0ed92af25864966851a29a842fc65908c3108a4a244010a0f0e6e0e303e91645188840983c89022074a0fe04f5952f2cbc58d8b1c01440c324c483d68a80⟩,
⟨2247,0x1babd64e7401f80db05f02f01760b2050025810006b030810406e030,7,0x41cc46385c0173a171c5f60d53⟩,
⟨2247,0x375624a07c828013208804381c40c2048,59,0x16e42e7958b0b2c58942c492f01da64b889ca88c72520390094f88a215e65930a080a8c21ae2a0c865967d12b61ef83c8902620442bec39b83a50ffe0e3040103f8146228c85079289262427aca6a152f2cbc591462216362c70051069c096f0f5a1f486620cc519a82a004228619⟩,
⟨1561,0x1bab07c828013208804381c40c2048,39,0x51a86a992cd188235703ff8405074a3ce0aba16191b6027a06d20a892cfe4ba09fd90ea118e32c846188450c3233506628cc419a62a0062d0de118885350a97965e2c6c58e00a210bf⟩,
⟨2247,0xdd5892838019a07c836816e0b0050026412008804381c40c2030,22,0x8a590f71b024598198861103fc01481e203a5030a053000814862cbc58d8b1c0144217e18644f59312⟩,
⟨5757,0x37579d012506782020f905002581220870388184076030,23,0x15807df8df20a4c16242e009700b2819082e18d531aae2170308931f26404c5c51c165e2c7027ac9890961⟩,
⟨5757,0xdd589281f20ec06c02dc1600a004c82441100870388184076030,34,0x2d384151aa614e406985c325b216242e012ac1bf838146c6167d12f20040a50165e2c7005104f595862c3458846c9956c2aee55d062d155e2aea3b647201312⟩,
⟨5760,0x6eaf4dc10107c830415007103781b4074028,7,0x1af83d707d31aa6355c98f9320⟩,
⟨2247,0xdd589281f20da06c02dc1600a8050026411008703881a00c2030,33,0x7d30f7c355c4ad92ac24a84a986c616802cfa231cada157a2af055d076c8e4018b4311098907e519b61fcc54b152f141e1c100a089eb297459780080619⟩,
⟨5761,0x69b82e014008802a00e2068030812408203701800a0022005,8,0xd7c01b42f9020a03fc01481e20a0f⟩,
⟨5762,0x37579d008003601820b80580280132091044021c10006102080ec06e030,25,0xf5022903e748b30eb52ad83cf86f915772ae816242e007db0c6c16502e188b40be425e462d0de129a85978b1c08ab⟩,
⟨5763,0x1babd3767401f80e105c02c0150099048821c0e206a03401840a004101d00e0060028,22,0x568864418ce17e83e807ce0f961af83d70b0a13161fb86a98c5a29a81fcc50787e52a5e5978b230705⟩,
⟨5764,0x674049414008003f41e80ec07083601700910438184060021,9,0x1621227055d42c486360b2858e04f59312⟩,
⟨5765,0x67fb3440fd07083601780b80540280132091045010407a028,9,0xf3a1f0a44d882e0f9d0b121b1c2cd87a1⟩,
⟨5766,0x3757a40ce809282000fd07083681b00b805802a0140099048821c10007101b80c0050020,26,0x7e10e3f1be63cf8ad8115e0b801ef88b30d570b9e1f184d905f30bf45a14b210de129a85978b1c0704115627ac97a9312⟩,
⟨5767,0x10007c83d01b40d806082f81780b00500264110087,8,0x1b6255d8a2f15b52b6445b48b310bf⟩,
⟨2247,0x6eac4940f906d03601600a8050026411008703881a00c2030,44,0xd7c1f4c3d08d570bf44b784d9168712b65a18b42146a25ea5a0cb4103a52d024c5c45594100da24a7c4638c44290c5350b1b1638028842fc9890141297400403f187e519b61fcc54b06192a5e597850789eb⟩,
⟨5764,0x375624a07c83601600a9050026412008804381c40c2030,22,0x9678dc32c32184479e03c4096841701d2814c0a3431686f08010290c5978b1b1638028842fc30c89eb⟩,
⟨5766,0x37579d012504041f20d805802a413209104381c40c2030,24,0x20ea37b46f90e4b1d163900aba05890b804a7c31b05940b865040308931714703168a6a165e2c7042fc4f59312⟩,
⟨5767,0x4001f20ea06c02c01520a004c8258110087,3,0x370c76c0ed9⟩,
⟨2247,0x375624a07c83681b00b0050026411008703881a00c2030,42,0x5850ad01aa61fb49ff940628c6517ca2f0c4f18a036746d69410253e3b086f58e401bea5a1cb4316282c4455ac7041684118e3168b1c0144217e4c4866d87f3141e33803f2952f2cbc27ac54b0619⟩,
⟨3501,0x1bab125036c1b00b805002641200870388184092030,19,0x3e101988f3a03fc01481e2105c074a06140a60de100205218b2f16362c7005104f59312⟩,
⟨5760,0x6eac49410107c83601600a8050026411008703881a00c2030,22,0x94f967d28205a0098b8c4426240504a5d00100fca336c3f98a962a5e597850789eb1b5a231c30c90bf⟩,
⟨5757,0x6eac4940f906c02dc1600a8050026411008703881a00c2030,29,0x7d30f7c355c4ad92ac24a84a986c6167d18b4311098907e519b61fcc54b152f141e36b446390bf0e0805044f594ba2cbc004030c9680⟩,
⟨5757,0x375624a07c83601600a8050026411008703881a00c2030,44,0xb1817004d905891c7e459825a0ed92b6a55e4b1292ec27e651a897a96832d0422aca0806d1253e59f4b40051a18885350b1c014426240504a5d00100fc6336c3f98a962a5e597850789eb1b5a231c30c90bf⟩,
⟨2247,0x1bab12503e41b00b0050026411008703881a00c2030,20,0x1b6e506090e159b2b3036b86e19686145459f46d693f727b4231c62d0144217e18644f59312⟩,
⟨5757,0x1bab12503e41b00b0050026412008804381c40c2030,46,0xa08112b253e2bc87c292a2195a591819886111e783ce838281fe014e01481e2105c1b5a5a101d28185029851086f094862c6c58e00a210bf157e4c480a094ba002032c86338aae1560231c3f1952f2cbc18644f58c5a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5760,0x3757a9b12504041f20d8058028013208804381c40c2030,47,0xc285850a4b15e40cc45a88c081d843ad45fa8fc42ad856186f90e402aee55d02e0129f0c6c170c6a994100c224c7c98b8a3829a853cca8b1638028842fc54b1312141e319c5570ab0118e1f8ca97965e0c3227ac62d167d⟩,
⟨5764,0x6b1c2000f907903a81d00d805b828013208804381a80cc064,14,0x95c0c6c27c64b28661161819f655e06850ed91dac390085f964e⟩,
⟨5768,0x33210007c83c81d40e807083681b00b8,8,0x283a4f789f192ca258a5860abc9578⟩,
⟨5769,0x8003e41e40ea07403841b40d80500264110087,8,0x2c304f007208e6e1cd83b64b4410bf⟩,
⟨5770,0x6eaf591a9b12506642000f907903a01c20d805c02c0140091044021c0e2061,27,0x355c4cb943713643474a0e8b3122cc4f8c9650d9d1b2656d0b0c156c2abc55e4abc15772aea55d062d15502cbc4c4850789eb⟩,
⟨5760,0x1bab12503e41b00b0054028013208804381c40c2030,42,0x2c605cf0b80162471f84b41db25a2845594100da24a7cb4216802c9632b4b2307050a34510862214d42c70051085f8abf141e0504a5d00101964319c5570ab0118e1f8ca97965e0c3227ac62d167d⟩,
⟨2247,0xdd589281f20d8058028013208804381c40c2030,16,0x1b6e5060acd95981de63bd072216871df85a18b40167d1964231c62d0144⟩,
⟨5757,0x1bab12504041f20d9058028013208703881a80d00660308140060028,33,0x103315e419105989646074a319c585070507881fb86a987ed1ca6184498f932027de28e062d16362c70051085f9312253e504086b87f32a5e597850789eb⟩,
⟨5760,0x1bd703881a00c20580248104022005,7,0x1dc06101fe00a40f10a4314e6⟩,
⟨5766,0x33210007c83c01b40d606a03201700a8,12,0x25a2475ca2f145d286c50b0b0c15f9277855e0abb9574⟩,
⟨5771,0x358f9a20b004001f20f007003681ac0d4064030415009904b022010006102c014008e041,12,0x16f82f6c53885a10b4818ac31505940b123b50b4310bf⟩,
⟨5772,0x1babce8092833210007c83b01c00db05c02c0140091044021c0c2030,23,0x4b6495305c722ce45986c985b92b6855b0b10955e2c345618abc15772aea55d062d09eb2624228894f9410⟩,
⟨5772,0x1babce809282000f907603801b60b0050026412208804382000c2030,22,0xac305b91daa173c4d905fa0b28166c2c48ed42d185350b2f1638217e4c4845588a213d6390094f9410⟩,
⟨5771,0x334416008003e41e00e006d03581a80c806082a013209604402000c2058028011c082028,4,0x2c965918b458705⟩,
⟨2313,0xdd589281f20b0050026411008703881a00c2030,47,0x17002e38db82cde51786d48dac12125a2cb4603a52d0059f453a0cdb02e01f943f98cf118b45398a8b16362c70051085f8abf152c4c485078141297400403f1952f2cbc18644f58bd121a2433c4510e40253e504086b88c7⟩,
⟨5743,0x6eac49410107c83641900b0050026410e0710348184060028,32,0x277843bcaba06611c0637c865683a50b12170038283c40b28171c7298611263e4fbc51c144218b458d8b1c014413d64c4886890cf11444a7ca0810d7⟩,
⟨5757,0x6eaf34424a070028013209604802200e206102c0124060005,22,0x7c28bff2b020cc4315157503fc01481e20ed420b80e940c2814c290c5458b2f1636152c4c4850789eb⟩,
⟨5734,0x1ac707c83a81b40d904c81a80cc064,4,0x18ba2f8886a9666⟩,
⟨5772,0x37579d012506642000f9074036c1700b70580280122088043818406e030,18,0x48e12ba22cc171c6c985b92b685860ab6155e2b0c55e0abb95752ae831684f59312⟩,
⟨5773,0xdd589283300f9058028013208804381c40c2030,36,0x2c3216e02f885cf0be617e82ca059b20d616246d10ed429a84c4850788ab114432c8b378909028227aca5d165e157e59f4720129f2820435c5e888c70c3258e00a20010⟩,
⟨2247,0x6eac4940f9058028013208804381c40c2030,31,0x3a2c77a16862b365a30abb968d2cfa59bc65909091c804a7c4511410219e434486b8bd1118e33c4b1c0144217e2afc0a089eb297459780080619⟩,
⟨2313,0x375624a06c02f01700a004c824010e0710340184092030,47,0x43d82f50979032a0b0ca3f94df03520da453a02711f0455e854f806d00ee0cc410515741e745a000ff020500a40f1025a105c1b5a0e940a6051a1bc2004c0308010290c5398b1b16380288283c3f187e52a5e59784f58a96⟩,
⟨5743,0x19d01250874162096048821c0c2021,12,0x1e6437c82c485c00b28170c62d0de12c7028c898909eb⟩,
⟨5772,0x1babcd1092843a1fc07603801b40d805d82c414009f04c825812208704001840a0020,19,0x354c9ff85a717fe18bc8808c080b1237f87e10e021be43168a8b165e251228c898909eb⟩,
⟨5773,0xdd5e74049423010e87f03f00f907903b01c00da06c02ec16e0b1050026412208704001840a0030,23,0x44bc9e0858925de42f02c6146a0b9e171c2e0168c11562288a0814d42cbc58e09448a31262427acb378e40⟩,
⟨5773,0x6eaf3a024a118088443a1f807c83c81d80da06c02ec16e0b1050026412208704001840a0030,25,0x104420be46c09e0941d256650fc74888901116247462c968d217a316885f9289146428c498909eb1c804a40ad21621⟩,
⟨5774,0xfe04001fa0f9076036c1780bb,3,0x4b88979946a⟩,
⟨5773,0x1bab12503e41b00b7050026411008703881a00c2030,50,0x6ab87d325760e3044807ae0b8e354cb4705b92d1a5860b1095a42b0c55e4abc15752ae83b6076c92901c8059140a2128914641f9466d87f3152c54bc507840a0df440986221022028252e8b2f0010203e242451889eb0c3242fc4639312⟩,
⟨5775,0x37579a212508741d40e106d02c414009f04c825812208703880dc060020,13,0x5f31aae166c8af05891f8438086f914d42cbc28c898909eb⟩,
⟨5776,0x1babcd107f02000f9076038410006102080dc06001f,9,0x5890b1844e0a3505cf0b8e5350b2f08ab⟩,
⟨5775,0xdd589283320f907603841b40b10500264122087038818406e030,14,0xb37968f1c7e1700b4816212aea55d062d16380288283c4f59289⟩,
⟨5777,0x19d00cc05001b00b80500264110087040010406e030,10,0x2e7858c0b80162471f84b41db21468b1c08ab⟩,
⟨5773,0xdd589281f20d8050026411008703881a00c2030,37,0xe3f0b6e1700b4816212b0c5a3caba95742d225040368929f2d1a407c4848cdb0fe63110a6a152f2c70051085f8a96141e0504a5d165e002018649448a321462231c98909eb⟩,
⟨5775,0xdd589281f20d8050026412008804381c40c2030,23,0x504094f9689217a4b3cb0c8f3c20b836b40a60c5a1bc20040a43165e2c70051085f86192512231c659168d⟩,
⟨5764,0x6eac4940f906c028013208804381c40c2030,46,0x6f90d850b804d548ea85c7283051a89f192ca259a5860abc15742d221b44b42164b195a591837c901f2d1e2ab85580cb22d1a510862d0c4429a8051085f8abf2624283c0a094ba00201f8ca97965e0c3227ac94488c7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5773,0xdd5e74033210007c83b01b60bc05d82dc122087030810406e030,7,0x171cb4705b92c425618aba9574⟩,
⟨5771,0x37579d012504001f20e006b035017c0bc05d82a0132091044021c0e20680308160092030,42,0x3e307b90bf417cc2cd85891da85a34a9394de035229b4538862b0c8a5a2c53a0cdb02e01f943f98cf100265350a7315162a5e58e055f8a962624283c0a094ba2cbc004045588a213d6390094f9410⟩,
⟨2247,0x375624a07c828013208804381c40c2030,61,0x5f10be658582cd96220b124bc076992e228d4354c5fa8bff0c5419146339666155c2ac0659168b2c964a40b2306fa0df24098811101f2cfa3900455929f1144504086790d121ae2f44b420a3114644a2446387e318b43110a6a15162a5e58e00a20a962624283c0a089eb297459780080619⟩,
⟨5764,0xdd588c035019e08083e41820bc05b82801320870388184082031,26,0x6f88df2181017004b205d31a3a354c6ab8809104e4c7c99008421470316862215502cbc283c40c03a507da58d8b1c0144⟩,
⟨5771,0x6eac4940f906c02dc140099044021c0e2061,46,0x75a837406620ce417785e50a72034c6ab85c00b122024956114b1bf85a1c6c616841b26566cab6155e2b0c55e4abb95752ae83b647200c5a00203110a5014a72cbc211440c063b26240e941f688c713d658d8b1c0144⟩,
⟨5773,0x69bb3a024a10e86401c20da05f82e81600a80500258122088043818405001e,10,0x7e10f9d18a01be876211481be416d42e01312⟩,
⟨5775,0x49421d0ce06401c20d805f82e81600a004f0274134099048822010e061,10,0x6f98ec41ea0313c8008e4718b43784989157a⟩,
⟨5776,0xce8099849421d0ce064029011c06d036017e0b0050026412208804381a00c205002480ec04001f,18,0x13a8bc3009e01dc20a82ef0a72034c2c4968f21ee17a8008163813d650404bc957a⟩,
⟨5778,0x34dd9d0133092843a19c0c805202380da06c02fc1600a8050026412208804381a00c205002480ec050020,6,0x71f968d0b805a40a080979⟩,
⟨5779,0x6eaf4dd9d00fc07d83200f907083581820bf05b02c0150099048822010e071035018409203c01d80a004001e,23,0x319c45a81790234354c37d10ba1aae45208a785b50b80316800814a02aa05978b1c13170da259183828979⟩,
⟨5780,0xdd5892843a1fc0ce03e41d40e106d82fc17809e04e826412208a01f00f0076032,17,0x9701aae354c92c92f10a4c3d40886056720024290899165e262e4c484bc957a⟩,
⟨5779,0x1bab12506641f20d8054028013208804381c40d0061,61,0x2751786013c03b841505de14e406985892d2817a8b4993da2d2445986c995b42c3055b0b1095812abc5838abc15772aea55d062d0de12940539885f88451030205031d83a507da58d8b1c0144262e504094f931216a4283c54b152f10a81b440a094ba2cbc004030c968b101231104f588c7⟩,
⟨5779,0xdd589281f20d8054028013208804381c40d0061,40,0x28fc52c80cb01a00d6e14e42e0046108d4162471f849c09683b64b4988540da2202428d00131888529ca639638028842fc0a094ba2cbc004030c87c307da202040c063b118e27ac989168b⟩,
⟨5780,0x33210007c83a81b00b805802a4110087,4,0x259e58606e19578⟩,
⟨5767,0x66882000f907503601600a90500264110087,21,0x121c259e37c0b0b959b2b304190833906b20ca12d06d70ed01cd85a507220df51c8c5a1c28d10bf⟩,
⟨5746,0x375624a07c8360140099044021c0e2061,45,0xaf220680434b39058920d612d0768168a18ce32b45570ab019645918b4986e50e0a5a1c98b9410253e5a2c28d144218b43110a5010bf157e0504a5d165e00201864422863b26240e941f688c713d658d8b1c0144⟩,
⟨5764,0x6eac49419907c82e8140099044021c0e2061,40,0xbca355c2e011671c0a5a106c995b42b3655b0aaf15862af255e0abb95752ae8316885f8845074a0fb4b1b1638028818aca8b165e152c1864507863b118e27ac9890bd1253e504086b9672⟩,
⟨5764,0x375624a07c82a0140099044021c0e2061,53,0xb8904ea09d0216804f00ee01d41778e01263e354c2d085a7089e16246d10ed42d0821704bc88090dca3110a5014e61a700504a5d0010108a202040a03a507da58d8b1c01440c542f44507863b118e27ac9890a960c325458b2f0e40253e504086b9672⟩,
⟨2247,0x1bab12503e4140099044021c0e2061,15,0x5178420965f2d084a7c451141021ae59c842288c7262427ac62d0144⟩,
⟨576,0x37579d012586701820a004c82401000610280124060005,17,0x35c048015cc1028052079841702d583a5030a0530a43165e2c6c58e02980c58⟩,
⟨5746,0x37579d012583e41e00d806082dc1600a805002641100870308140092030,63,0x50d88eb93bc259841c048e11a5236422887c60af5271e44a4588910426ac4e786fa0dfb1d6a3e1482e0d8d1f3a43ac7ab114b13a4364c12012db263e4c806ae09d72b685604aaf157a2c3e5864afd95ef2bbc55d8abc15752ae812c86d20db00a3431686f08010217e2afc8750c5827f64ba051d0e40⟩,
⟨5764,0x37579d012586641f20f006082dc1600a805002641100870308140092030,43,0x2ffc5a88f8520b817947ce90eb0b803d588a589d21b26355c12013201ab856d0ab615812abc55e8b4315762af055dcaba957418b4378400815162cbc42fc55f90ea18b04fec9740a3a17a243448679672⟩,
⟨5746,0x1babce8092c1f20f006082dc1600a805002641100870308140092030,41,0xd5c0a844b4460411d71be25178a1b142c2c2c57e0ac30e6f2b6456c04e9114b1be417002c9106720d616240a60da21da85a105e896721c800040a4315162cbc58e085f8abf0a6031609fd8a3a⟩,
⟨1941,0x1babd37099849619007f03e81600af054028012208804382000fa0710280124074030,13,0x6be0f2a1d0c5a207ed16684e287610df30fa854bcb2f0d57⟩,
⟨1941,0x1bab0cc83e41820b0054028013208804381c40c2030,65,0xb74153e2a7063105422cee2ac059f8b440fda2cd09c50ec21be4162489d10aa0f2a26c84e901791b264b6c6a98d5704801fa898f93201ab8275cada156c2b025578b0d15aa2aec55e0abb95752ae831680080c442a2c54bcaa8165e2c7042fc2980c5827f625f05f512e814744a7cb3908c7152c18640a20cf1⟩,
⟨5764,0xce8092c2c011004802000c20580280124060005,13,0x35c0c5615cc1028052079816ac1d2814c2c6c58e02980c58⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨3588,0x6eaf6a426612588743300fe07e03e41b40d605d02a013a099048821c1000710280130092030,10,0x3828cad0e861fb459a0af525b63810b0d0abf⟩,
⟨3588,0x375610107c83041600a8050027413208804381c40c2030,54,0x9f08a10e0a5998b230af417ee3b08ac015691c082c105a885e51bea15cc76a105c224816aca210c5a29743160974129f2ce433c49e18e6c096c1468b1c13fb0fd454bc6ab932002f2354c98f96841ab82f446d80795118e2a5830c81442a2c5218b2f0010⟩,
⟨5770,0x37ae27e133092c43a0fe07e03681ac0d405d02000fa07103081680b005602480c0028005,15,0x31885ba07ef2cd42c280b38af51a0e4b6c9de161a152c1fa8a978179⟩,
⟨3588,0x1bab08083e41820b0054028013208804381c40c2030,45,0xd421a7e4e2876115692d142cd06f90bab167e17002a100d30b24162470216841aa6355c98f93201ab80040a4315162cbc14c062c13fb17d44ba094f9672152c18646788e6c096c1468b1c0bd11b601e544638144⟩,
⟨1941,0xdd583e41820b0054028013208804381c40c2030,26,0x96891d728bc5174a1b142c277c5858afc09d11c0812d873607950a3433c462d1638217e2afc30c93fb25d0051051d08c7⟩,
⟨3588,0x4481a8075030417e0b705802a4132087,3,0x3d587388de1⟩,
⟨5746,0x375626612586a03200fe07d02c015e0a9050024411008704001c40a0030,8,0x16681fb49c50cb21d843bd06f98e8a⟩,
⟨5771,0x1bab0cc84041f20c1058028013208804381c40c2030,61,0xb280fda4df49ab0cb21d843a4c74290fc1be43634804119f24a044e87a81672253e38104e914361b26370012012db2b685770acd956c2b025578b0d16022ba85720ad5157a2aec55e0abb95752ae833c462d0de1002042fc55f8a960c3243a862c13fb25d0051051d08c70f2a3570990131f⟩,
⟨5779,0x19807b03681820ba05b82c01520a004d8264122087,6,0x8a590eb2af8394c7018e56⟩,
⟨5781,0x1bab08083e41820b0050027413208804381c40c2030,50,0x55816660fda2bd059a0ec215ea517cab68b041cc256705a88ef40bca39106fa85731da816ac62d0c580fd454bc6ab932002f2354c98f93ec253e5a4cb420bd11ab82a5830c9516290c597800813ef1b605a2c3ca92e827f6051087508c7⟩,
⟨5770,0xdd584041f20c1058028013208804381c40c2030,48,0x1d0a5660832168a1d9c2cd071f8bab167e17002a100d30b241624b4a929f2d265a109f613ef17a212d86d80e6c2d16354c6ab931f2640357028d0010290c5458b2f1638217e2a5830c853021d431609fd8bea25d0231c0a20795⟩,
⟨5746,0x6eac49622508003e81e80ee07503041740b805802a414009d04c824411008704001c40a0030,21,0x167224b23f207a8156d233e56d0ad80e441bea41148b48ed420b844906f095762b344a3094f8e56⟩,
⟨1941,0x6eac1f20c1058028013208804381c40c2030,61,0xd4c16144e2857a8b2c166859b871f8df214da29c460405c00a8416482c4967214ec338066d81700fec1fcc65912d128be5178a2e9436277c5a1094f966d219e43445e88e562c2c5a1c4e8968a0f2a28e862d0010290c5398a8b152f2cbc58e085f8a960c3214c062c13fb17d44ba04638144⟩,
⟨5746,0xdebe9bb3a024b05402401000710308124060005,22,0x61f86be166801b41a8835303f815cc1028052079816ac1d2814c290c58f0b1b1638152c25f03f5152f⟩,
⟨5770,0xce8092c280080030810406e030,2,0x2fc064a⟩,
⟨5771,0x34dd9d012585002500c005402000e206102480dc060005,9,0x72e04a21d0c02b81210e0859044f4168a⟩,
⟨5781,0x6eaf3a024b0db03e41800b7053025810006102080d806001f,9,0x12bb1aae22342ed09b20c1a1928a6a165e⟩,
⟨5782,0x6f5f4dc19007503001740b0054028012208804382000e20500248100074030,25,0xc670cdc1ea86f9877e0f82250835b07f60fe6091c12896780e86015c09087042c8259184f40951002052e83f5152f⟩,
⟨5783,0x6eaf3a024b10e86401f20c005b82c014009d04b024410e080030810406c030,7,0x5a5470985730b56316897415a4⟩,
⟨5783,0x1bab0cc83e41600a8050026411008704001c40c2030,46,0x3120af218103b086f88df2021a43ac2c496971c8059184d906d10e0a183432501412d2c55b0abd15862aee55d062d14a02c702a588750c5812f84ba05ed93fb17d459c8b458795118e18640a214d4297459786220010⟩,
⟨5784,0x1a6e094030016c0a8038812406c005,4,0x13d0050445006d1⟩,
⟨5785,0x7b037817c0b805b82c814009f04b023810e036,4,0x2b1456a06f88890⟩,
⟨5786,0x19d01258500180080030810407c030,2,0x306864a⟩,
⟨5787,0xdd584041f20b0054028013208804381c40c2030,45,0x2470e86015c09087040f8259044f4169a228e26c8b4c8df20b8030202c905420b124fbc5e8905c20ca3b646d10e402d305a5cb4596721ab8004062214ba29a85458b2f1638028842fc54b06190a6031604638795⟩,
⟨5788,0x35919d0125850025011c06f030016e0b0054028012208804382000e2061024810406001d,16,0x2ad856247610df115e459184d9010d0e0a5a683250141002037c82e00592⟩,
⟨5783,0xdd583e41600a8050026411008704001c40c2030,50,0x13480571a0436cc382164b2c8259184f409512d3830202a1058917a2417076c93c31b44390025b0e6c2d305a5cb4596720fd4146862d001018885280a5d14d42a2c54bcb2f1638152c18642980c5812f84ba05ed93fb17d4231c0a20795⟩,
⟨5783,0x6eac1f20b0054028013208804381c40c2030,44,0xd6859980b8014317a2369c95d96980e5c0944b3c074300ae0484382164b2c82334cb23146a1aae27a04a88d531884283c62096972d3631680080c4429745398b2f0a960c3243a89fd897c25d0231c0a20795⟩,
⟨5787,0xce8092c2800f906002f016e0b005482801320870400184082030,11,0x39cc72f10d413645990451169a2d1431689fd8e57⟩,
⟨5788,0x1bab0cc83e416e0b0050026411008704001c40c2030,48,0xcdc1e886f987f32d081e447a8068f195a2aa0a318e711ce03700acd95772ae8510862d0de100205218a8b152f217e2afc54b061918b02fa8ab58e562c8227a0622164b2c8c2544b4d8da92d2e5350b2f097c0f2a4ba04638144⟩,
⟨5787,0xdd583e416e0b0050026411008704001c40c2030,47,0x6c053b0df22b3805c0875814c1ce032b45e8905c20c84f0476c8da2096c39b0b4e09512d3655f072b8e8b1b523958720051a288431680098010290c5350a73165e2c702afc54b061921d44fec4be12e8118e05103ca9697⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1571,0x67404961cc0e505c02c01480a004401e60c405b02000e20610248104060005,27,0x2df053886230c5605c0b420cdb15501fccb258cad2c8c2284b45064a28843168b1c0abf152c31605ed93fb17d44f489f01463⟩,
⟨1571,0x69bb3a024b0cc85c02c01480a004401f20c005c02d81600a9050022010e0800388184092030,39,0x1fac5790c661d8429d06c401702d082aa03fb164b195a59184f409510c464ca4a31942c27a43700acd956c2b9e56dcae415772aea55d0a210c5a00202afc54b0c5812f82fa897407ea⟩,
⟨5788,0x67404961980b004401700a0048021c1000610280124060018,6,0x5e884b42d0805300081638⟩,
⟨5789,0x33a024b0cc05801700a004e821c10006102800fc040018,9,0x62b0a922f442b984b40b5658e02980c58⟩,
⟨5790,0x33a024b0cc058028011c08083e41800b605802a4140099048822010e0800308140082030,29,0xeed2b3441909f6156b1d9c3b647610e3f1be42bc82e0010d0b241624b4e964611425a68b45064a002042fc9e18e6c096c1468b1c13fb⟩,
⟨5791,0x36a5a6dd1f66884cc24b0cc05c029010107c83801b40b0054828013a099048822010e0800388140092030,28,0x166829bc9c5135602e01fd87610cad28be5774ab68d8e1cc2567077a0e441bea4fb05e88ece0968417028d0cf1002042fc55f90ea⟩,
⟨5790,0xdd584041f20b0050026411008704001c40c2030,61,0xb34271429b476101700fec55b4656945f2b384f047428f440a8441909f60bd11d9c3b6471f8df20b8016482c4969f13d02544b4f144218b4378400814a0157e14c062c13fb12f84ba094f8e6c096c58e0b4e06232d365a5c3ca952f29cc535062208c7152c186485f81442a2c5218b2f051a⟩,
⟨5791,0x35919d012586602c014008e03001700b60580280132091044021c10006102c0140082030,25,0x156c2b123b087e20af21c7e37c808685c00b1259182a48c082d3a26c8450862b2d345a28325051a002058e02980c58⟩,
⟨5792,0x364617007502000e40710360140092030,5,0xaae18ba1fcc3f787ea⟩,
⟨5793,0x6c8c1d407203881a80d2049,3,0x31745570ab0⟩,
⟨1571,0x6eac1f20b0050026411008704001c40c2030,63,0x40cc598839f233e48f83e707910efc2bc83d507eb0fdc317453a01700fec5a8466d96a01a044f08b2596412c8c27a04a8969f17a25a1cb4f040a2d384f0c25b0e6c0c465a6c3f5051a18b40040622148629405350a7315162a5e5978b1b1638217e2a5830c897c25d02f6c9fd8bea118e05103ca9697⟩,
⟨5787,0x3757ac8d4de7404961fc08003cc12007c0308124060005,12,0x15e4354005383cc224a0e940a614862cbc58d8b1c0d53⟩,
⟨5787,0x3757ac8d4de8fb3a024b0cc84001e00d606a02e01600a9050026411008703e0184092030,21,0xfb2245a4e207bf0ec21b105a6ca16159b2ad85884afe93bc2aec55dcaba9574002031609fd8d53⟩,
⟨5790,0xce8092c29011003881a00c205802480c0022005,6,0x3b81fc018401481e60a96⟩,
⟨5791,0x19807f83e41b40ba05b82c01520a004d8264110087,8,0x21d641708a6157c1b44394c95d8e56⟩,
⟨5794,0xfd06682c014009d04c824411c088,4,0x2ad8560c7611002⟩,
⟨1646,0x1bd7d91eb235379fc0c803a81600a9050027413209104702200e4071035014009a04902380c0048005,12,0x18ba05e053a09900fe419b83d387911f3a3df8a9796a1⟩,
⟨1646,0x6f5f647ac8d4de7f033010007e83e41d40da06b02c01520a004e826412208804381c80e206a02c0140092030,24,0x201048b0acd0e6d2ad655a8ab4866e00ac09d40b38af22d4439106fa8ece224a417067890bf02e05a84a730010⟩,
⟨5795,0xdd586602000f906d035819a0bc0580280132091047022010e07c,6,0x6a816211cda55a8ab48ec2⟩,
⟨1571,0x37560f9058028013208804381c40c2030,71,0x351869f938a16682988b330b080614167c0b3807415e45a8c8338ece1c7e37c82e005920b1219b894f969f074a5a78b4d81702d4234089e1164b2c82334cb2310d6219e43445e88d5713d025446a996871884283c6208d5c0c465a5c3ca8cf118b40040622148629cc53ccb2f16362c7042fc54b061921d425f09740bdb27f62fa84638144⟩,
⟨1646,0x35379d012586702fc1600a402f014009d04c824410007f03e81c40c806102c012407c005,17,0x17014cc5a845ce8c671a1859405fb099d16a217942b9905c0b56316854b0c58⟩,
⟨1941,0x1bab0cc83e41600a8050026411008704001c40c2058,61,0x138a16684a7c7610b3f229637c82a110eb0b1219b8a7315162aa02a5829810ea18b05918407957a2b02355c96d961a264026c84e90d932abc55d4ab615772ae80e941f416422c6c58e085f95b42af005e46a9931f13ae55d8411895b12f84fec97408c70288316841d8c440c4659780080619⟩,
⟨5783,0x6b2353623011208743a019c0c805f81fc0f207003681b00c806082fc1780b7058028013a09b04c824411008704001fc0e2061,23,0x420868e93bc132e44a4598910426ac37d06fd8f851d6a36347ce8f561c8033c462d0de12af457ac4d9105c⟩,
⟨5787,0x375619907c83601600a8050027413208804382000e2061,68,0x6142c280b3833115e43ad47610df321545a5c5fb905c002053ccaa8165e152c43a862c15792b545604aee09d21b265578aba956c2ae80e941f416422c6c58e0ada0d572640354c98f89d72aec208c4ad93fb25d0316841d8c44154a1e545f50d28157e186469c10bf2c965918407862312f8231c0a216182af057e4abb8cf1⟩,
⟨5795,0x3591a9bce8092c3341900a603041600a004e024411008703e81c40c2049,18,0x1850b0a02ce2bc81988ec20b6a37c82d3859221d616240081638152c43a89fd92e8⟩,
⟨1941,0xdd586641f20b0054028013208804382000e2061,35,0x5a6c5e896a3154a1e546a9931f13ae55b0abd15762aee55d062d14f32cbc18649fd8bea104620ecb23080f074a0fa0b21095b12f84ba04638623188858d8b1c0144⟩,
⟨5787,0x6eaf591a9b08083e41c00c1058028013a094048823811008003081600a001f,15,0x3b08ab60af22b062c105fb0b510bca354c6ab931f26405458b2f1124⟩,
⟨5796,0x4001f20f007503681ac0d406403041740b805802a0140040,10,0x96891d728bc5174a1b142c277c5858afc09d1⟩,
⟨5787,0x3757a9bce8092c33010107c83041600a004e826412208804382000c2050,15,0x5a6c6fa85731da841702d58c58278639b025b051a2c704fec5e88db0⟩,
⟨1941,0x6eac1f20b0054028013208804382000e2061,50,0xb35016816f82eac2a100d30b125a6c6a98d57263e4c80b520bd1096c36c073607952c960e94b2303e81076208c407851a19e2316800815162cbc58d8b1c10bf157e2a5830c853018b02f6c9fd8bea2c84256c4be12e8118e05106220623⟩,
⟨5797,0x33a024b0b8058029011007982000e206102480c4022005,27,0x6541ae036828f605c0315807e057e2aa05a9164b195a59181f583cc07c00f8ca210c5a0026018455f8a960a6031604be0bea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5798,0x3757a9b0cc83e41820b0050026411008704001c40c2058,46,0x33716a329e65540abd158128c626c84e90d932ad855d01d296a51b80566cabb87950c4654bca8b14e6290c58d8b1c155e2aea42fcada15781aae4c800bc8d53263e275cabb13fb25d0051062d0a3a118e59780080619⟩,
⟨3076,0x1bab0cc83e41820b0050026411008704001c40c2058,53,0xc6614c42bd059a0b0a27142d4c0b80ec2196436206de163119a85918b530c04152c55b0a2f83a52d4a54bca8b14e6290c58d8b1c129f108251786e0159b2aee42fc3ca86231aae4c800bc8d53263e275cabb13fb25d0051062d0a3a118e59780080619⟩,
⟨3076,0xdd586641f20c1058028013208804382000e2061,68,0x27142cd07610b3f1b1022f0450963118da59185ed164b16fc2aa054f8a9c180805e46a98d5713644c7c990129f13a4275c4208d9314745108aa80c5827f62fa897415742aec5578aba956c2b6855e09e913e0285850d8a2f145f074a5a946e0159b2aee42fc3ca8c5a0c46231c30c952f2a2c5398a43165e002058d8b1c0144⟩,
⟨5798,0x3591a9bce8092c32016006b028013a091044021c10007203881a80c2058028011c082031,22,0x5790aff1d8237d05ba85e714e20b0c315062b0f341f0c3250061002031604be0bdb27f62fa82b985ab⟩,
⟨5799,0xdd586641f20b0050027413208804382000e2061,63,0x2cd09c5030002ce1e4494f935615e43e7419881b21d8437ac7bf0d882c8227a0b530cf100263110ab615dc1a0e4f80a16145f28c60e94b529516290c58d8b1c0b522a5e518453b01701550592cb230bea18b0231ca73165e00202a58656883d180805103118dc02b3655dc85f8795157e1864a210c5a⟩,
⟨3076,0x6eac3320f9058028013208804382000e2061,57,0xb34271429b894f935603643b0870c0df20a8443ac2c496a714ec05c0554164b195a591841e8c04074a5a94a2f8dc02bb8566cab6157a2aee55d0678944218b4004c008148629cc5458a97965e2c6c58e085f8abf152c186429810ea18b04fec5f512e8118e05103118795⟩,
⟨5797,0x6eac1f20b0050026412008804382000e2061,40,0x1da806107220d531de84c7c9f609d71b5c27a09df0e610efc5a941f003e307da0e9462d001018885218a5014e62a2c54bcb2f16360c324fec97406230f2a39b025b0c04118e1468b1c0144⟩,
⟨5787,0xdd5ea6f3a024b0cc03e41e00c105802a414009d04c824411008704001840a0049,45,0xb3414c24e280b8166e1d8432c8919122c2ada57f4a2f943628583bd080415b42b624ef8acd09d313a239106fa929f2d363b50701912418b40040a73165e217e4fec5f512e81cd812d828d163814742f446d8164b⟩,
⟨5742,0x1babd4d86401f20c1058028013208804382000e2061,51,0x59b864f0a7118ba05c05840cdb2d420c28186859f02ce2bc81988ec21efc316800814e629e64f0c9e10d022c962f6c9fd8bea1cd812d828d054218b014c05e88db02a2c59786f905c00b241624b4d8c040f2a2a5830c8cf12c70231c0a216a5⟩,
⟨5742,0xdd5ea6c1f20c1058028013208804382000e2061,27,0x4fb08b48eed2b685668ab6956b2cdc41908338ece1c7e17002c905892d3633c4b1c10bf152c18643ca96a51b60231c6020144⟩,
⟨5787,0x1bab08083e41c00da06c833018209904001c40d406102480dc03e005,18,0x57a1666160822f05a881790ba017946a98d57263e4c8062d15162aa0597854b0bd1⟩,
⟨5787,0x1bab0c803e41820b0050027413208804382000e2061,63,0x29bc59a07a902e04d586a9938a19645774916145f1de856d0ad893be2b34274c4e8969b0f223e747610deb1efc33c462d001029cc54bcb2f10bf157e2a5830c8c5827f64ba03ca8e6c096c1468b1c0a3a17a236c066a16412c6244902b985ab0288231c94f88a11c065a94b23166e1bea391076a0c04⟩,
⟨5787,0xdd583e41820b0050027413208804382000e2061,17,0x13ec22d23bd0ada159a2ada55acb4d8e441da8449085f87951b60231c6020144⟩,
⟨5799,0x3757a6cce8092c2020f906c83301820b0054828013208804381840be031,15,0x4e28a2f8b341cc24a7c59f8dbc1082355c9f613ef264042fc9fd92e8⟩,
⟨5799,0x3757a6cce8092c3200f907803641ac0d406082f01600a90520280132091047022010e06102f8140092031,29,0xa6e166805c09ab138a19645774a2f8eed2b684ef8acd09d313a220fcb538ec21bd6316800814e62cbc42fc55f8c5827f64ba051d0bd1⟩,
⟨5742,0x6eac1f20c1058028013208804382000e2061,40,0x27d845a477695b42b3455b4ab596a720c8419c7670e3f1be417002a105920b125a6cb23166e17a236c067895162cbc42fc54b06190a60316031187951cd812d860208c70a3458e00a216a5⟩,
⟨5787,0x1babd91e9b44cc24b0d483e41d40dc06d03641980bc05602a414009904381c40a0049,21,0x166614c405e459a0d5302e04e289158cad19a0517c730959d28840040a73165e157e592cb230bd1⟩,
⟨5798,0xdd586401f20b0050027413208804382000e2061,64,0xf220c00b20939e166827a09c516a628be05c05a9121d1964468477a0eeb2d36059c5790f9d1f503e9c1988ec21efc31680080c4429cc5458a97965e152c1864875079527865a949e10d022c96591841e966e0c462f6c9fd8bea1cd812d84638bd1096858e00a2051a253e36886fa8e441d9c417085f8c04⟩,
⟨3062,0x6eac1f20b0050027413208804382000e2061,48,0xa8c18a85a88bf61aa648b09f611ab1de84020775959a2b0239b4ab5956a2ad25a987220bd11d9c15cc25a105c0b5633c4a8b165e217e2a5830c853018b01e549e18e6c096c301028d163827f6231cb529646107a59b80a20623⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5798,0x6eac3200f9058028013208804382000e2061,70,0x423085f129610ec45007c216f826543bf0a7114ec27a0b3301700b282c20418879b02f618a8185059f02ce2bc81988ec21efc316862214c729cc53cc5ed8bea0f2a4f0c73604b60a344fecb259646107a59b831180d3002037c8b5290641d9c42fc2a10bd11db238fc2e005921808316029808c7152c18642c48bf62c700510a8b165e⟩,
⟨1941,0x37560f9058028013208804382000e2061,77,0x12f31aa6336cb35016816a62df06700a71280c4fb00b8124a1dda32b4a2f945e1f883958acd16211cda5898ad515861dd255acab515692d4c30202a1106420ce41ac5e88ece1db238fc6f905c001a616482c48bf62c96591841e966e2d4a12d87360c040f2a1468a210c5a00205398a8b152f2cbc58e085f8abf152c186429810ea18b04ba05ed93fb17d4231c0a20623⟩,
⟨3062,0x37560f9058028013208804381c40c2011,20,0x2cda27a0b43877e07d00f801f18c5a2c7059084ad897c25d0231c0a20c441ab820783ca8623⟩,
⟨3076,0x34dd9a212584001f20ea06d03201740b0054028013208804381c4080031,9,0x16a4096c39b0abb09d11076146867890bf⟩,
⟨5000,0x1a3e0cc84001fa0f007003681ac0d405c02c01520a004c8244110087,14,0x7d9122f27103b087bf0d882b3655b0afe93bc2aec55dcaba9574⟩,
⟨5742,0x6eac3200f9058028013a099044021c0e2061,71,0x2cd09c50a6128be2df090e8aff1de80c280b3969b15e43e747d403311d843df87220df51d9c449482e14f317b62fa841a90d602e02f44a73165e00202a5841990d52c96591841e929f2d3e4e204f4166d219e4344b4383a517ec58d86a98c4118b042fc6788d571884301040f0d5c0f2a188c55f86192c70311062d12e827f6051087508c7⟩,
⟨5742,0x375619007c82c0140099044021c0e2061,39,0x167c185016715e40cc47610f7e1be417002c905892cdc0040a79965e152c20d41d28bf62c6c4358b23083d2cda5a1c602081e1ab84ba09fd8abf0c3258e06220c5a118e1e540a20623⟩,
⟨5787,0x8842000fd07a03cc1e00b805902a413a099,5,0x119f24584110892905c⟩,
⟨1571,0x1bab07c82c0140099044021c0e2061,54,0x88912e91aa0419c7670e3f21d65a6c968945e2c2c57e0b1095e6251439b4abd156b2ad455a4b37169f271027a0b3690cf21a25a1c60203a517ec51a86ab8d53188420786208d5c0f2a188c6788c5a188858d8b1c10bf157e18648750c5827f64ba04638144⟩,
⟨1941,0xce8092c2c014006002000c2058028010406001f,6,0x2a4862b2d3419282980c58⟩,
⟨3062,0x37afa6ece8092c1800a804001c40c205802480c003e005,22,0x3f0816702e009d40a1874300ae0484382164113d01e5400994e62a2c2a583f5152f11445a2ca6a14ba⟩,
⟨5000,0x6eaf4819d012586d81f20c005b82c415009604001c40c204902080d803e005,11,0x1ef88e585c50e085a54b4d014129745350b2f0845⟩,
⟨5000,0x37579d012586d83380f906002c41500a004e826412c0800388184092005,35,0x40086a98af20f5c1e9c3bf07f3048e1d0c02b81210e085904b2309e812a24e205528bf60ae616aca978a9617d4256c4be12e82ce45a60b45884529a852e8b2f0c44⟩,
⟨5741,0xd91ebdb58e2300db03d01d40df06e036019a0be05c02dc14c0a004f826411c08804381580a8036,12,0x266e413ca0f0b7c20ca4d549a8088d111636144488e40⟩,
⟨1449,0x1bab0cc83e41b00a8050026411008704001c40c2041,76,0x28dc355c2d487ca283c1ef87a80e91239659b4a350d5315e4169c5ff8aa4153e2a70312062f0a843020b2588911be259184d9010d0e081c14b4d064a02825280a8b10bf152c14c062c0bdb17d4256c4be15792b0c58842c496381be443ac9c40e402d305a2ca6a14ba2b0255d479c0c5a1bc2569087512e827f655e8aba1672108a188c463861902883110b2f0010⟩,
⟨5741,0x1babd3706d833c0f906002c41500a004f825811c08704001c40a004902000e806c01e,39,0x355c4d092bb181016b46800cff111a37c4a658c5f24a21ea8a5894af0d6c1f043bf01a50d761fd83f982472cf01d0c02b81210e0859044f400132aa01fa8a9788452d3052e8b2f0010⟩,
⟨1449,0x6eac3320f9054028013208804382000e2061,42,0x44890d4136416a4b4d166d1be41648875858927103900b4c168b2b023ce0abd15a42b0c55e4aba957418b43784a5d14d42c7042fc54b10ea27f625f09741672108a188c463861902883110b2f0010⟩,
⟨5000,0x37afa40ce8092c3300f907503041620a004c824411008704001c40a0049,19,0x5998b258268028659185e8922400ae36c081310220dee0040a7313fb25d01fa8a978845⟩,
⟨5741,0x1bc0da06b035017c0b805b82c814009f04b023810e036,5,0x13bd28bc561cb4c8df1⟩,
⟨1449,0x37560f9054028013208804382000e2061,55,0x1fd83a187d30e081f04b2089e81aae5a688a61251136459b46f90c080b8015085fb058917a241708328ed91b443900b4c168b271012d873605a92ce4146862d001029745350a8b152f2cbc58e085f8a960c3214c062c13fb12b625f097408c7028831104228623⟩,
⟨3062,0x33a024b0ce05802200fd05002641200610280124060005,26,0x5528af20c5244b05ff8f852c8c0cc41ae01150ae607f010280a700a40f30892905c0b560e940a616362c7014c062c0bea⟩,
⟨5000,0x375619907c82a0140099044021c0e2061,49,0x10cf2d0c369c85e12bb2d301cb8128874300ae0484382164113d03ce05fb16182b0255e0aba957419e231686f0801018885218a5d15162cbc42fc55f8a960c3243a89fd92e8118e051042286231ab8283c6ab8c4228d4354c62085a9⟩,
⟨5741,0x1bab12586601fa0f905002641200870388184092030,27,0x5a78656811517a238d0ac003cc096841705fb03a502981468a210c5a00205218a7315162cbc58d8b1c10bf157e2a589fd8144⟩,
⟨5742,0x1a6ed2004a02000ff07e83a81820ba05c02c414009104381c4092040,17,0x12ac112a277439715b004a21d0c02b812125ea3ce081310220dee37840080845⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1449,0x1bab07c82a0140099044021c0e2061,48,0xd6859980b8014317a23b6472016980e5c0944b3c074300ae0484382164b2c82334cb2309e812a259b8b3693881aae354c6210a0f188235702d48c5a002052e8a73165e217e2a5830c93fb12b625f097408c7028831104228623⟩,
⟨5000,0x1babce8092c3380b105002641200710308124050005,31,0x27a03bf169a0d863104036835b06a215cc6a981fc040a01481e605ab17ec0e940a6148629a85458b2f16362c702a58298095b12f84ba06220845⟩,
⟨5781,0x6eac49619905882a414009904381c40c2049,13,0xf50203640709c415812aea55d062d0de100204ba00a2076c⟩,
⟨5741,0xdd5892c3300f905002641200870388184092030,11,0x354c620966d2d381468a4315162cbc051085f8a96⟩,
⟨1449,0xdd583e4140099044021c0e2061,37,0xe401c742254451168a141e4a5ca2f15a513d04f047a892290746406c80e101f081459b425b0e6c2d2a16a4422862325d04fec46386190a3431686f08c4429a85978b1c0144⟩,
⟨1561,0x6eac4940b0054028013208804381c40c2048,55,0x3a4494f941d035c5040996105315083c147180f0a2b8855d86fa0ea52adc55ac5460b3115e42d80b2614612ca034c859c0afb16da32c83b187ff11861b944048c5a0026004062205a9141e25bc6620cc5074a0fe04f5952f2cbc58d8b1c01442c96591866a0a80⟩,
⟨1571,0x45217005c02c01520a0048822010e08003881ac0c2030,11,0x36f85b00cb20ffe230c62d0cc4198a3350ab6159b⟩,
⟨2247,0x6b1c3320ea07402e01600a9048821c0cc064,10,0xa30941d18da46847120e85288455e4acd9577⟩,
⟨5791,0x24a0cc85c01600a9050026412208703881ac0c2048,24,0x16642a306fa0e741bd62d8059c0b6d16a432c8463959b2ad855dc62d0a0f13d642f89890c7f192e592cb230cd4⟩,
⟨5797,0x1a40ce806602800d805c02c01520a004c8244110087040010406002e,7,0x39003db12331db25a447031638⟩,
⟨5798,0x6a6c1d40e806802e816e0b00548280132091044021c09c04c,13,0xfa0159e3d406fa0df32b303ae46f58ef42ad63a2c72b0de1⟩,
⟨5799,0xdd5e9bb3a024a0e006703300e806802e81600a9050026412208804382000d60610270130090030,31,0x16242cd90020bf42bcc4d90a8c142e25108b310ca15083150a08129f2d4c5a944ad8c5a29a859784b787d2187c58e0b230cd40c8827ac85f1312⟩,
⟨5800,0x19d012506d833014007402ec16e0b00548280132091044021c100030,16,0xb18173c45585b61116162477a1290254c380c7458e402c7027ac85f1312⟩,
⟨1571,0x6eac4940b005002641100870388184090030,45,0x12de11ba45985420c5428201dbc94f96a81c0c48ecb5395b32b06569c59c0afb16da32c831187ff11865350b228c44217c1eb43e90cc4198a335061f0a0f26245a7c30c83a507f027acb1b163802882a00a97965e⟩,
⟨5799,0x34db9a212506602380e807083601600a905002641220880438184090020,17,0xaf31d8404345460df50b1255ac6ef0ed90968382028d0de1002027ac85f1312⟩,
⟨5799,0x1a6dce8092833014e08e03a01c20b00548280132091044021c0dc0610280128090020,20,0x69a177c1ba0b320b8037ac6ce8e182ada56706df164c1518432862716a718b458e085f1312⟩,
⟨1495,0x6eac4940b0050026411008703881840a0048,51,0x179cb29862b1a64365c5e885d72cc04f64a2f156b1db216d851c0e03108239587200ede107e4a7ca0816a719642d4862d14a029f454582d48a0f217c3314565964619a85a7c30c83a507f058d8b1c0144150054bcb2f08180c76188c4f59312⟩,
⟨5799,0x6eac4940b7058028013208804381c40c2048,30,0x6991650176c2d805e88d1d2ad63b644208e561c8054f02d49312141e3350b4f8619074a0fe04f596362c700510540152f2cbc20a82eb8623⟩,
⟨5801,0xcd106601b00d005c02c01520a004c8244110087,5,0xdeb1bea55ac76c8e08⟩,
⟨1495,0x375624a058028013208804381c40c2048,48,0x27f04f0c978164c1a342a304fd10ca1508314886710d02d52355c98c099d17d82d745ad0b5728204a7cb5396251c1220a85b685d71030188cb4f8619074a30f81fc0cd4150054bca9e15502cbc58d8b1c0144141e27ac85f1312⟩,
⟨1561,0x69b41f00ea03881a80d2049,10,0x6608d30195a2ae855b9442157e5938b259646⟩,
⟨1571,0x375624a050026412008703881a00c2049,14,0x5e8968012120fb40c283a500205978b1b1638028827ac85f1312⟩,
⟨2313,0x1ac8d4de7402c00e0048823c10e0800308160092041,6,0x2e105c3166217006fa0df2⟩,
⟨5791,0x6a6f3a024a0cc85802380f8078038018c0ba05b82c0140096048822010e08003501840b0049,24,0x21a16282e005891e66384c48b0af2035e3b08484965011e42288a080c5a1bc2004c008163813d655d0ab61577⟩,
⟨5799,0x6eaf53624a080838419c0710340184092030,10,0x59887ed2ca04c644f90cf12624283c4f58a96⟩,
⟨5802,0x6eac49419905d02dc1600a8050026411008703881840b0030,55,0x34c8b3196500b1a2cc42c487ed1bf84ab04d905c022cc3814b538d9d2d3e29d80b80cf129405398a8b153c2c70051085f164b2c8c1fd854b152f141e56d0abc0d932abc55d4ab615772ae8188c30c87050dca0504a5d165e002027ac62205a918b4175c9890e40⟩,
⟨5803,0xd3767403320ee06082f81740b0054029813a091044021c05001e,9,0x6fa1f903e746f905b50b8055d0ab61577⟩,
⟨5804,0x69bb3a024a0cc85801dc0e006c02e816e0b0054028013a099048822010e080030816c0a0028,22,0x5ff8e470c5e43d82f185c30bd45aac7098dfc13d655e86c9955e2aea55b0abb957418b44c487200be8⟩,
⟨5805,0x674049421d08e02e816e09c048821c0c205b,10,0x2e004190b28166c0698e120b120040b1c09eb⟩,
⟨5806,0x6eac49419906c02e816e0b0054028013208804381c40c2030,41,0x16a71b3a3630b560dfc2d5a2a906990aaa2d545280a8b01442c96591867007f6152c54bc5078d932abc55d4ab615772ae8188c30c87050dca0504a5d165e002027ac62205a918b4175c9890e40⟩,
⟨5807,0x6eaf4dc10106082a00e206f0368134074028,7,0x355c99087d31aa61af858507a7⟩,
⟨5808,0x6a6f3a024a0c805801f00f007002c0140091044021c10006a0308160098049,9,0xec215e42424b2808f21144504062d09eb⟩,
⟨5809,0xdd5ea6c49419008083841600a0048822010e0710340184092030,2,0xb538d9d⟩,
⟨5810,0x6eaf3a024a0cc83341600a004e8264122088043818406e030,10,0x2e385b520043e784f593122b0255d4ab61577⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5806,0x375624a0cc836016e0b0054028013208804381c40c2030,51,0x10642ca059b01a617002c48df22d643b085790aa42ca034c855508a22d605040b5896af1b184a984bc96ae19e25280a8b163802884c48b2596460c461fcc3fb06190e0a1b940a094ba002031102d48c5a152c175ca97965e141e27acab61577⟩,
⟨5765,0xd3767404941990a004001fa0ec07083601740b00540280132091044021c10006101d00e0060028,33,0x110c2d1a4ffc7e00e3f1be4314062785c00c88170c2fd16852c84256c6f0963813d65618b1089b222cc364caaf15752ad855dcaba0c5a2b6855e085f1312⟩,
⟨5762,0x1bab12506641b00b0054028013208804381c40c2030,58,0x3f58c67159e2cc445e05e50b804e603f68d57229c4b7c96f16852d0626c8b4111662d62367445594100da24a7cb5714d42aa0051085f164619b61fcc54b152f141e5884ada15781b265578aba956c2aee55d031186190e0a1b940a094ba2cbc00404f58c440b5231682eb9312⟩,
⟨5763,0x1bab125066416e0b0054028013208804381c40c2030,41,0x16b02d5e31508b312a612f25aa86789516028842f8b2307f30fec2a58a978a0f2b6855e06c9955e2aea55b0abb95740c46186438286e5028252e8b2f001013d631102d48c5a0bae4c485e89682⟩,
⟨5762,0xdd589283320b0054028013208804381c40c2030,51,0x1af83d087ce0bf417c84d90b310c884598b280c4e2d62367448108ab28201b4494f96832d04364cada156c2abc55e0abb95752ae833c4a6a0144217c4c48b2306230fec186438286e5028252e80080c440b52316854b05d72a5e597850789eb⟩,
⟨5763,0xd4de7404941900bc05802380f807803641600a0048822010e08003781a80d0061024811c03a014,22,0x5308b3116ec594069916630b420ba817483311bcc31386ce96b018b4592c5e8859b021a00402ca09eb⟩,
⟨5765,0x6b1c4941d80b003e01e00e006c835019008003501840a001d,15,0x2e045ed08f20b4216905d993da114418a89ab941018b42f442ca09eb⟩,
⟨5802,0xdd5892816e0b0054028013208804381c40c2030,60,0x198234c06380c6613f61fb86a992ef18a83148b4295e12c4255acab5168314e805c05e8906920ce41ac22785891db236887018e4019e25280a7315162a7858e00a21312157e5938b2596460c461fd866d87f3152c54bc50786190e0a1b940a094ba2cbc00404f58c440bae16a462d1682⟩,
⟨5762,0x6eac4940b0054028013208804381c40c2030,59,0x4dfc58f8b310f9c1af857907aa0fd631c06608d302cc629d053b05f217d005c032210d328c259405e88c53189c2408b4894100da24a7cb5516820fec1fcc67894d429cc54bca9e0144141e42f89890a962c9c592cb2306230c321c1437281412974597800809eb188816a462d05d7⟩,
⟨5791,0x1a9bce809283321600a404701f00f007002e816e0b0050025812208804382000d406803081600a0049,4,0x14ec5a7c0b80010⟩,
⟨5802,0x6eaf4dd9d012506641f00f0070036016e0b00540280132091044021c100068030814009203e01e00ec050020,36,0x26984d580d60ec42004384c6a9896b2d585ab430d8aa41a642aa8b4f8c5a00260040a5014a729cc5458b2f0abf0dca592cb23070512f255d0ac095752ad85770abb8e40⟩,
⟨5804,0x3757b22d4de7404940f806702f016e0a003881a80d006102c012408e031,23,0x323c95c8cc11aae34c04cb8bb614c43474598882e28c2594062d153c2aa05978507964e2c9620604f59312⟩,
⟨5804,0x1babd4de7404940f806702f016e0a003881a80d006102c0124062005,15,0x29d44958bb61a645ab00b80c5a29cc54f0b2f0a0f152c202098909eb⟩,
⟨5802,0x1bab12506641b00b705802a0140099044021c0e2061,48,0x18a23630762169212d62fa05520d3215545ab06ce8c592d5433c4a5014a729cc05105078a962c96591840c08140c762024b4115811b265578aba956c2aee55d031186190e0a1b940a094ba2cbc00404f58c440b5231682eb9312⟩,
⟨5802,0xdd589283320b705802a0140099044021c0e2061,37,0xd9d2d585a7c5e896aa1c8033c4a5014e62a2c05105078a962c8c25e440496821b265578aba956c2aee55d031186190e0a1b940a094ba2cbc00404f58c440b5231682eb9312⟩,
⟨5806,0x375624a0cc83601600a8050026411008703881940c2058,54,0xb49116617d04c605bb0d53029e05e4a500144217c592cb2308140c765604ada15781b265578aba956c2aee55d03119410253e21504790a0f19e222900b814e6152c186438286e50b52316840486d12d5431100a085d7297400404041682262427aca63965e⟩,
⟨5806,0x1bab12506641b00b0054028013208804381c40c2058,70,0xb48019a17d04598230967011f2068067b14b3291633046318c6218e05ab8a308d0a108c229047901700a3433c400994a0298e5398a9e0144141e42f854b164e2c9659183e18808103018ecac095b42af0364caaf15752ad855dcaba06230c321c1437285a918b44c48a08129f10a81b44b5501410bae52e8b2f001010125a0862209eb⟩,
⟨5806,0xdd589283320d805802a0140099044021c0e2061,47,0x31448b30ec42d2425ac5f40aa41a642aa8b5714a0294e53980a210be152c592cb23063b10125a08ac095b42af0364caaf15752ad855dcaba06230c321c1437281412974597800809eb188816a462d05d72624504094f96aa⟩,
⟨5802,0x6eac49419905802a0140099044021c0e2061,40,0xdf437cc08d0ec41bcc594062709022d5c5040368929f2d5455b0abb8cf1294058e00a20a0f2c8c188c30c87050dca0504a5d165e002016a462d05d7102818ec989097910125a0862209eb⟩,
⟨5806,0x1a9bce809282c00f807803801b20d4058028012208804382000d4061028013009201d,7,0x5784ab596852d602afcb258bd1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5804,0x6eac4940b705802a0140099044021c0e2061,60,0x255849408b30b2a1d1e3a44ada16022ba806a8ab6956918a8314c6270d9d2d5c2d406fa0a762d5805c00868bd120d2419c2c48ed91b44380c7200cf100265280a7315162c700510b180a0f217c2a58b2306230c321c143728141297459780080c440b5231682eb863b2d0427ac98916aa⟩,
⟨5806,0x674033013608f03601700b6050026411008701f00ec07003701700a0040010,18,0xa3e0196032e14e435b85c008c211a871f849c0b123b6425a051a00260040b1c0854⟩,
⟨5762,0x375624a05802a0140099044021c0e2061,58,0x6608c701a60053c4710b7c17d0211845210d328c2594c0b810d0120443385e896ae10a85040368929f2d585aa8404863b1028206040407c32d04102831186192c9c592cb2307050dca33c462d0c44294e531ca73153c028816a450790be26242a580a085d72974597800809eb⟩,
⟨5802,0x34d99d00cc84401d00bc05c02c01520a004a02301100870308124060011,13,0xa10b8025e48770dbc1f04566cac095772aea02e4b1c0010⟩,
⟨5802,0x375624a0580280132090044021c0e2061,38,0x1a905c0114238fc6d10ed42d540cc4102905c0c3232c80ff03f8078802e402903ed0c4606141d28c5a00205218a6a152f2cbc58d8b1c01440b52283c4f590be26242a582eb9682⟩,
⟨5804,0x3320ea06082dc1600a90500264110087,12,0x286441d47298ef41ce038107458e402ae855d8acd9577⟩,
⟨5807,0x674049421d0e006402900e105e02c0140099048822010e0680308140092021,29,0xf50239a06b0877116614ec3e747e00e3f1be4314062881700b1216d42e006440cb416502e18c5a1bc2004c008163813d642f89891586⟩,
⟨5808,0x1babd646a6f34424a110887419c0bf05e02c0152099048821c0e20680308140060020,25,0x59b023416247c59001233e3d408a792de24b21fb45988c5a1bc20040a5013122af4560466d87f32a5e597850789eb⟩,
⟨5810,0x1b230bc03e01d408003881bc0b0041,2,0x5008d32⟩,
⟨5808,0x3757ac8d4d89283320b0050026411008703881a00c2030,27,0x4598b5816b12c7042f870696af28204a7cb5616821b265578aba8c5a262456d0abc156c2aee55d0b550a960bae0510a73165e⟩,
⟨5809,0x6eaf4d99a212507f038019c0cd03b01780b605802801320710378184060020,27,0x442c87b114f25bc41046ab913620b81f4c2c487b70b3617e82ff89b222cc17d445588a129a8597850789eb217c4c48a08129f⟩,
⟨5808,0xdd589283320b0050026411008703881a00c2030,40,0x15545ac869916502d605918b588cdb0fec1fcca97953c2c7016a450789eb2af45604b1096af28204a7cb5616821b265578aba8c5a262456d0abc156c2aee55d0b550a960bae0510a73165e⟩,
⟨5811,0xdd5eb235379a20c804041c20c105802a4140099048822010e08003081600a0020,14,0x5fa86281bea2cfc6f58d571aa6314498c93182a2c59785988e0d⟩,
⟨5812,0x530198071037814009e04d023811006200c,3,0xc145348834⟩,
⟨5812,0x3757ac8d4d87f02000f807903a81c20cc04e82000e407103401600a004f0248104062005,26,0x4fd0cf61a34330489c0c701aa62c205850cdb16a65ad0027827502ce2bc8a79953c16a454bcb27164b14c405c0a73165e⟩,
⟨5812,0x1babd646a6c3f819008003e01e40ea07082c014009d048821c10007203881a00b00500278124082031,5,0xde61f3c40d0b5a0010⟩,
⟨5811,0x3757b22d4d89283320b0050026411008703881a00c2058,53,0x5a116ec0ba420c83310b80379870c103415e4043406985892d685acc5308b3128c23428b2814a02c7016a450796211c1a5abca08129f2d585a086c9955e2aea3168ada15782ad855dcaba16aa02882050b5809eb2624592c0b814e62cbc004054b05d7⟩,
⟨5811,0x1babd4d89283320b0050026411008703881a00c2058,21,0xa7512562ed869916b302e0316800814e62a7816a45a90a0f152c175ca97965e10105ac098909eb⟩,
⟨5812,0x1bab0808384182080038816c09e03e,8,0x168826586ab8d5326324c60aa8165e⟩,
⟨5813,0x24a0cc83fc1d40bf04e826412208a,10,0x8008f50229e4b7892c93122af455d0ac09575⟩,
⟨5814,0x375624a0cc83a81c20bf04e826412208a04001c40d005e02d814009e03e,18,0x9ff91361aa6336c4cb0b5317c826805a20d572d6a54bcaa8165e2c4255d4b5a1312⟩,
⟨5811,0xdd5ea6c494199058028013208804381c40d0061,51,0x16d4198841905dc034c2c496b622cc5ad05988aa42ca034c85e28bc315545accb258de100205280b1c05a9141e42f870696af28204a7cb5616821b265578aba8c5a2b6855e0ab615772ae85aa854b05d702885398b2f081810285ac04f59312⟩,
⟨5812,0x34801a8054826412208f04381c4082031,4,0x104840206f98df8⟩,
⟨5814,0x1babd36674049419906e036018c0bf05d02a413a099048823811a088043818407c020,22,0x24e01af08aa179474505c01ea045182b38d571f3a391cb5a8c5a1bc2004c00814a72cbc4c48aba1577⟩,
⟨5815,0x1a40ce8092833211c06f033014009c04c823811a08703880ec062020,20,0x1f8039102b382ef10420b840698faa0b120040b1b163813d65618aba155e2aea566cabb8331⟩,
⟨5807,0x6eac494199058028013208804381c40d0061,55,0x4d6437793531d265ad8b5b916618a0313c6288c4e1bd63df8b5a0dbc023225e440616442c8c5acc40c16b02d5e33c4a5014e6028816a485f0abf152c05042eb94ba2cbc00404f5959b2bf256d0abc0d932abc55d4ab615772ae85aa8a08129f2d585a089890c5a⟩,
⟨5807,0x375624a0cc82c0140099044021c0e2061,25,0xcd419845918636164b234246cc4638d341d0a38905570ab7156032c8b57959b2aee31682d490be2624175cb4116aa⟩,
⟨5808,0xd63e6884941980b003e01e00e006402c01520a004c824411008704001a80c2050,12,0x2d0a41a42c495e41db236887018e571c804a7ca081312⟩,
⟨1590,0xce8092833014007082c01320910438184060021,6,0x62706440c6c27ac85f1312⟩,
⟨5811,0x33441980c803841820b0054828013a099048822010e061,7,0x37ac6fa8c4e1da812d028d10be⟩,
⟨5814,0x6eaf53624a0c802f01600a004c822010e07103401840b0030,45,0x11a1f1656648320e061b5c3b40b2816832d6405c062d14a029cc54f085f07f619b61fcc31b14d401a600402cd85892d665ac0b258b522a5e2a5855f85d7141e16a4a8b165e19e25abcb551682262458e00a209eb⟩,
⟨2729,0x6b1f3a02660cc04701f00a904381840b2049,4,0x154834c85548aaa⟩,
⟨5814,0x1babd4d89283200b0050026411008703881a00c2030,35,0x3b40b4180d320ce1624b5b16b32a7842f8989017015523164b580b522d542afcb1c151619e2592cb5796820b520510a5014e600201fd854b05d72a5e597850789eb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5814,0xdd5ea6c4940b0050026411008703881a00c2030,61,0x138515dc4ffc99487eb0fdc32206380cc119ec59c05f40c54189c433862910d31c105884ae795b72ad655a8b5b14611a14594053a16b219b61fd83f98c5a2a7842f8989164e02e02aa462c96b016a454bcb550abf141e27acb1c151619e2592cb5796820b520510a5014e62cbc004054b05d7⟩,
⟨5816,0xda96a6f3a02660cc04701f00e106c02e01600a9050026412208804382000d406802c0130082038,9,0xd32124e5940579103409525aa428d1638⟩,
⟨5763,0xdd5ea6c494190058028013208804381c40d0061,56,0x25de0bc06a985a720d60bb87670cdb066237d4b128b531bcc37ac704968318a8313862916b8021a034c2c496b328843168a9e10be02e02aa462c96b016a454bcb550abf141e58e0a8b0cf12c965abcb4105a902885280a73165e00202a582eb88080c765ad84f59312⟩,
⟨5816,0x37579d0125087433819806e02fc1780a004e8264122088043818407c020,20,0x1aae49642f28f5008aa170088005671f3a38fc24e10411f0a3b5082e0c5a1bc2529cb2f1312⟩,
⟨5731,0x6eaf645a9b0fe04001f00ea06f03701b60d005e02c0140091044021c10007103781a80d0058024811c082031,27,0x2cc458f8a61270a2dd89780b981a34354c0bc017918e0330467b166314e820d0008153c2cbc593853b16501a145184b258be8⟩,
⟨5817,0xdd5ec8b5361fc08003b01bc0dc06d83401600a0048822010e06102e812408e01d,13,0xb1f16624e1453093ff16ec354c2d085a72c9629d8b280be8⟩,
⟨5818,0x5200d0058028012401a005,3,0x9d40278077⟩,
⟨5731,0x3757b22d4d87f02000f806f03701ac0d406802f01600a0048822010e07103401840ba058024810406201d,15,0x336c5a996b92cc64f0862d0b52141e54bcb25817029cc59780080a96⟩,
⟨5817,0x6c8c2f00f807502000e206a034016008e038,4,0x14ea24ac5db0d32⟩,
⟨2729,0xdd5ea6c4940bc058028013208804381c40d0061,55,0x598c17700d30b125ae08b308180c7655a4ac096212ad456d0ab68c52219c43406270c5318a83820ab59683217c5ae8b5c88082d6c4c480b814e600202aa462c96b02d542afcb1c151619e2592cb579682028852805a90a960bae54bc50789eb0b5254f0b2f0c5a⟩,
⟨2729,0x6eaf53624a058028013208804381c40d0061,14,0x7450eeb1eb046ac554959a2ad655a4b418c5a1bc242f89891682⟩,
⟨5731,0x19d012506602800f807003201600a9050026412208804382000c2030,23,0x26c8b3005fa27c016502cd935720d21624af20da21c06395cb4888ab253e2288a080c5a2c7027ac85f1312⟩,
⟨5763,0x1a6cce806602800d805c02801320880438200082030,4,0x1c80228476c9691⟩,
⟨5808,0x6eaf34424a0cc06402000ec07083701a00b00548280132091044021c0c2020,23,0x354c2d392ef05d2419c198906b1d9c37d46f30deb0b36034c2c496b300205280b2f09eb217c4c48b128e09⟩,
⟨5809,0x6eac4940b0050026411008703881a00c2030,45,0x95a1b7a4b742f916b1114256d072b159a2b0255e8ab6956b2ad455a4b580c5418a458947048c4e2d0618d8b318cdb0fec1fcca6a152f2cbc58e00a205a9141e27ac85f1312157e2a582eb96822d545abcb230aa9⟩,
⟨5814,0x33a024a0cc03e01d40e006402c01520a004c822010e031,12,0x2cc0517876c8a381082390041f929f282027ac85f1312⟩,
⟨5819,0xd20674033013608f03601700b00548280132091044021c07c03b01c00b8050020,8,0x2d5c1ed872012331db23818b1c040a⟩,
⟨5820,0x33a01980c804701c20d006082c01520a004c824411008703080ec04000c,7,0x34c17785891c305acc0081638⟩,
⟨5821,0x19d012506782380de050027013208e04380ec04000c,9,0xfc01c7e159c17782e101a616240081638⟩,
⟨2729,0x375624a058028013208804381c40d0061,51,0x4598b5c11242d7a5ad0ada159a2b025618ab6956b2ad455a4b5e16ba18a8314c6270c5217a25aecb5b080c0c76206040407c32d625910b230aa918b45280a5394c729cc05102d490be26242afc54b01410bae52e8b2f001013d65a08b5516af⟩,
⟨5809,0x6b1c1f00ea03881a80d2049,10,0x6608aba1a6059386378cc21a682adc5580aae⟩,
⟨1590,0x6eac494190058028013208804381c40c2030,60,0xb50355c7dc8b440ace2bd03ff82e105d204342cd80d30662336c2c48b331bcc5ac0b598e0d00205280b1c0a960c6c31486298c542782382462710ce21a05a0c30c90be2624598cb5796aa2d042afc507814429a831bc6610d34156e2ac055716b10fc654bcb2f09eb1552175c2d48c5a⟩,
⟨1590,0x375624a058028013208804381c40c2030,26,0x8d0941a1d0a3890acd156b0c6c31bc66107e318b454bcb2f09eb217c4c48b4116aa19642ac05570d34156e2aa42eb85a9⟩,
⟨5808,0x35edac8d4de7404941980c805382380e105802a4140099048822010e06e0308140094020,20,0xbce0d342e010d006e83860b548ec220682bc8086858916625acc70680102c7027ac85f1312⟩,
⟨5808,0x3757a9b12502c0140099044021c0e2061,36,0x234250687428e242b3455acb580acb2d625184b2594a029f4597885f0a962d5432c8b2996501a642adc31d89eb262420c855496b60c6c5abcb410abf0bae16a40a20c5a⟩,
⟨5816,0x19d00cc06402380e106803041600a905002641220880438184076020,3,0xcc46f316bc⟩,
⟨1495,0x1bab12502c0140099044021c0e2061,37,0x16b82ada56706270dbc2d7625e440616442c8c5ac0b5b063b103020203e1863619642aa4b5796aa2d04050455f85d718b40040a5014a72974531cb2f01440b5227ac85f1312⟩,
⟨1590,0x6eac49419c07c02c4140099048021c0e2061,33,0x5c0014243b88f6897720801c14b220af420b85ac430c80a70298188c0a08a8007f00f101d28c5a00205218a5d152f2cbc58d8b1c0144108a28c498909eb⟩,
⟨2729,0x6eaf48422110e84001d80c105d82e016e0b1056025810e0710378184082037014008003e010,24,0x28304bc871e92e61aae1f4c1c607a1245817e82e385cf19e23168a6a165e141e21145190a312b4858844559290⟩,
⟨2729,0x1bab125088443a0e0058828013209104381c40d0061,44,0xc5630205e88df12d1837c82db85c0155259bc720129f11445040a8b1645188858e00a210be251228c8ac316210814408879c131218b437840a094ba00201fd854b0a0f19b61f8854008c32a5e59784f58845⟩,
⟨5743,0x19d01250874162099048821c0c2021,5,0xe3f0b8059bc2e189eb⟩,
⟨5762,0x6eaf591a9b0fe06702000dc05e02ec14009d04a02440e206d,9,0xd5316144ffc57911011f3c41047c28cdb⟩,
⟨5762,0x6eaf591a9b0fe06702000e105e02ec14009d04a02440e206d,6,0x5850d5315e444d88959682⟩,
⟨5772,0xd9185e01f00710378184092041,5,0xaaa2d6434c862d0a0f⟩,
⟨5762,0x6eaf591a9b0fe06702000e105e02ec14009d04c82440e206d,2,0xb41105c⟩,
⟨5802,0x6eaf645ac70fe04001d80e105e02ec0c2041010007402800c,15,0x4f089ea0bb325de4b845bb0d530b42169c5ff82e905d45280b2f059b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5762,0x375624a0cc828013208804381c40d0061,56,0xb8010646f90aa41d6c5ae819896aa20682bc8086859b01a61624b4116502d182aa4b25964619b61be43fb07e202822a5854008c300205280a5d14e62a5e54f0b2f1638141e21149448a3113d65884ab615771e704c4862d0de12cde18d8ac095750b5255d02eb8144⟩,
⟨5807,0x375624a0cc828013208804381c40c2048,52,0x1c80361094f941d28204cb059490c71b42371c6fa0ea515182cc4579164c28c25940699164b16702bec5b687632c8c1ffc3728cd4198a33105400c5a188854bcb2f0a0f13d62114abc95d42ae85714abb901f0c6c5604aba85a90bae4c486591682⟩,
⟨1590,0x1bab1250664140099044021c0e2061,18,0x30c86f90fc60504b5796820c6c5604aba8c5a002052e8a97965e0b5227ac42285d7⟩,
⟨5762,0x1bab1250280132090044021c0e2061,29,0xa10b8025dc71f87052c883b5030c814c0c46050454003f8074a31680081486297454bcb2f16362c7005102d489eb262421142eb8636⟩,
⟨2729,0x375624a070028013208804381c40d0061,38,0x55495e02bbe5a1483485891b44380cb48929f1144504067894d42a2c58e00a205a9141e42f89890636157e2a58b2596460df2050454008c3108a54bca5d165e002027ac2eb9682⟩,
⟨5807,0x6eaf645ac7d37674033010007603841820bc05d82a014009d04c82441100870308104060028,16,0x2c484b84ac205c72148170087a0e3f0da2434c76a0e0309681468b1c10be⟩,
⟨5808,0x3645ac7ce8099833011c05c022010e06102c8124082018,3,0x12a45520bd1⟩,
⟨2729,0x1bab125028013208804381c40d0061,82,0x82613d420be3ed086993c01d6c3f445948df4166229845d995d42adc2dd86a996242c445880b1285a10b4e2ffcb5502e905d429d8b5d01702d6040d0579010d0b28166c06985892d5e316455494612c965940b23168c19c0336c37d06f90fec1f880a08a961500230c28d001018885280a5d14e62a5e54f0b2f1638028816a4b180a0f217c21149448a3113d618d880f9022204c5a082eb9312⟩,
⟨1605,0x3756267125028013208804381c40c2048,46,0x83985c01aae173c2f605960b3619142c48a832520380c7201691253e2288a6a165e2c70051050790be108a28c8518863619a81d8c55487370dca407c4f5895b0f7c1e443d69022204c5a082eb93120fa425bc5400c44⟩,
⟨1590,0x1bab125028013208804381c40c2048,38,0xb48876f1508399ca08064515185930b28095b1a641ef83b187910dca33503e907ad12de2a00a6a165e2c8a31100a205a9141e27ac85f08450c6c407c81110262d04175c9890aa9⟩,
⟨1495,0xdd58928140099044021c0e2061,16,0xc321be43f181410c6c2aa4b4108450bae27ac62d0010297454bcb2f05a9⟩,
⟨1590,0x1bab12586641dc0be050026412008704001c40c204901b00c005c028,24,0x1f941ed81ba07b31ce602009c41672074a0040a43165e2c6c58e04ad92e812f8051062208a2152c55d8ac09575⟩,
⟨1605,0x1b22d4de74049619e0b00500140099048821c1000610280124082030,16,0x1f8838fc60405c00c5624243ca8aa42c9631605f5064a13645a6851d1650⟩,
⟨1590,0x6eac3320a004c822010e0710378184082030,32,0xdf239cc45087052c8c191431b07cb2d183380a8b153c0b522288b4509b22d34283c51d0a9602822a00b3f85d7028854bca6a14ba2cbc0040ac31574⟩,
⟨1590,0x375619905002641100870388184082030,26,0x739969511421c1430c87e50c6c31682d488a22d1426c8b4d0a0f14742a580a08a802cfe175c0a2152f29a852e8b2f0010⟩,
⟨2729,0xdd5892c3300a004c824010e0800388184092030,11,0x42e4b4e16720a34004062214862a2c59780a20a96⟩,
⟨5000,0x6c8b5379d0125858028011c0580280132091044021c1000610280124082030,23,0x3ea808d059b0b563b0875a85732ad8557848487952b12561c55206452c960040b1c0c5817d428e83251650⟩,
⟨5000,0x3645a40ce8092c3301600a004701600a004c824411008704001840a004902080c005c028,14,0xb528daa23f222843829646271031609fd88a22d1426c8b4d0a3a⟩,
⟨5000,0x37560a004c822010e0710340184082030,44,0x16ec168453885730c5418ac3ca81701548592cb2306f927101f2cb4607f629405398a8b153c0b5231605f5095b25d025f0622064a2d3428e854b0141297400405548636150059fc0a2152f29a8597850785d7⟩,
⟨1590,0x1bab05002641100870388184082030,32,0x110639006d509a70df22284382861919644e205548636028226c84510a802d345a28b3f8c5a002052e8a6a152f2cbc16a462c13fb0288283c51d05d7⟩,
⟨5000,0x1ac70cc85c01d40b805802a412208704001c40d6050,5,0xcb2118e2d4864b8c7f⟩,
⟨5762,0x1bd7d916a6c1c00cc04001a00c205a0280124040005,12,0x16ec2bfc538862a0c5605c05790aa42ca05398a8b164b⟩,
⟨5797,0x1bab0cc828013208804381c40c2041,44,0x2d7205c04a20aaa1a645a0830c8a8027102db47610ec42d68566cab6157718b40040a73152f2a7859782d48c5817d4256c9740a0f0c9421141d283ed2c6c58e085c88091888592cb23080c0c6c25f02eb8144⟩,
⟨5807,0x37560a004c822010e0710340184090041,39,0x1878460929f114427e85db0ad715062f4459a16a916702bec5b68b5229a854bca9e165e27f6283c51d064a108a20301d283ed2c6c58e085c88090c6c31104be05d702885a946638a80⟩,
⟨5808,0x6c8b4dda6d12586601b40b00548280132088043812005c02c,9,0xe5f1b5c1de4546164c28c25940b259646⟩,
⟨5810,0x3300f206d03601600a90500264110087,2,0x72f8dae⟩,
⟨5820,0x6eac4ce19807c03c81d40e006d02e81600a9050026c13208804381e40d6041,14,0x8a610eb2cc04170863157c1b44395c72b08dd253e228885c96b2⟩,
⟨5822,0xce8099849619807e82e01600a004e826412208804381e80c205f,9,0xd3f2d442cd06fa85df1d9c15cc82e05ab⟩,
⟨5823,0xce809984961980a003f41d00b00548280132091044021c10007a030817c082038,20,0x2b343bb4ac410641f883b384d90e3f1be418582e0059b0b241624b5f0c082c7028e832510b9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5807,0x1bab05002641100870388184090041,42,0x3158bd12d7e5af0b590a171288334069916b0105432c8b578cc71500510862d14d42a2c59782d490ea18b04fec9740a0f0c9421143e1879a10123110406097c0bae0e941f686362c6c58e00a216a5⟩,
⟨5820,0x6eaf645a9bce803801600a004c824411008704001a00c205a0280124082020,22,0xb5105891aa61684b35016801aa2dd8538862a0c5605c048496821548594000814e62a2c5978b1c164b⟩,
⟨5820,0x1bab050026411008703881a80c2041,30,0xb5c817012882aa869916bc0c32316800814e62a7859782d48c5817d4283c3250845074a0fb4b1b16382c8c203031b097c0bae051054b16af⟩,
⟨5823,0x13386601e40e806d02c01520a004c8238110087,15,0x4d3c9de906903585664acc0da21d16390076f129f0026004085c96b2⟩,
⟨2582,0x6eaf3a026612586601700b00500274132091044021c10006b030817c0a0041,11,0x285830f16be2d3a1468a6a15162cbc28e83250cc7⟩,
⟨1590,0xdd5828013208804381c40c2041,53,0xb3b16682dd856b85a1021a162450b16bf0c5418ac4848aa42ca032b46590d3216a42ab466396bc152c2afcb5796a52c96591885c83a5101820241f688450c6c1928507944218b4004062214a02a2c54bcb2f16362c7016a462c13fb12f82fa82eb8144⟩,
⟨2582,0x6eac3320b005002641100870388184090030,34,0x5798a8c1b362b381d28b3815f610145b687ff1ab82720b2309e819a833146620cd315003168622152f2cbc58d8b1c10ea27f64ba02eb81440c6c55d8ab61577⟩,
⟨576,0x1babce8092c3380a004c82400e20610248100060005,19,0x27a03bf0240014002e062085731aa616ac5fb014c074a3110a4315162cbc58d8b1c0a96⟩,
⟨3062,0x6c8b5361900b802c0140091044021c10007103501a00cc05002700e806002e,14,0x1618c630f4e1fac5790ec21be82cc4685165000c20040b2587f3⟩,
⟨5789,0x3757a6d0cc82c01500a004c822010e08003881a80c2030,49,0x12540f7c1b4438208f102902aa86990bf619301f4c3f68d57260427486c989c8217c5a5867890ea27f6256c974097c188855d0abb155e2ad855dcada157804805604aba86360bae051000816460fec18642d48c5a152c2858a97965e⟩,
⟨3062,0x3757b22d4d86401fc0b0050024411008704001c40d40680330140074030,7,0x2fd83e987ed1aae1fd8a97965e⟩,
⟨5797,0x89043a1c00c806301fe0ea06d03041740b80580280136099048822010e040,4,0x13a44c086c989c8⟩,
⟨5807,0x3757b22d3686641600a004c822010e08003881a80c2030,56,0x198234c063808e20fd6228057901b21d8436204f416a517ec29d053b017015485184b28001318885398a9e10ea27f625f05f512e82ae855d8aaf156c2b3655dcada157804805604aba86360bae051000807f60c3216a462d0a96142c54bcb2f164e2c96591885c969d⟩,
⟨5789,0x1babd3686641600a004c822010e08003881a80c2030,46,0x6ab916c0fa627a03b708a00f541fb843e8c5d1932347467f88f1176c2aa869916af21725a743fb07f30c3233c462d152f2a7859782d4895b25d025f0622159b2aee56d0abc0a9604802858ac095750c6c175c0a20010⟩,
⟨5807,0x6eaf4d824b0c803f81f00ea06082fc1600a0048822010e08003881a80d005a0280124074030,31,0x34c066088e218e03174b270d0028be2bd069f8af51d84228494f8df324a81ea83d387c10eec2cd064c07d30fda1fd83f9952f2a785978b188d57⟩,
⟨5789,0xdd586641600a004c822010e08003881a80c2030,37,0x7041b781d0c65916af13a45904b528d93217c58c44f1169d18b416a487513fb12f82fa897415742aec5578ab6159b2aee56d0abc0a9604802858ac095750c6c175c0a20010⟩,
⟨5820,0x4fc26612583fc1fa0cc,3,0x35189c50d3f⟩,
⟨5789,0x6eac3320b0050026411008703881a80c2030,70,0x5840c700fe429885378b342d784a7c9ab0af203643b087620d8821721c1002b804b14ec33040b80d3015485184b27164b2c821864b23165013d025446ab8d321aa627206210c4018823570b4e8cf118b4004c62214e62a5e59782d490ea18b04fec4be0bea25d055d8ab6159b2bb855dc55f8a9604802858ac095750c6c175c0a20010⟩,
⟨2582,0x3756199058028013208804381c40c2030,18,0x4e40d5c13d01fa8669969d142c55d862d0c442a5e597887513fb25d0175c0a20636⟩,
⟨5789,0x37560b005002641100870388184090030,37,0x129f15ae5a9859a03a516702bec2028b6d0dca1ffc3b18c40150636c0659164613d0230c66a0cc7198a33106698a8018b43110a97965e2c6c58e09fd92e80bae051031b0a16⟩,
⟨5798,0x3645ac713386602f00ff07c03a81b40d906082c0140099044021c10006a03401980b4040,20,0x1d40569064795b0278433044e9106920ce419469812ac1b4423b494f88a22c9c42f85e89461⟩,
⟨5822,0x6c8b58e2660cc03fc1b40d906082dc1600a004c822010e040,10,0x9ec8879278427488349067255824746d110be⟩,
⟨5823,0x369dac8d4de9b83201700a402c01500a0048822010e08003881a00b40580280124074030,18,0x5988df40f9c3b0835f0af20f541fac02b8c7000961fccb27164b14e805c000807f6⟩,
⟨5798,0x6eaf645a6d0c803041600a8050026411008704001c40c2030,39,0x1b44471014819ec3304b5f96be2d4c2fd8622153c27f625f05f50636155229d00b80bd11b60175c50b014429cc00403fb06190fd416a462d0a962d3a54bcb2f165028c23428b259646⟩,
⟨5822,0x33019106d03041740b70580280136099048822010e040,11,0x27488a5906721d6368870190be2af455a4ada156d⟩,
⟨5824,0xda76b1f4dc14805401c40da06803301680b005002480e805c005,6,0x35f07aa00ae31c0025964e⟩,
⟨5825,0x37afb22d63e9b816c0a804001e40e206a0308168092005,4,0xda223880a4153c⟩,
⟨5798,0x3757b22d3683041600a8050026411008704001c40c2030,45,0xd5722d81f4c3f716c018e0330469816c12d7c56d0ab696a628c2311087513fb12f82fa8974063615521fccb27164b2c8c42f853a017017a236c02eb8a160288539800807f60c321fa82d48c5a152c5a74a97965e⟩,
⟨5798,0x1babd3683041600a8050026411008704001c40c2030,42,0xb4c914b1be430202e005420b2441942c48da21c06390068e86d1176c05204788d322d4c2f446d810be19e2004062215162a7858e00a2053018b02a585548a160bae18643f5152f2cbc5a742d48c5a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5782,0xdd5e9b41600a8050026411008704001c40c2030,45,0x1147111643ac3e086bb20b84194123967800ae04846d10e4021761c10abd15a411405904ab4968b13d05a58b530010188852e8a6a10ea27f625f097401440c6c2a585548a160bae18643f5152f2cbc5a742d48c5a⟩,
⟨5798,0x6eaf69dac8d4d892c3200ff06d03041740b805802a4140091044021c10007103401980a0030,23,0x43ac6f9112c2af43b08b3095b015e44c848b612f51d181fac3f70c8f18e043a8b27164b19b61fcca97965e⟩,
⟨2145,0x1bd7d916b1f4dd9a212586601b20c105b026411008003c81c40d006102d0124074005,18,0x2c485a11da810ec5cd016801aa42685bb086114e423885db153c02e02f44a730a96⟩,
⟨3062,0xdd5ed3b645a9b12586401b40c105d02e01600a9050024411008704001c40d40680330140074030,3,0x5a985fb1650⟩,
⟨3062,0x1babd9169b41820b0050026411008704001c40c2030,61,0x11481ea843ac80410022b345604abd09c02ada55acab5156917ec2bc874607eb0fdc323c6380cc11a602184a3096501bc23110b1c10ea27f625f05f512e815525938b25964621723eb431b0abf2d2c316053a017017a236c02eb8a160288539800807f60c321fa82d48c5a152c5a74a97965e⟩,
⟨3062,0xdd5e9b41820b0050026411008704001c40c2030,49,0x153429bc21a40d487d30f9c1ed891987910f5431745390cff10c42ed84788d3217ec29d00b80bd11f5a36c0678801300205398a9e0c5812b64ba04be05d70288311031b0a16157e1fcc3fb06190fd416a462d0a962d3a54bcb2f1696⟩,
⟨5798,0xdd5ed3b591a9bcfe02c0152099048821c10007103401980a0030,20,0x1f18566891f119f1f4040203c88af21d181ea83f587ee191e31c0b27164b19b61fcca97965e⟩,
⟨5798,0xdd5ec8b4da0b0050026411008704001c40c2030,48,0xb12168482e043b173405a006a8da216ec228053908e2176c33d866096a614e805c05520d0a28c2594000814e62a7858e05f50144155228582eb964b2c8c1fd830c87ea0b52316854b169d2a5e5978b4b164113d02fd86220636⟩,
⟨3062,0x6eaf4da0b0050026411008704001c40c2030,31,0x1e443d5087618ba228064c8d1d19fe23c45db0aaa1a645a98b2089e817ec5a583fb07f30c3233c462d0c442a7816a431b0a960fd454bcb2f169d⟩,
⟨2017,0x6f5c49608003881a00b005002480c0052005,14,0xb387e1114409d40a1966800ae048400980610fd454bc0b814e6⟩,
⟨5782,0x6eaf645ac7d36092c1f00ea06082c01520a004c824410e08003c01c40d40680330140074030,24,0x22d856cc6ab959b0fa640203c887761d181ea83f70c8f18e0330469814612c9c42f8b2096310fe61fd8a97965e⟩,
⟨5798,0xdd5e9b04cc24b07f02000f40710340140074030,11,0x1e9c56b877616681f4c3f68d570fe61fd8a97965e⟩,
⟨5825,0x1ac6d3668f83200b0050024411008703881b407402e,6,0x7610af41be61e9c3e08776⟩,
⟨5826,0x6eaf58da6c133092c3200b0050024411008703881bc0da03a,13,0xd5316145af057a0ec21be8355c5998b340fa61f38b609631⟩,
⟨5826,0xdd5eb1b4d826612583801b40d906303041700b0054828012208804382000e20680280100074030,24,0x228643f09eb8b2c0fda4c088b489d21b7a3620ada159a2bd655b4ab595692d8443a8b1887f319c01fd8a97965e⟩,
⟨5782,0x6eac1600a004c822010e08003881a00c2030,43,0x5a5843096c211e4228494f8fad0e081f8453a0a7602e01fd86788c5a00203110a7316380b5231609fd897c17d42afc54b07ea2a5e5978554969d217c5904b188bd11b6027885fb063625d0175c50b0144⟩,
⟨5827,0xdebeb1b4d824b11206603200d106082d81600a9050026412208804381fc0e206f03480f8074030,27,0x11a84a1085d09380bec66f0ed4066234fc75d0eb5206637cc09107b016662cd03e0877616881f4c6518010298e58c494f88a1⟩,
⟨2729,0x37560b0050026411008704001c40c2030,90,0x5630b3f06062d447d0033115fe3e2c8d9878b0f2205a055d079416e8547ca748cc12d82336c6310c6019ec22e43ff96772d8635546ab89b2281e5a944e90d93139058b8ad9956d2abc3638acd159b2b385664acc08a118de36f07d68cc20e0834d03a18aae156e2ac0b588cb22d2c2f44b208db0217c58c44f10bf615521fa86788c5a002053cca8b152f2aa059782d490ea18b04fec4be0bea25d0175c0a20636142c2afc54b169d⟩,
⟨3062,0x1bd7da76c8b58fa6e11483fc1d00a804382040e206f02d012408e03a01800a004800c,24,0x8c01f2c354849614e41af85bb02fb0da22e6042f894b13203a840bc0c8f18e029d066b0ce00020531cb270a76⟩,
⟨5782,0x2210cf06683300ff07903681b20c105d02dc14009b04c8244110087,8,0x1f8637c883490eb255836887018e40⟩,
⟨5827,0xe083f41b40cd05d02c014009b04c8244110087,10,0x8758df220043b08abd15b02b0256c4ab695b4⟩,
⟨3062,0x37afb4ed916a6f4dd9d012586601fe0fd07c03a81600a8050026412208804382040e2068028012408e04001800a004800c,38,0x5310c7016682c20b5e0af22d864a7cb4b07f217ec55e8ac311da2b6656c4ad815f822d827206d810be13d059043820cf12a5e43a89fd897c17d44ba055f8d5c2ca05938a30964b⟩,
⟨5828,0xd7a6b2353624b0a604001fe0fd07c03c01b40d906403041740b00548280132091044021c0c2050023811008000c,24,0x6082bfc5350b8b273c2cd08f916bc15e457f4b6195b125184a7c4e6116c1f5a4bd44e40c5a21d43160b2590b9⟩,
⟨5829,0x19807f83e01e40ea07003681900ba05b82c01520a004d8264110087,9,0x10eb22984170abe16601b44395885c96b2⟩,
⟨5830,0xdebed3b645ac7d1f02040e206f02d012408e0370180090018005,18,0x23007cb0d521258539077e16ec0bec5cc085f129626400bc0c7014e83358a63964e⟩,
⟨5831,0x1b4ed646a6f3f80fd05802a413209104381c40da066,16,0x1f1856687d01008247c467c57907911d182c203d50c8f18e05938b258cdb⟩,
⟨3062,0x6eaf5360b0050026411008703881a00c2030,82,0x7a8039f1dd255a48338ec220663b386fa16bc213446845988b34174831d85310a6618f25b1c66d87f22d8c228094f96c52c8227a0b6216b221722fd802b8059024a012c1d28cc12d7405c0b4f08c319e231686f0801018885218a7314f32a5e5978b1b163821d431609740636142c2afc54b0d5c1aa631046ab8c422ca02f689fd964e15482fa82eb81442d3a34c0a308d322c9616a46200aa9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3062,0x3757a6d058028013208804381c40c2030,29,0xece20c839107428ef42b34272085c89e80dca334c3a1861919642fd8b230c5a188816a487513fb25d0175c0a20636142c5a746ae0aa9⟩,
⟨5830,0x6f5f6a1a6c110867833419807f83681b20c105d0280136099048822010e0680280124060029,14,0xb4b0c6f11421ad00a196682cf0048403094ba02e053980080bd1⟩,
⟨5832,0xd36092c44a19808003fc1fa0f807803681b20ba05802a4140099048822010e040,34,0x875914f1da84bf884d13d927784eec9d9903223e45af06f5928c253e36206de09bd2c624bd4acd157a2c4c56c0afe96212b6255b4ada16c322d842f84f110ea⟩,
⟨2582,0x1bab058028013208804381c40c2030,40,0x2d8c1d0c38296c804805604abd15862b6256c08b609c81b6042f866109e219a82fd86ab8d341aa631086200c411ab82aa454b169d142c33c462d00102cbc16a487513fb25d0175c0a20636⟩,
⟨2729,0x6641d40da06803041780b805b82c014009b048822010e040,11,0x3d584e90d8d2b6855b0abd15762af055dcaba0de1⟩,
⟨2766,0x6eac1600a004c822010e08003881a00c2048,35,0x2bcc5460d9b159c5af8554929f15ae2cd01d28b3815f610145b68b52187c3168a97965e2c6c58e087513fb25d0175c0a20cc72c8c335085f09e819a62a006220636⟩,
⟨3062,0x34db9d012583041600a004c822010e0810388184090040,10,0x6d81576150627206200d5c18b443a89fd92e8⟩,
⟨5789,0xd2065d833217007503a01700b0054822010e08003881ac0a0031,12,0x7e43a288cf8ef41dda0e94acd93882aee592cb230cd4⟩,
⟨5830,0x24b07c03c81d40e807003681b20c105b82c01520a004c822010e040,3,0x43187d68e5d⟩,
⟨5833,0xce8099849607f03d01840be05d,6,0x56b859f166815cc59f85e5⟩,
⟨5834,0x11203fc1d40da06082f01740b0050026c132040,5,0x130213a42720ad910be⟩,
⟨5835,0x35019807402e01600a90500264110087,5,0xece1c88419077a0eed⟩,
⟨2766,0x1bab058028013208804381c40c2048,64,0x2f82b4c5cd09a316ee26744d9164c175a355c4e90a8c2d9456cc862959a2b365664b65929f2d8c33405418bd12d6036c0b4e86e510541c9c6590ace187c2fd885f09e819a8331c66287d20f5a334c540144218b40040a9795502cbc58d8b1c05a921d431609fd8bea12b64ba04be05d70288311031b0a16⟩,
⟨2729,0x3320fd07803a81c00da06403041740b70580280136099048822010e040,24,0x1be83ad49ab0f9d200443ac7ab114b15523784abb157a2b0257704e90d932ae85578aba956c2aee42f8ada1578⟩,
⟨328,0x6f5f58e0f803881a80d006102d0124052005,12,0x1982012c67b0d0a15485184699014800ae3168a730a96⟩,
⟨3062,0x6f5f69db22d63892c16c08003881bc0c2058024811c0800370188060020005,7,0x59c40bc0c7014e820d054b164e⟩,
⟨5745,0xdebeb1f4dd9a212586641fc0f806082f01740b605802a013208003f81c40d006102d016009204001f00e8062005,46,0x63808461730217c4a5843b0b42162485507d40d7c2dd83cd88b916a62fd802c80530096330467b0d0a28c223bc47901700a3433c462d14c729cc54f0aa8164e2b5455d0ada157807d059084ad86d102902d4854b152f⟩,
⟨5836,0x358e0f803081680b2049,3,0x34c85520aaa⟩,
⟨5745,0x3757ac70cc83041600a8050026411008704001c40d0061,44,0x2ce22aa44d9140f1aae2748b528d93074a0fa067880102cbc58d8b1c0c582c84256c4be0c44142c2afc85f16cc159c2fa82d495742abc55d4ab615772b6855e0b1689c82aec43a8974063618b44fec2eb8144⟩,
⟨5837,0x67404961600a4044010007103501a00c205802480c4022005,17,0x19528f60da01ae062b057e01f81e603e007c6004c030853018b025f00b80a96⟩,
⟨5838,0x6a02000e806202e01600a002000a,3,0x52f015f8389⟩,
⟨5839,0x668849621d0e807003501900b003f81e00da06403181820bf05e02e816c0b005702a4140099048822010e08003f81840b0050,26,0x594135626fa2cfc9280ec20a843a307ee90fc0b123634804113a21543d4062d0de10a6043a862c157a2b545720aea1602⟩,
⟨5745,0x1babd6386641820b0050026411008704001c40d0061,71,0x2d10594114316a639049ab137d0f3606bc6f58ec22d9c452092e0df3239a1f50b678d5713a45a946c996ac2ce256d0aee159b2ad85578af595d42b9055d8abc15772aea55d06788c5a002601848750c5827f625f09740636157e42f80a40a7602e00e94b668b52152c54bcb660bea0b522b3850b05d72a2c5398a43165e002058d8b1c0144⟩,
⟨5840,0x19d012586602c00c105b82c0140099048822010e08003081600a0040,19,0x5618ad80fc413a437c88a58c080b8015082c910670b1236887018e402c7014c062c10be⟩,
⟨5841,0x1bd7da76c8b5e9ac7cd106601b20c105b026411006102d01600ac04702200f806e014,14,0x63808461730217c4a5843b0b42162476a109a17482dd8a63964e⟩,
⟨1123,0x4d816c07601f00dc04c016,3,0x21642328463⟩,
⟨5842,0x1bd7d63e9bb34424b0cc03e01b40d906082d815009904402000e2068030816809204001d00c4020005,33,0x463092c29c8b6886a60f841af83cd8b5300b2014c5fb004b198233d8685146117b4238847906d10a3433c462d14c72a7805205a9152f02e05b30a730a96⟩,
⟨5843,0x10e83f81dc0e006d035819e0ca063027811c04e,4,0x22862ca0af595d4⟩,
⟨5844,0x11203f81dc0e006d035819e0ca063027811c04e,4,0x22862ca0af695d6⟩,
⟨1949,0xdd708083f41f60c105f82bc0fe07b03881bc06202d,3,0x49686a2079d⟩,
⟨1948,0x8083f41f60c105f82bc0fe07b03881bc06202d,4,0x24b6350c3ce079d⟩,
⟨1948,0x12587001fa0fb06082e01600af05001fc0f6071037810006202d,4,0xf3827488b492f5⟩,
⟨1396,0x6eaf645a9b07f03041600a004c822010e08003881bc0d0061,90,0xad8079c2da62b34182938a15e42684b510e3f0ae81624767062b0a8441a45388a7217662e2c5bb0b981aa605e00bc8df40f6c31c05988b342d9c2fd853a0b4410681f14670051a00c253ccaa8053018b0256c97410be2c9c0520b5d0a7602e04a7c6ab965017b44fec02c804b198233d843096d0074a5b3450b14862c6c18d8a8b0db02ce225f0b1c0c4428c234285a9152f18b45b305f505d7028816a454b164b159c5398b2f0010⟩,
⟨681,0x1ab40e907282a414e087033812408e009,6,0x90b02a91d1c01687568010⟩,
⟨680,0x35019807282e01600a90500264110087033812408e009,10,0x90a82a81d1a016c75702a91dd65b2c00811a1⟩,
⟨681,0x6f5f69db22d4d86601fc0f807003301700b005702a4140099047022010e08003f81c40dc068030816809203e,39,0x494059416022ba856601540acd0606196c604017f133e29885330a75193c31d86380b0815e45a0867894f32aa05938b5d0a7602e05940685005900965b30b2594e600202d4c54b152f⟩,
⟨681,0xdebed3b645a9b0cc03f81f00e006082e81600ae0548280132091047022010e08003f81c40dc068030816809203e,16,0x1f163e808cf8f581ea055a8ab48ec2055231686f090be19b62d4c54b152f⟩,
⟨1949,0x19d01258660182099048823c110087,7,0x16482c485c01da837c86fa9638⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1396,0x3757a9b07f03041600a004c822010e08003881bc0d0061,26,0x62e8cff02f02ed86448d320ae829d041a0c5a2a7828585a9152f02e05b30b258bea0bae05102d494e62cbc004054b0ace⟩,
⟨681,0x3757b22d4d83f81820b0050026411008704001c40d0061,48,0x198233d8154886128c2316862c12e82da45b406d813fb18881e74b3883a52c6c58e03ea16770f845b383cd8b532d9a5b30a8b14e6290c0520b258bea0b522d4854b0ace2a5e18d84be05d7028801840080a160ae8355caa8165e⟩,
⟨681,0x1babd4d83f81820b0050026411008704001c40d0061,60,0x174a39045790ed42d4416242a10ad31aa605f80bc8c5d14ea29c85db0d32055259dc3e116ce0f362d4c2ba0d5718b40184a9e15500a6031604be0bdb27f605200b8129f2da018d83ce9671074a5b345a90a962a5e5b30b258bea0b522b3850b151629cc5218b2f00102c6c58e02eb8144⟩,
⟨1396,0x3757b22d4d83041600a004c822010e08003881a00cc061,51,0x5b109908d5302f20164638004b198233d84308d0a28c22f68b280cf118b453cc9740abf2c9c05c0b5d16d22da00e94b1b0db02ce25b345a90a962a5e5b30a8b14e6290c592c5670a160c6c2fa84be13fb0bae16a4b1c01441888597800802a9⟩,
⟨4629,0x1babd4d83041600a004c822010e08003881bc0d0061,26,0x62e8cff02f02ed86448d320ae829d041a0c5a2a7828585a9152f02e05b30b258bea0bae05102d494e62cbc004054b0ace⟩,
⟨4630,0x1a907f83a81b40c105d02c015c0a004d8264114040,4,0x2d943d60acd1598⟩,
⟨1396,0x1babd916a6c1820b0050026411008704001c40d0061,54,0x154004b18ec330463c8cf60ae821846851461217c59380b816d22da00e94b1b0db02ce258e062212160fa85b383cd8b53242a5b34b66151629cc52180a4164b17d416a45a90a96159c54bcb2f0a1612f8018400802a90c6c4ba09fd814421d4175c6f08c5a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfa01f003d807a00f201e0b5d007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c01140220043008401040200c3f) else (if page<3 then 0x1725a7805c00b7016c02d405a00b3016402c405800af015c02b4b4080ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e0218042808401065b485fb00820102020003f807e else (if page<4 then 0x1ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0017e02f8b4000bd017802ecb6680ba else 0x26804cc09901312cd204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a0470b3c16820236046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e0418082810402060408080810001fe03f807e80fc01f603e807c80f8))) else (if page<8 then (if page<6 then 0x2d605a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b659f00ad015902b019b80ab815602aa05500a9815202a25a600a8014f029c05340a616722cfa052cb42014a04805a2cb6001490290051c0a30145028605080a08140027e04f809e813c027604e809c81380fc204dc09b0135 else (if page<7 then 0x35406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc01972cec06580ca8194032606480c88190031e06380c6818c031606280c48188030e06180c28184030606080c0818002fe05f80be817c02f605e80bc817802ee05d80ba817402e605c80b8817002de05b80b6816c else 0x3d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab)) else (if page<9 then 0x45408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb else (if page<10 then 0x4d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c049609281248248048e0918122824404860908120823f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b else 0x5580aac15502a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a827404e609c8138827004de09b8136826c)))) else (if page<17 then (if page<14 then (if page<12 then 0x5d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb057459a015c82b8056e0ad815a82b405660ac815882b02d9c0abc15702ad else (if page<13 then 0x64c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c04b62030005fe0bf817e967905f80bec17d02f905f00bdc17b02f52d7a0bd017982f205e20bc017782ee05da0bb017596aa else 0x6cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327)) else (if page<15 then 0x7460e881d083a0073e0e781ce967407380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c503892d5c0e201c383862ce60e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b40367 else (if page<16 then 0x7c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a4 else 0x84610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e4))) else (if page<20 then (if page<18 then 0x8c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087859a821d843a087210e021b8436086a10d021996d1086410c4218042f2cc410b8216842c085610a82148428084e10982128424 else (if page<19 then 0x940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0118c233846608ca11902310461 else 0x9be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a8254969c0950129c25304a50948128c25104a1)) else (if page<21 then 0xa3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e0 else (if page<22 then 0xabe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a4614882908520 else 0xb40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b08560))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xbba17702ed85da0bb217602eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90f2a17202e385c60b8a17102e185c22d2017042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d616ab2d1a16ac2d505a80b4e16982d285a40b4616882d09685 else 0xc34186030b86160c2a185030996b70c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f72cce17d82fa85f40be617c82f885f00bde17b82f685ec2d245aec2f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de) else (if page<26 then 0xcb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d431a06330c6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206220c42188030f861e0c3a5ae030e061b else (if page<27 then 0xd381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc336866c0cd619a833486680cce199833286640cc61988330966f0cc0197c32f065d else 0xdb61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b28b3d86c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d))) else (if page<31 then (if page<29 then 0xe361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc else (if page<30 then 0xeb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca43940c430e4e1c9839287240e461c8839087200e3e1c7838e871c else 0xf321e603cb87960f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1cb3d07860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de0b5807770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b)) else (if page<32 then 0xfae5a443eb168a0faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db96c10f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e6c3cd079c else (if page<33 then 0x101220204038806100a2010b5408032cc62858461880110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f5166d1b5a5a9cb5007e90fd01f9c3f316832cfe1f943f207e30fc419143f007df2d345a98b5796bf2d841f783ee87dc0fb61f683ec87d8 else 0x1088210c4210841108020fcb5b083e107a20f041d883a107220e041b8836106a20d04198832106259d4418082f105c20b4416082b105420a4b4e8828104e209841288241046208841088202d68207c40f081d1038206c40d08191808206040b8816102a2050409881210222040407880e101a2030405880a)))) else (if page<40 then (if page<37 then (if page<35 then 0x11062208440888010fe21f843e887c10f621e843c887810ee599043b087510e821cc439169910e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c4230845 else (if page<36 then 0x1188230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e22184428884 else 0x1208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237cb2f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046308c5)) else (if page<38 then 0x1288250c4a10941128024fc49f093d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109212d72248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a1210241c4830905 else (if page<39 then 0x1308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a30945 else 0x137826ecb630fad13745b20b5296be155226e44dc09b7136c26d44da09b32da059b84d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268cb3b89a2134226804cf899e133a26704cd899a133226604cb89961328264c4c909911320263c4c7098d1318262c4c509891310261c4c30985))) else (if page<43 then (if page<41 then 0x13e827cc4f9168c13e227c04f789ee121227b44f6167013d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d82cd6275c4eb09d513a8274c4e909d113a0273c4e7166c139a2730b5209cb139427244e416ca138e27184e289c4138648584e109c1138026fc4df09bd else (if page<42 then 0x146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a181004285c50a8a14142628485088a100c6c283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f5 else 0x14e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34)) else (if page<44 then 0x155c5a54b518aad0c462ab05558aaa15502a9c5530aa515482a8cb660aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a50b4f8a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045670a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a74 else (if page<45 then 0x15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415665ac430c96a115642ac45580aaf else 0x16542ca45940b27164c2c94b6a16d316482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x16d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a84e205a98b522d9e2d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b else 0x17502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b69) else (if page<49 then 0x17ce2f985f28be417c62f88b568be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba9 else (if page<50 then 0x1850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c05180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd45fa0bf317e42fc45f816c917de2fb85f68bec17d62fa85f48be8 else 0x18c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c62516b32d1e31246240c47188c311462201440bae16a462116971882310061f0c3d187815d0b3882a9242a30ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c29))) else (if page<54 then (if page<52 then 0x193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a3230b638c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b118e31a86348c6818ce3198632966618c8318c6310c61 else (if page<53 then 0x19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832acb3f0caa195232a06538ca6194a32906518ca21942328064f8c9e else 0x1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd)) else (if page<55 then 0x1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d else (if page<56 then 0x1b2e36586ca8d941b2636486c88d901b1e36386c68d8c2d52362cb4b16c31b1436246c4079d1b0e36186c28d841b0636084ca8d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d else 0x1ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df16941b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b625a246d80daf1b5c5a1cb5916cb1b585ab06d58daa1b5236a0b300da71b4c36946d216c51b4636886d08da01b3e36786ce8d9c1b3636686cc8d98)))) else (if page<63 then (if page<60 then (if page<58 then 0x1c20383c7070e0d1c18382c7050e091c10381c7030e051c0638087008e002d2637fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd1 else (if page<59 then 0x1ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e11 else 0x1d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741c0839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e51)) else (if page<61 then 0x1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb2d443ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e90 else (if page<62 then 0x1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbcb308eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda2cca3b6476c0ed71dac3b5476a0ed31da43b447680ecf else 0x1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd8b5a8f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d))) else (if page<66 then (if page<64 then 0x1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c else (if page<65 then 0x1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c else 0x2018402c80510092010401c80310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd)) else (if page<67 then 0x2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d else (if page<68 then 0x2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d else 0x2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a8b4d90a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then 0x221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc else 0x229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c) else (if page<72 then 0x231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c else (if page<73 then 0x239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c else 0x241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d72d0c47588ea91d423a647488e891d0239e47388e691cc))) else (if page<77 then (if page<75 then 0x2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90a121324244844908120f241c4834906120b else (if page<76 then 0x251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125924b0495c92b125524a8494c929125124a0493c927124d else 0x259a4b3096592ca25924b209639688258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f)) else (if page<78 then 0x26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd2d1c4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce else (if page<79 then 0x26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d else 0x27184e2cb5e138a27124e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d)))) else (if page<86 then (if page<83 then (if page<81 then 0x27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d else (if page<82 then 0x2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd else 0x2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d)) else (if page<84 then 0x2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d else (if page<85 then 0x2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d else 0x2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd))) else (if page<89 then (if page<87 then 0x2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d else (if page<88 then 0x2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d else 0x2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d)) else (if page<90 then 0x2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd else (if page<91 then 0x2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d else 0xb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 18, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5842) : wantedMask i=outRhs i := by
  by_cases hh46 : i<2944
  · by_cases hh23 : i<1472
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
      · by_cases hh17 : i<1088
        · by_cases hh14 : i<896
          · by_cases hh12 : i<768
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · by_cases hh13 : i<832
              · have h := outPg768 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := outPg832 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
          · by_cases hh15 : i<960
            · have h := outPg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · by_cases hh16 : i<1024
              · have h := outPg960 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := outPg1024 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
        · by_cases hh20 : i<1280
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
          · by_cases hh21 : i<1344
            · have h := outPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · by_cases hh22 : i<1408
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
    · by_cases hh34 : i<2176
      · by_cases hh28 : i<1792
        · by_cases hh25 : i<1600
          · by_cases hh24 : i<1536
            · have h := outPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := outPg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases hh26 : i<1664
            · have h := outPg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · by_cases hh27 : i<1728
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := outPg1728 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
        · by_cases hh31 : i<1984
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
          · by_cases hh32 : i<2048
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · by_cases hh33 : i<2112
              · have h := outPg2048 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := outPg2112 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
      · by_cases hh40 : i<2560
        · by_cases hh37 : i<2368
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
        · by_cases hh43 : i<2752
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
  · by_cases hh69 : i<4416
    · by_cases hh57 : i<3648
      · by_cases hh51 : i<3264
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
        · by_cases hh54 : i<3456
          · by_cases hh52 : i<3328
            · have h := outPg3264 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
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
      · by_cases hh63 : i<4032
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
        · by_cases hh66 : i<4224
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
    · by_cases hh80 : i<5120
      · by_cases hh74 : i<4736
        · by_cases hh71 : i<4544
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
        · by_cases hh77 : i<4928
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
      · by_cases hh86 : i<5504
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
        · by_cases hh89 : i<5696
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
          · by_cases hh90 : i<5760
            · have h := outPg5696 ⟨i-5696,by omega⟩
              rw [show 5696+(i-5696)=i by omega] at h
              exact h
            · by_cases hh91 : i<5824
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := outPg5824 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5727, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank25565) j)) : ∀ i<5842, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
