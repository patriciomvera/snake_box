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
    let pair : Nat × Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x3383224f1329100421080201af143c031e0502318a018040200404318a0180411f1805032eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,543) else (0x349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a701de0207070a060401872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719072103050d00,498)) else (if page<3 then (0x3192743b1804042f85028338019f0907090f191f0a0236da0c44030336da0c35030436e605300f1c050232c542021c570729070401c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060231fe30306837090718080a0708170d0201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c30419100403600197080c04320f070333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c060102905901cc2ed701b301a01e01180b0e0f11080f0907071109060921170201892c5b30fc0395360f020e090f0207090619080b1201071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef01083801a8100807290f0309050a00,612) else (if page<4 then (0x1f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f0712040536e60907090f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607022f8501eb183801900f070207090f18200d0232983706022050491f0c050a00,622) else (0x1c01f081104030187029032d57a3a050401872f34bb02640708241607070b0231a93001873a070106240801019d2f8601db1020305f310f0907090f021f23100130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d080705080201c01f190703021f070101b5018733bb144c1807070a07290b02319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f090602328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040332a55940241b09180318090101fe0109050310040d0c2501160c01039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08061014050800,624)))) else (if page<8 then (if page<6 then (0x8040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f0503019d2f8601eb20301720280810280b0203180f032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c0101cb2f8501af1e1e18018c1c0304081101020c0d03090f0b3915012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a32070132c6680a0e372813310801038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f040402e9019e2f8503a318100f1018090304892ed802ea40070306081710090f0c03030c09031505042f8501eb500180101f090807190a0232c62f08060201a00811080203db2f8501af01fc07091f101809100b02019e2f85028b186818280f101812072b0d0101875932a601a0370405020c0208070f0c290f0132f003e70718180503029033cf0187070207071108032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca074907035b30fc02cd027c071f020f090430a403e10207070a0605338c03cb0f091008071908035623018703045b34b8020634a83d01a208110724050800,668) else (if page<7 then (0xa160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e0180601110501018037190c0616010609090402d75028060105040612100a0132ad330395360f0406060702020109080604030b060e040e16011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e01070204142007051c0b023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f06111108182201820901018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a18040849090136de080c030336da150318040236e31309030805020180610f0c034806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c0906032d32bb14020268144c0102150707020f0f0201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e13384404321050210100202180840050400,619) else (0x60240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030806010181060c00,372))) else (if page<9 then (0x2f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c0a0201f730e7754b20030d050a090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0240070400,582) else (if page<10 then (0x1892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330a402a301be0230050402a301c0012f0807060232ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d080700,554) else (0x18010308084003012001031001b32d080709071101201e023e0d0120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020201c02718180701090700019e162ef002a36818180a15690a0161480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e090132d20180610f080c06021b02834e019207090f070333fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f7828080600,389))))) else (if page<17 then (if page<14 then (if page<12 then (0x1c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136de1110080719060336ef1008071108060336ef1008071207071f0801594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702058f31bd3b12030b110704379903041701020c070236fb1b0a170304080708012a060903020418060a09000180010132a91d420302101040090400,469) else (if page<13 then (0x1001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c0303063807012c2d30d001ff4c0102050816011107070a0709070809012611090304341b0134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a0702038c0c41030436da113c030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c03091806012f8601ac01823e3e04030b074c1b0b0233af02a0071504403b0908030904140d01348401bb0b152405027c3b18111807083010151c03110d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401895b31cb01fc140b25015a20210309080c0f00,483) else (0x4043803012fda1b01db01856b0f091820210a014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b0240200d0300,423))) else (if page<15 then (0x2f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418090201f62fda02019d230a030c0203020a1005020b067812012eea1b01bb019619312801770901019d2eeb1b038a090802020c18013b0c022eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f030204380601500a26262a050104872f8603a9096127060103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130b86218462002160711014903030109060810120130a20390030710041559060a0e0b0131e1010431c320200185040231b81f1104080304031e6c0a020c0a6a030231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208380f0400,535) else (if page<16 then (0x40010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a0806090f09010180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b90180100400,458) else (0x70801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f110900,509)))) else (if page<20 then (if page<18 then (0x1c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070101892c2e2d02a5308a01bf180b1d11270702020f03060723140136e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090234b10e7304030425090b090a0236960a3e050c270a0e0510140b00,458) else (if page<19 then (0x28f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e03050180780601050c10160800,424) else (0x5001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a012f8501b3385058181009071f110719180e0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d2003180600,538))) else (if page<21 then (0x2f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b05205717190800,458) else (if page<22 then (0x20010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c020109181a0700,386) else (0x20010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e0103020201801b0400,452)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x80830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d0201091308012f8501eb200180401f09080f110a0232ee10317f050c060235af019b200a0711060140010302100202080810030120200203010180601f0909062907022eea1c2d01810c482c4202190f10070809011f0711070e1b1602019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f0401019e30b701ab2d03040a0802090c09015f0e02019e2f862d018d01af071b050a08080a05090126390a1e1300018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030130fd727868081007050c48160911331d0f00,575) else (0x32ac01c708300302021a0801713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b01702f8601b17d3e122c04030b010616360e0335f7630c10061d02010a110a0132e102c908018841050231bc3702b7030732c4690282030e2a5030080330e701a52024291320401f09080f110d020180403f030401c7041c18030e060232c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022f85028b01c0030532ac0107019d31910180403f05043191552b400f30060435aa202060200a060335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e090701019e2eea1c2d01810c482c4202190f0808070809011f0711070e1318027030b862184620080709070809014903030a0608130132ac0180403f09080907200900018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c301f0400,590)) else (if page<26 then (0x2f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040001f831c010010608061103030b01a90c0102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f0a0401f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e0729080132e90180630c10090809270901019e2f85028b5543283f070230a3028b5553180f30070231d702da063a191828172109010180400b34031e060135ec10102638051c070130b808743b110f1107090708090126260f0235f760031c060b12070401b55b33e7600324100b02011b200c00,495) else (if page<27 then (0x19d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c09012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a010503180501040b04080304080a630e0136de0d07030403941503180425060135ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f862d02ec18080a264008010180010320023e03010180010320043c210400,419) else (0x1f0080721040201f00f020501f807020506080103021c2007013291186818040132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c030232a93d3112040133b8010432d7350e72040231b801f80303100210600e090132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605016f31e938070904030809015a050c014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e020238080202380103080602270400,390)))) else (if page<31 then (if page<29 then (0x2fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b024001031002060301400103100404290400018731fa100302019d329007090189050133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0133c6225e030132ff1046030233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029280800,475) else (if page<30 then (0x8023e030131d901870803030233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a030333ae4f0203019d2f8603bb1f4005020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb0104019d32e0020432ca370908290500,453) else (0x2c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc03091820050130a303ad0261040232fc02060a0810070a07100708090147050f1101019d329004018304025a702d2eeb1b02d1120a14120807180a160235110232857502050e050134ab0104019d3390020432fa02080b04016f31db460709071251080232857c040a04013592051a400402329118373709050601349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad70040201b430a302f210306b0602338f081863040201b40130a201b301be2a07090711013f1a0d02318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b377030334e57202032f34bd026b10050231d90187020334dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe010433df79020434b9010634a90e7801070140070110023e290400,492))) else (if page<32 then (0x4330b701a2021c050430b858682018071101073f0a03018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f03015a2e31ae01e0100f09011604330c0c01338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c010230100202018b01c3023a0908010f21040a022f0f042d1000,390) else (if page<33 then (0x33c637300709050101800103400808030134a217092048380a063109002d2e31d902d10e340e285109012f861901f16040070e0b08022f8601941e58582d04070709070809010750100101f00f0302043806012f8601b25848181818070907080901071f0f0235fb100711011610070201ff0603073105015b33b301866a0708060433b301866a0906031e070201f00f03021c0502018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b03060531d001856b01020c06040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff030204040302bc32ee0838410f060532f37c010e070218070201f00f050517050235af7c0f09031520070135ad7e0f0918011f07017131e66b0f0918060301f00f090315031d070101f00f0622040232e001b3019f59040832e102ef03201807090916100a03029030d102c920135d090718090233b301866a0e01051c071909011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e210303019c30b858682018071101073f0b022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180503018701cb2f8501ad3e2001a007080a071f11070811100132f10e061c4e220e12080233856a010e130e011108022f85028b0180401f20030e080102bf30861b02cd7e06090918160a0202bf30a101bb0192060e29020f100f0901070f07020e0a130401862d2d31de2028019808080f0901070f090e0208070f140201e55a30861b02eb06011305090807090f0901070f091810060a17012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a07300a00,702) else (0x33be02047704012fa002ba3505050e096f08012fa0018801a70838050731da01082fa002ba350a0e05052ee902e73f110709071208022f8601b201a00e0a18180709071101560d012fa00188020e01c0171809071102550c01019c32904f030230a103a3020333ae18370302019d309101ff0603182f070231de01f00708061a060231fa171010180502019d2f8602d20708121707110907110116400f0110023e03011004020202023c03011008020202060202040438030102bd2f30ff0288040633eb01ff09181f101007021b01cf01fc01020309020e300a0102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ca2fdd290186023008072101070f061b0e0201ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d28060302e05b1f0303319801ff1008020816070332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007015b5b702c31f601180a0e090712470d0201cc2ed702cb070f10120e0a080807110116310f11010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b0701012e2d2d34a02020501917060a0c0133c43737030235b208061032301e20080201f831ce184f040333fb0104019d32e0020432ca300709310500,559))))) else (if page<40 then (if page<37 then (if page<35 then (0x101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060231d702e00310080720070401a33f070710050331b60108019d309b01f80303120d070302b803152a040501cb3807170404019d31f91a0c0905051e210207092e05070705053f070304090712070201b7182906012106037a01c0043b0a080f0f0802019b1c190703170502080a0a0201c0380728080502182006010512010908070a0201c038072e02050231a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101c00f080a1701060e05500a0101b52d31a402a4400a070721010e02410d0171329b4b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a3503020505121908030a350307170b0e070332ee08080511191107090f0a470a0d01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a06050101804f20090601053208000180310200,509) else (if page<36 then (0x1ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e050534b96b020b013506032e35ab027c07050536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c040302e8338f7602070202030208070d01030137100004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100e52360900,513) else (0x1b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f08012d2f33cf081a025416092a0a0135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334ab08066a16050334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f120601070811180a0707090712460b022e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070201872d35a4060810061a08022d33a901ff03052f33ab018d720819060334a20f31480f050401990707010712060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070234b96a070f120f080a370900,549))) else (if page<38 then (0x380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d070134c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705035b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060234860188056b07051c070301f807140d0f11060133ab01800e6a0f070210110f0a0134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06380a0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b40370700,514) else (if page<39 then (0x1fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e200301404008390400,476) else (0x2e608080511190a0707090f0b0330a202d308030619030b0a090202d306080208060118080902d30e0a0711070a070709070b04019d31d80708100217070a07090502110e0330a126018d01980102050816011f0a0709070f05075d3004018d1510190702080b080701b719030b019c0d060a06120707030710050208090147110101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff050408102006010565021404012f8501b338019f0a071007080901071f09081010012e32982801021329070207110f0a1628094011000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d203c0700,545)))) else (if page<43 then (if page<41 then (0x3880c11030d13060135af018912140c050134a2110f20411f060333ab01800187020e050333d85101930418050233846e041f1105022f8502b301800e3205035c2d32cf0192026407111009032d01cb30f001804f0208071f090f0b0201f708061b0708060133ef070f0210050332cf018e6a07080702020c021106410d00048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f020501050c101d030e070302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a261907020107100902019d309101c03f05040c0c080202ce040f0f1a1806030301050a0e1b07070401fd16290502110907020709061004020c070702080808600e0134a2070e221917060233cb080202030306082b031e07080202a4161019070a15070302a515101905020a100502590b0130f301f9261907050501991629050202180f080232ee152a18100851070132ec30140c0718034e08015d01c0112e09081016080201aa151019070a020e05020f4a0c012d01b3019d31d137080502020b04090c0331ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e101148400700,581) else (if page<42 then (0x40100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135b2047515040235af7c070e04022ff602cf7c0c092a0601463e7b122a0901060b10160711270e0101ff03050c240501021e0202041c020208180202368b071101160503101020030101fc03030618050235af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16410700,486) else (0x2200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678410400,325))) else (if page<44 then (0x8041c030132e001b201e8080907121608032d01cb2f8501b10a44018b1110040b09010a0c10100201f708060a040232e103aa0709091609071809011010020231d101fb0735095706031808020233d4130186030334d001045b34ce1f030334e801045b34e60204348e010433cf0197070110050102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081802021b02d10199030310100202100103080808030101cb2f8601b139182c240810260307100a05090107160207090807180120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f05013395010432f41f0140040201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c070135fb1007110116100702368b07280709190601124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020820470300,471) else (if page<45 then (0x1e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f060130e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040101f00c03091805012ff133039220190708101509011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b97801070120060133c8160a08711f060110010308021e030110041c490400,450) else (0x1e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202a6010b029f100e06040705042810400b0101cf0e10110144060202bf080601073d3d070101f00e0105410206020f050119040633bc061103080e01050416100f0901390a0130b71b018301e0100f41010d2c0a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c030306784c0800,405))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x2021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d1018903035b31dd01e0100f0a060431d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040032ae290186320807180a070f061b0c0101f00f030204050201f00f06031805012ed72e4d10181830620e1612020502030204060205090708090107011e091d020180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a38404e0800,378) else (0x180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e030110041c510400,372)) else (if page<49 then (0x2eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801012f862d028162031b0b0a26060a011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c0601349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e02570300,381) else (if page<50 then (0x705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c031408032d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f0030101805b0200,502) else (0x39b0104039701040393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c0202083802021030400301308a0801af20110709030409052d01810c01af0919050a10020103010809012611012d018834a5047720060102021c030135ab027b08040202060202040418030102bc33cf0728040203da32b10712040332e103aa020635b2590711011606020201032d30eb0c074d340c1201800c1206021007020305071003020208090107010e1d02040c02020808100301048931e1043d0403028e33ac04402d150a070108650a170905010189018733da030a01e432ae01d8030a0290339d3d1110071101070f090b02029033da1110071101070f020707610d001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083040600800,443)))) else (if page<54 then (if page<52 then (0x6021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff10111750070301862d019f31ff4d0710080a1604070c0103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b0084043050232ae01af02300807180a210902318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f080402640500,399) else (if page<53 then (0x20e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d101f80e081002200f310e0a0134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c020437090201e533930221070709071101160b022d35aa02032d35a8020334e57202032f34bd026b040308080803011002060301100402020202040301038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180670200,397) else (0x32c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020035e1010101e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d4024016026f0700,416))) else (if page<55 then (0x18001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090131cf1001f5031810101030090134a301021211051e1b01230a0131993401fc0102241d2102210a0134a30e08120f12070721100a0101e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180770200,506) else (if page<56 then (0x1c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d0605019d2eeb1b01bb0196310f0a100f0a03141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a0803161217030707100705308a01c0081808050712120c030707090708040183040201990d1801180703170b0601c4230d130a1005020809031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f008071805042f8501b301d728080207070211190e07030601110803051b06011106061a080612200601060b060302b61e122104045602eb0e0109100604029f1e170b180601020709040f0707050b030806080205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050150020e019f11102f0907110a0202d808120f110807090f090201860c00,536) else (0x8080202060202012f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de021008030441080201b728080a04045001a807210f11010e080301990707081205050106120f28050401910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e1007035b02a52ed701b3019f1f06052ed7019a01b807183a06040198019f07180406070708020707023808042f8501b301c0172105045b32af01b707231706041001c0020731a2070f12040701a618022804061001b0300804063e010701af290a030701b6082c0308038606011b0705070601070812170703050706080a07110a0601070709070c030703021a040803020c0e021e1a070502840e1122040602d7021e0218050501990706080a06120e030707090c0501b5338310110f02080703060502110d0201e11707050c050201e019060533050330e21b01833801a503100f29090430a201b101dc1d04040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d6111119100f090101870b00,551))))) else (if page<63 then (if page<60 then (if page<58 then (0xc0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e12002062efd02cd2008040601b2019b1311190b06070805308a01c0200804030907080302ca3f05020307100106090301d70a1a030402b329030d120204070302ca460307110303070331e80e0209060f021d080401a21c19070307070905090401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f050331c604080304290304080903200b020702b63707040507030503070a013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c080302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318080201870400,480) else (if page<59 then (0x1b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f09100f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b0a01870a00,500) else (0x8080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba150901112706020c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0070909063006025b319702bc0c0c02020f080401ff0a0e0a07052b0702019f180c1428050207080622081117070202d10806123005032d32fb01c038040432a101be211904047c01be290208050501cd01db0703050e10019f3b06010707080301f107030410050201f10707050b050201c80718013905036001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a618022f050402c931020502fe07180b070e0604101117030502bf0611020f0811070501e920020602d0090f1108050502fa010602ee0106100f12030633941702080406380702060c1217070307070704121e0307020509071201870a00,482))) else (if page<61 then (0x1e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f07027c1001ae10190205030e0e02080c0231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a0703301d100304050402f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238082001870400,507) else (if page<62 then (0x1cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b0316070401c103111020040807042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c0050531f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707031001b01028040501bf1001b03008070907110901321404030a041007011801a83f05040107070504090f0c01050304030e1f060301a201b20e310e050502d40e2a070509030d080301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72402041f1a030201091504080302e9600301030e060138060107070310010d090101c020180705050201c0201f03020c01880700,569) else (0x28918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0130ff2d029d070f12280710090202bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102b329070920050202a0130f1a03020a0117090a0202d90818081007060301b1019a152b220408070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c020100807050120020603014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f033e01880800,445)))) else (if page<66 then (if page<64 then (0x2b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050202be1e19071f018a0600,447) else (if page<65 then (0x2be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8300c030918018c0700,367) else (0x1c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3300e010918018e0700,429))) else (if page<67 then (0x2b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b070120010310080202020602020404380301050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f0818060240010310080202071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e030140010320040c01910400,385) else (if page<68 then (0x400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102ca0106051c01110a04060c060a0d01241d020109120109080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202432eac018b01ff11010f0708020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4180403113001940700,410) else (0x20010308010334c6010433ef010401b53393020402be010502af1801100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f062204042e32cc08100110190710090101c01f1907030d060102af281904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010080401276401c016101905020b0f070b01400103200206030131d902cd041820240602018b0201c03d0502040602110a0202a1030901033806090c09020b02a425031d0606040b0902400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e020801970400,407)))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then (0x1fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050c0f24070101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e410701349101031808020233d001045b33ce1f030302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499103001990400,373) else (0x208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe016004012040019b0300,429)) else (if page<72 then (0x10e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c1023c040402cc020908101b090703018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e340502400818019f0400,434) else (if page<73 then (0x208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c01a40a00,349) else (0x2d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090132ab01f807070812210702020e0201291001ec030d170409100406090c016f31e0400302083802026f329002033010020233ab0104019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010230080801a70400,404)))) else (if page<77 then (if page<75 then (0x19d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e01a90800,405) else (if page<76 then (0x2f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110010302083803011001030220020208182003013001023e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe0109182001ae0600,381) else (0x1f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e070301990707080207070220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140010204080201380802020404020102f7040301b30400,473))) else (if page<78 then (0x2043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc020121040201f903031e032006014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711102001b80a00,425) else (if page<79 then (0x1e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e030201fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c00700,330) else (0x20010310020201cd0400181b02cc02310501181b02d12e040101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a180501200102080102021002011010020210080801c70400,334))))) else (if page<86 then (if page<83 then (if page<81 then (0x18080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f050401180201cd0800,320) else (if page<82 then (0x40418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c0401d50300,347) else (0x32d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e1040034f301011c02ea020101ff030204081001e0070002041c030102081801df0400,312))) else (if page<84 then (0x282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034e30101338101eb0200,305) else (if page<85 then (0x1d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb02990200,276) else (0x1a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da02bf0200,280)))) else (if page<89 then (if page<87 then (0x18d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a902df0200,278) else (if page<88 then (0x7b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d801010199010101950101019102ff0200,277) else (0x6201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f03a10200,225))) else (if page<90 then (0x3b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006503cb0200,216) else (if page<91 then (0x2b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f03f10200,256) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c70200,83)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5842 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5842, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨134,0xdd5ea6c1820b0050026411008704001c40d0061,63,0x4f30b358ce91df8283065e107b255e2b046b108d2181a24b06ca8c961c3028183fd02c30f842ea46498c94010c27bc70e8c95078203040c201531750355065c8e5000c40040a7c95592b125688ad796d12d525aac8af146e132c4d6c4db8ca114b620d85898ae422642bc4b5f0acd1884327c6500c9e⟩,
⟨134,0x6eaf4da0c1058028013208804382000e2061,58,0x3a831a02f6164c6240b260c0e27784eb89ed1b7428649880a0c2c4c27f4b06960e1c3a38604308c99163e34a83848d1010d621b0582874b1a2a0218b5c94b519720040ab315a22b865b44b5496ab193c457865b946e132c4d6c4db8c9f1940328452d883616262b905669132⟩,
⟨1104,0x6f5f5e9ac7d36668849619807c03641820b604c822010007103401840b404902000e8062005,32,0x90c12d455f04500d921fa03cd87c21752016802a0085009834906ac8d6d29a8247429d153a2b4456bc20381842ab22b9049688dd185034dc65c8d54⟩,
⟨2145,0x4d816c07603901980b405402380f807003701900b8050006,6,0xa930bcc036a12d435b0489⟩,
⟨3219,0x3901980b405602a013808e006,3,0x55405e501be⟩,
⟨3219,0x6f5f3a024b05b02000e407103601980ca06102c013809204701b80b8050005,19,0x164c2b286500ac4218455e8abe19262fbc44d09860318004ca9d15890aa032dc6210ae4⟩,
⟨3220,0x6f5f69d9d012582e016c0b005782a4140091047022010007f03881bc0d806a030816009204701b80b8050005,23,0x27a02430da2096a2af879981be036a3d6caa71522244e32f86688c931ae6004ca9d115e26202b005c48b99⟩,
⟨3219,0x37af9d012582d810007103601980ca06102c013809204701b80b8050005,2,0x6498ce4⟩,
⟨2152,0x6eaf3a024b07c02e016c0b005782a4140099048823811008003f81c40de06a03401840b004901b80c4050005,41,0x31a0b7c2c682d4155b1e5605ec6db154e1b442ca843401be1ac6301c6ac8cd01926349064a0d251712365c5cc892a1972004cab315af2b785aac621007926201fac4370ac003085564b688ae4⟩,
⟨3220,0x1bab0cc03041600a004c822010e08003881bc0d0061,39,0x38ac50c960b2c4c40ec81f12cc1b7421a037787e70fd6350c00811321a6e5a903a10dec0782101c4db96a92d5630a046e89fc1c3a328052d8876106c327865b8c9f16262b3465c8086⟩,
⟨3222,0x1d80cd05e02c015a0a4050024411c088,4,0x1ffe577480a0f33⟩,
⟨5842,0x37ae0e006602000e406a03301900c205a02c01580a004d0238110018006,11,0x2ad018e0ba6037c2d48aa70bca197c3300ab31589⟩,
⟨5842,0x6f5f3a024b06602d810007f03881b80d4064030816009a049023811007c0370130060018006,22,0x58d155d063853f433f01af094a181c24308f8155c2b04b6908f513ba54e8ab315892b8632dc6210ae4⟩,
⟨1104,0xdd586601820b0050026411008704001c40d0061,62,0x4fd1394141836e8b690db616b62d740bd8b47192c484c95786c90fd01ee03cd87c21a7c2ea464a0450186224b446e8079030827f06140dec1c3a14e86aa0cb900260040aac95a22da232788af0cb728dc31089ad8a5b16262b905668d3710ec5ad0b5203c1080e02184db8c9f106c5aa4b558ca0⟩,
⟨1858,0xdd583041600a004c822010e08003881a00c2058,55,0x2ea43ee08680ff42e9c56101841aa80040aac95892b445b4464f0b1315c82b3469b8742192a593c46e8e161bda583843b16a4143237ec6dd09f92c4e57ac89903c1080e02184db88362d525aacae895e82bce57a4aef95ea08a0296c9ad946e1940457864f8cb9⟩,
⟨1984,0xd3609984961c007e83301820b805802800fe0710378100074031,9,0x7c027f836885c487e70f362e643f596a4⟩,
⟨1104,0x6eac1820b0050026411008704001c40d0061,78,0x5c086bd258645c0781893a1a0046b883d8cc10d921fe83dc0bcb16b61f703e109dd17521f005768aea0e842d1c6dd09ed1e6652084fc8a191bda37ec46e9310141a5a80b13960e2bbe5744b3a961d1c2c3254af495eb2bd457a0af384501aa832e4ad115c32da232788af0cb728dc31089ad8a5b15c82b348990d3710ec5ad0b5203c1080e02184db8c9f106c5aa4b558ca0⟩,
⟨134,0x37560c1058028013208804382000e2061,68,0x17942d48660032302f623d44ee834a168e23746dd09ed1e4a3ccc4fe89f9143237b06fd8a0119a05898af595e02ba257b4692960d2c1c583cb06160b1b2e38a8435886c15fe2c2c5808b061a2a11401e0840710ec34dc043113219720040ab315c32da25aa4b558c9e22bc32dca3709b718844d6c64f8ca014b620d85720acd⟩,
⟨427,0x6eac16c0b0050026411008704001fc0e2061,72,0x192c5b4873181ab170c2e245448cda256233b46db045a179a23d400995c300f20f04b5496ab2d86015002d004c1a7c1fa036487a424261ee03e10ba9010a34906c994d4123a56bc4968d54030823700608af118845624aac94f92d7c5ae4008053a15c82c1469b098c136e4d6c64f8ca0159a327865c95a22da25ad05180a5b10ea02186508836⟩,
⟨1104,0x3757b4ed646a6f3f80b0054826412208703881b40ca049,6,0x6db0ced031a336800816d1⟩,
⟨427,0x37560b6058028013208804382000e2061,69,0xc9625624ff46db0e6308b42e185c48bcd15122ac866884501b7406ac90987b80f8434f85d4805a00a802140260d241b262474a6a16c3125a2370988053a1aa85688ad788752d685b040c20ae40782030457896be2d723108582898c136e4d6c64f0cb91a6c28c00430ca114b62b3441b0c9f2b125564a7c96d100205aa4b558ca0⟩,
⟨1104,0xd1f031816e0b00548280132091044021c08003a01880b8050010,14,0x70515ea219e071c7950e620faa1f9c161801300c4004069b0ec5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨134,0x1bab058028013208804382000e2061,54,0x80490001bca34f86fa921317521ee03f587bb08a057bcaef0ec51c263abc0d583c1158403040c20af1160a5af8b5a0d362d721d3443a8a301318021865c8010194253e4aac95892b445b44b5496ab193c4578a3709b718844d6c64f8ca014b620d85720acd⟩,
⟨193,0x6bd359024b0e085302000ff07e83e01e00da06082e81640b00548280132091044021c0c2050024811c08000c,20,0x2f82f8818c96be2d72499c4fd0df000202c4c764112d2bd228348af0a1226d032e4b381624⟩,
⟨427,0x35e9a6d133092c2900f803f01f00f006a03401680b004901d00b805802400a0044018005,13,0xce13200070ada82d800c42c4cb5f96c31b2a014cb5f16b9⟩,
⟨193,0x6eac1820b605802a4140099044021c0e2061,57,0xce1a542f340d596be02f804b806e16b90194101c1fe03ff0782030403c818418504bf47640a0d10d2355065c80102ab25598b6896a92d5645784db935b14b62c4c5720acd1b7e21b441b0db6193636e864e8c3128dc310864f8ca02d7e5b0c6ca8c9a010c3278988112d⟩,
⟨427,0x1bd7da76c8b58e24b07f83f416c0b0057829814009104702200e206c032816809204701b80b8050005,23,0x578081f8f3313da4ff44308b89157c2ab45e692d217de22684c314940318336867480132a744c40b608d6d⟩,
⟨427,0xdebed3b645ac7d1f092c1fe0fd05c02d81600a9050024411008703881b00b4058024811c08802e,19,0x3ccc9fe8f5b171248545448cd719a206ac73106ef0fce0040aac915e26201e4446e16c1⟩,
⟨793,0x1bd7d916b1c16c07103601940b404901f00dc04c005,9,0x4b8179a1ad82428bef113426180c6153a⟩,
⟨193,0x37560b605802a4140099044021c0e2061,64,0x77642989fe8b8617124ae05448cd719a20c6495892130f701b243f407bb03560f04029805a009834906c9818429a82bc4b6096be11b85ad069b16b914602630060912d1972004065095592da25aa4b5589b718844d6c64f8ca014b62b90566886d10de20d86db0c9b1b743274b618d951934021864f1310⟩,
⟨193,0x1bab05b02c0140099044021c0e2061,51,0xc7855b0079030605eca088b8915e22d149fe96be1be00f04b5c886922641010422887501824c4000815592acc5b44b5496ab22bc51b862116b5132c4d6c4db8c9f194032845720acd10da21bc41b0db6193636e864e96c31b2a32680430c9e⟩,
⟨427,0x1bab05802a4140099044021c0e2061,54,0x1e08ded00a658380e0804c2bd4579c6920ac21c18364c0c20d3629a82bc443516be2c4a5ae477d8ec5140032e4009801019425564b6896a92d56457865b946e18844d6c64f8ca014b62c4c5720acd1b7e21b441b0d95193432786dd0c9d010c44bc75780c1⟩,
⟨134,0xdd582c0140099044021c0e2061,41,0x14d41be257b4afc96be1be857a4b12162307825ae498e8a0d10d210104228875035644bc0608dba1b2a327464d0dbf010c20d865c96a92d5632788af146e2d6a26589ad89b7193e32806508a5b⟩,
⟨193,0x34dda4005882a4122040,6,0x94e0a30211c423c38d8791⟩,
⟨427,0x37560a9050026411008704001c40c2049,21,0x4c815fc14e8a7c95892da222008968421078203040430a5b132c4d6c4db8c9f19425aa4b558ca0⟩,
⟨427,0x1bab054828013208804382000e2061,14,0x518070a1a6c2b300d58791132c4d6c4db8c9f1940328452d8086⟩,
⟨793,0xdebe9033a024b07503041620a004c824411008704001c40a0049,11,0x387461415e702861da07d6071b1ca000409ad8880⟩,
⟨354,0x37560b6050026411008704001c40c2049,19,0x5880ab031902b82b9065c80102a5a551cb68899626b626dc64f8ca01942220004301ab⟩,
⟨354,0x1bab05b028013208804382000e2061,16,0x17122ca85c68b4e106434a86940d2715980588ad116d1193e22000431310⟩,
⟨1224,0xce8099849611007f83f41200610280124060005,14,0x5c48b2a014436a42c9803b0b94014c05583e802ba0f04b5496ab⟩,
⟨1858,0x1a6ed2004a02000ff07e83a81820ba058828013209104381c4092040,2,0x4f71132⟩,
⟨1858,0x1bab05b028013208804381c40c2049,36,0x2a61ca058296be2d6834d8b5c8a3013181d0806084c819720040a7c952d2da23278621099626b626dc64f8ca01942296c4400086262036fc5da8db6193636e864e8162⟩,
⟨354,0xdd582d8140099044021c0e2061,67,0x3bb4a1a937826fa44a401d9218054a0fa08330a2507824488b13961425f62828af495eb2bd4579c70e96be26d034bc373113215b22b40b5c8a301a6e1fe03e90d3615981d08b5f96c31b7436546db0c9d19342ed464d8dbf02c44c406aa0cb9002053e4b6896a92d563278a37099626b626dc64f8ca01942296c4400086⟩,
⟨427,0x1bab050026411008704001c40c2049,28,0x2a61ca0b5f16b4160a5ae4518098c0632057040e81ab19720040ad116d1193c31084cb135b136e327c6500ca114b622000430ae4⟩,
⟨793,0x1bab054828013208804381c40c2049,19,0x433c705015d15fc030400814f92da25aac4cb135b136e327c6500ca114b622000430162⟩,
⟨1858,0x1bd7d3703e01800ba05401c40c205a0248100074005,10,0xa98728160a5af8b5a0d362d7228c04c60cb9⟩,
⟨427,0xdd5828013208804381c40c2049,32,0x2be858900ab91e413dc4da098e8742063236e86db0c9d193636fc0d58cb9002054b4b688c9e188426589ad89b7193e32806508a5b110002188978162⟩,
⟨134,0x6eac140099044021c0e2061,46,0x98e8dba144a32746df8832084206641e096271f5857acaf38e1d15a01e203730a30106a34dc6940d270ff01f4869b0acc035644bc0b10880010c296c4cb135b136e51b864f8cb91ca0004065095a22da25aa4b558ca0⟩,
⟨354,0x1babce8092c1600a805002641200710308124010005,35,0x44bc50d93102c4e1e9026415f7233202906dd01571b6c164c0370c9d14b4326c6df85ca043005700ae84042d6a26581f4135b136e3284a7c96d108420f04b5496ab⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨427,0x1bab125038414009904381c40c2049,34,0x40d93381d3c452c89913851a2a433c0ae94f91a203918a5a8636160a1ca40a6952d0020391457d84142b445b4465c83e0081228cc1e08e3f010c5aa4b558ca0⟩,
⟨354,0xdd582c014009904381c40c2049,58,0x8b191482c50168c8f111da238818902f087ec01481b8430b08e711bc520c0d586361a202c14037034a219e1728394821802ba34540cc9132029a10501f0040914b42bec9c28a3302c452d465c8010194253e4a9695472b445b441610e461c8a10841e08e3f010c5aa4b558ca0⟩,
⟨343,0xdd5892c14009904381c40c2049,38,0x40e0153106a57a43b415f50dc25af80ab806e01485ae452d02180b2604740ae03e8188426dc65095a20584391421083c12d5217280ae888002c453e4b6880101c7e0218b558ca0⟩,
⟨343,0x6eac14009904381c40c2049,60,0x2bf05a607fc93622340537469f062410641fb01be86e10c2c239c5a28b052d722378663806e06941ca4055807e29062bfc5808a7d0426053420a03e014b44be80d58afb270a28cc0ab90cf02ba22000b10cb900203284a7c952d2a8e5688b6882c21c8a10841e08e3f010c5aa4b558ca0⟩,
⟨134,0x37560a004c821c0e2061,50,0xb4595eb267a13502d40dba15a001b46ca8c9d1b7e1e2068a82182d8620c841a83e828dc5afc89903f514662b645180709082834dc6940d271a6c2b300ab8421078239147230e3f05840218b5496ab19405688a7c8ca12da214e865c8010⟩,
⟨343,0x1bd7da76c8b537a6ece8092c1820b805b02a411008704001e40e20680308124062010,39,0xe7c8cc07b80b501f0869f0b450b82063077e019208b22fc46788cd1179a22705608abe00b4015048e8c0d00980610ad7955900205b0cb5616af15c82200b5589b72d822bccb5f0c42⟩,
⟨348,0x369db2104001fc0f207103781b00d00580280124012005,16,0x157c30340df01842b585544aab86980d3233946688b9919f4004c02b805a⟩,
⟨348,0x6d3b645ac704001fc0f207103601a00b40580280124012005,16,0xd2e2fc46688bcd15822af80c20c0d2aaa56acacf0ba902b85b0402b805a⟩,
⟨354,0x369dac8d4d83f41b40c605d02c01520a004d826412208e04381c40da065,17,0xeae22be0704af695dc1e563ccc77e0b4529282d6c6748013002038fcb6096be⟩,
⟨427,0xda76a6f3a024b07e82c01520a004c824411c08704001fc0f207103681a00c2049023811007c014,24,0x8a81704ad5059317e230343038bcd19fe274c5590cd102c42b08b61915e28dc4d6cb608af32d7c3108b658086⟩,
⟨427,0x35379d012583f416c0a9050026412208e04382000fe07903881a80d00610248100062009,34,0x676889c19fe247460695ad2aae06100d587e805861f080ae005a00a8018800816bd2d862b9044004260f2226dc5798c421a483574a6a16cb1adc5af80430cb9⟩,
⟨793,0x1b4ed916a6f4dd9d012588501fa0b605802a413209104382000fe07903881a00b0049,17,0x69919ca05f46768cd1113833fc098091d181a56b400816c3136e3108b6096be⟩,
⟨427,0x1a9bce8092c1fc0fd06082d81520a004c824410e08003c81c40d40680308124080031,39,0x44788af96272c3a57b4af595e71cc239886f601ab0098555c18c936800202b908af088028dc4d6c5798c421b725b20b6081571a483574a6a0d6e2d7c32e48968e3f084c5b2cb5e8086⟩,
⟨793,0x6d3b5379d012588c41820b0050026412208704001fc0fa07903881a00c2049,24,0x2aaa5588026032302b82d5c5ae817b168a0d287998f251bd85784af600102d862b9071f8af32d7c3108b658086⟩,
⟨1858,0x6d3b64226612583e80fe07d03c81c40da06a030816008003a01880a002000a,10,0x5ca0b8913a61fa05a40cd105862d7467087c2⟩,
⟨427,0x69b73a024b07f03e01820b6054828013209104382000e206a0308124080031,49,0xcd502542ea409815a02b5a555caaa1553009805703a1134d2d240c646bd0db5035636e4031001015c822003c8946e136e4d6c9880af318845b2069301571a483574a6a0d6e1b285b04b5f0b0519725ae48968e3f084c5b2cb5e8086⟩,
⟨793,0x1b22d63e7404960ff07e83c01d40c105b02c01520a004c824410e040,35,0x470c8af93711e8a5130758142e284c50d479a8dec24ce4ff4af016702d3257b497e8a12141437c076416272c48588c506936823c04e508af0e3f225a51b89ad9310⟩,
⟨1858,0xd916b1c10007e03e81e40e807103401940b4058024811c048005,8,0x11462af848e8c0d2b4856a80950cda⟩,
⟨1858,0x369db22d6382000fc07d03c81d00e206c03401680b0050024811c048005,9,0x15ab2b3c30345d48ac1158033443a116c1⟩,
⟨1858,0x6ea769db22d6383f010007e03e81e40e807103601a00b40580280124012005,13,0xcfb1752303466895a02b5a1a70aab81840e845b0402b805a⟩,
⟨2075,0x1b4ed646a6c1fe0ea06d03041740a9050026c13209104381f40e206d0350100074031,27,0x32587e20fcc2bb83ccc7338f5d140c48543fd0b4519ae0b0c5ae8ce10f8434f87280062002022002130e3f0f2244b4b6096be⟩,
⟨343,0x34db9d012583e01820b6054828013209104382000e206a0308124080031,48,0x19a204a867d8ba902603034ad015ad2aae55500260742103635e86da83191b7606ac0ab8d241aba365069316c829a82bcc6b716c12d7c2c14b5c8d5419720040b5e96c32d960218572115e1100109871f912d28dc26dc621135b⟩,
⟨427,0x1baad63e9b01fc0f805b02000e206a03401840b404901d00c4030005,35,0x181c0d789d9090c23d436487e80f3621b83e1015c009824f8aab14fa2a6856f46dc95ac2b5256bc692091d1aba3650b6414d415e635b8b608cb900265b2c57208dd⟩,
⟨1858,0x6f5f699ac6cd202f01700b005682a411008703881b40ca06102c0154020009,13,0x5c1073e3bf022c8b47292c33885ad8ce900a801680080d3e⟩,
⟨2075,0x37540f803081680b2049,5,0xd94179e2be05768aea⟩,
⟨2076,0x1bd7da669b33a024b05c02d81520a4050024411008704001c40d80680308160092031,30,0x9e4965015763ccc6fb160f19263d6c7310f5d19a61f9c3778ac00fd62ea46aa0b1322bc32dc440079128dc5a9046e95a2030855640080ae4⟩,
⟨1858,0xdebed33641ac6cd2092c1780b805802b415208804382000e206d03281840b4058028011c020009,14,0x2b10abd073e3bf05e78b47292c1d085ad8ce90aa032dcac48d3e⟩,
⟨1858,0x6f5f699b20d6366904960bc05c02d81600ad054828012208804382000e206d03081680b004902380f806e009,22,0x440889a130c11485a38c961cc62f3c5c40ab21512334c3a1005a00a8004057204262a7455649138d3e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1858,0x6f5f755ac6d3667404960f806082e016c0a9050024411008704001e00e206a0340184092031,33,0xab219a62f3c0be817c05121d0895787e80f701e6c3e1081c1a46489c6168d9419725ab0b5796bd110051b84db88dd2d685a900c21559103631080080ae4⟩,
⟨2076,0x2f008003c81a80d006102d0160092037,9,0xbca17e233004bd095c12dc24a449208e8⟩,
⟨1858,0x1bd7dd569b33a024b07c03041700b6054828012208804382000e206a0340184092031,8,0x2d821d086ca081c2b5e206c62108dd⟩,
⟨2102,0xd9069b33a026612583f81f00e706082a4140099048821c10007f03881b00d0061024810006e031,49,0xbfd11ea3ac0ade81c12b383c6c5d493c90f8027b47999482143237b06fd8a0d2d425898b2815eb2bc057446fb160d2c1c583cb06160b1eba3bf06aa0cb9002600405898ae422bc32dc4400e3f225a26dc9ad96a4244e30c0a370c42⟩,
⟨2145,0x18c0b805802a414c0a404b0238110087,5,0x160f038a3d740098010⟩,
⟨2152,0xda66c834d99d012583f81f00c105b02a4140099048821c10007f03881b00d00610248110080031,45,0x1af0c0e12184ec87e80dde21847580e6317fa2e2055906d715842a240c2155529f454d0ade959e2b382ea449d0cfa19e620d829d001300202b904400e3f0f2244b440d808626205a9046e96c1244e30c0a370c42⟩,
⟨2153,0x3699ac605e02e01600ad054829012208804381c40da065,10,0xb0690001eba405077e0b47292c2d6c6748d3e⟩,
⟨2154,0x2000fe06e034019c0c205702480f806e026,5,0x15c00d7223d4559093a⟩,
⟨795,0x4120fb03d81700b4050027013408800c,4,0x16340c6caad9561⟩,
⟨2557,0x364024b07602f016c0b0056828012208804382000fe07603081680b0056028013808803e01b809803000c,23,0x6bc3038486174c53eca9a958406362d486d113fc168e32587318b881712004c0080cb726205b049138bcf⟩,
⟨2651,0x6d33641a6cce8092c1fc0f806082d81520a004c824410e08003f81c40d00610248100062009,35,0x1ae8aab8aae151227f4435093a19a621a495786c90fd01ee03cd886e0f8434f8434005a00a014e80080ae4110038fc89689b71036310804308dd2d685a90b609227⟩,
⟨2102,0x6d33641a6cce8092c1fc0f806082d81520a004c824410e08003f81c40d80680308124080031,18,0xaaa81842b3c2ac85d48bcf19f405f06798868106c0040572081b1884021898808dd⟩,
⟨2102,0x6f5b753b4cd9069b33a024b07f03e01820b6054828013209104382000e20680308124080031,41,0x1af0c0e121847c14fa2a6856f4aa9828902f82f3c435093a19a621a495786c90fd01ee03cd886e0f8420d852d8db90a74004c0080ae4110038fc89689b71036310804308dd2d685a90b609227⟩,
⟨2152,0x3fc1d40e706d03041740b0054829014009b04c824410e040,9,0x12cc1d2e2818b058f5d1df8394071f912d⟩,
⟨2154,0x68f81fe0c105c02a4148091044021c0de031,11,0x40ecb0592cc1cc43d743f386ef0fd6350c4400791⟩,
⟨2651,0x6c834d814807f83a81ca0da06082e81600a9050026c13209104381a00ce05a02c0140092040,26,0xaf48a0c05784abc50312971df421841448eb002f8398c5fe8bcf17102ac85570ac2030839400080e3f225a5b049138c30⟩,
⟨2102,0x67404960f806082d81520a004c824410e08003c01c40d40680308124080031,51,0x27e89ca0db516ba2d1c64b0e772bd237b45060a06255e1fe83dc079b0f8434f85d495a02aae296c435149619e621a041b0d23244e5b046cc0c2d1b28355065c8e5015c8457844016ab28dc26dc9ad881b18845ad0b52074202ae44b471f8086⟩,
⟨2765,0xd36082440a17004001fc0f207103601a00a004902380e8062005,14,0x34b0ce502fa3354603812c037c1e6c5cc8cfa0fd62ea4009954d⟩,
⟨2765,0x1a6c10488142e00b604001fc0f2071034018409204701d00c4030005,18,0xd78607090c276447a86c90fd01e6c43707c2159a24f80098ae411ba56f4a9a14fa⟩,
⟨2811,0x6d334d82090b802000f207103601a00a004902380e8062005,9,0x69619ca05f40960cd30f362b003f58ba9⟩,
⟨427,0x6f5b755a6cce8092c1fc0f806082e016c0a9048822010e08003c81c40d40680308124062018,51,0x194024f04a0035e1218559093919a621a495786c90fd01ee03cd87c215f6348c6ae12271ace5b20a6d96cf1b7206ac65c80130aa032dc440146e2d685a90a9a14fa2b0e56b456681842aac2b90acf95ac2b5456a440e08dd103631084db8010⟩,
⟨2154,0xd1f03fc1820b8054828012208804381bc080031,13,0x1623143240ec9660e62243e1f9c377886a0fd6350c4400791⟩,
⟨343,0x33a024b07c030416c0a9050026412208704001c40d40680308124080031,78,0x65e8d62155c120c2e901af181415882d894310b50527c67492021e8a4f3075992fd1cee59acaf48e2a1eba21a05060a0624264abc36487e80ff41ee03cd87c2175221a80d58acd0308561caab159f2afe53e8a9a15ad2b5856a8ad4881c11d020d83a1053a1aa832e4728001300202c4c572055022bc32dc4400e3f225a5aaca3709b726b6206c621008611ba5ad0b520157⟩,
⟨343,0x19d012583e01820b6054828013209104382000e206a0308124080031,11,0x348c6698c2d15fe2c2c580815719720218a370c42⟩,
⟨427,0x37540f803881ac0c204902000c4050010,11,0x365057e16c12b425af8a9996b9074834dc3fc07d2⟩,
⟨343,0x67404960f806082a4140099048821c1000710308124080031,13,0xe1d1c2c27f00ab81ab197202185898cb71100109871f8791⟩,
⟨427,0xd916b1f3a024b07c83a81600a90500264110087,7,0x38bc7680e2129a844b4b55946e⟩,
⟨1858,0x1bd7dd4e7404960fe05b02c0140099048823811008003881b00d0065030816009203701700a0018005,31,0xc78795859f0b5055e42b10ba61b5a2f1c55c8ab517322fbc5440c93031805f40c68ce40aa032dcb558c422acc562456001842ab22ea457215a2⟩,
⟨1858,0x37afb21ce8092c1fc0f905b02c01520a004c824410e08003881b00d006102c012405c00c,34,0x666928b0e2638a87680cd00e842b000c20010225a51b89ad8d251a6e5b4046e95592d902ea457215a20dde1e4473107e72d485ae4b5f01ab1c7e5b2c0430cb9⟩,
⟨1858,0xdebec873a024b07f03e41820b6054828013209104382000e206c0340184092031,47,0x2e2458d93fc063c05ec9a693c9168e4e48b47964e1e663cd470d0e7709a430a03a10e62067c1f9c3cd87eb175214e86aa001016262b9065b912d2d5651b84db935b2d485ae4b5f01ab1c7e2200b65808619724c40ab315a2⟩,
⟨2102,0xce8092c1d80cd06082c015a0a40500264122087,7,0x57a48000dec2028325871f92af⟩,
⟨2765,0x67404960fd07c83b01d40c105e02c01520a004c822010e040,12,0x29a43b789b30e1a14244774a6e9392225a5aaca37135b⟩,
⟨2811,0x1bd7ce8092c1980b604001fc0e206e03501a00c806102c013409203e01b8098030005,7,0x5b4803c818400262b90aac817b⟩,
⟨1858,0x6f5f6439d012583f81820b6054828013209104382000e20680308124080031,52,0x132223e49a68cc12b685a3c5e58e7715d430a057d88f513ba36b45668b5b16ba2d1c41b1213255e1b243f407b80f3621b83e10d3e0e845b2029d0010225a5aaca3709b718844d6c69b96b42d482374b5c96be0356055c71f88802d96021865c95c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2811,0xd9069b33a024b07c83a81600a90500264110087,17,0x148e28644a2477e0edb09ac38a87ae8e2f1da0489ca6c053a225a5aaca37135b⟩,
⟨1858,0x1bd7ce8092c1820b6054828013209104382000e20680308124080031,49,0x1479285c5098b4c93fc2c4620d890994d223ba517850407b8286238ac70c0dec0f8434f88a191452c1a57a45d48e1a141a21a89c987422b442b908af112d2d5651b89ad96b42d482becb5c96be03565b2c04301571c7e220065c9310⟩,
⟨2814,0x6eab643a6c07c83c81d40da05d02c01520a004c822010e072,6,0x7150d201da044b46cd8d37⟩,
⟨2983,0x1a6cce8092c1f20cf06683041700b0054828012208e044021c080018,14,0x50d0e2b28be38a8b138df609a457808530f3322bc51b89ad96a4⟩,
⟨3219,0xdd567404cc24b07c83a81820b00548280132091047021c09c040,18,0x57f14d21ac64ff06d10ba717102e2429d112d28dc4d6c57d96b92d7c06acb658e3f⟩,
⟨3220,0x33a024b10688142c00b604001fc0dc06c03501a00c2058028013c09203701700a0048005,21,0x17d0d2e32f424289dd093c17cc0da8593155c158832801840026154065b8b942a4256f4a9a1555⟩,
⟨3220,0xce8092c1f20c105b02c01520a004c824410e08003f81c40d8068030812408002d,37,0xe2f2c1c35a8af50bc71c3a2bb45750c281928561cad0159e2b382ea45cc8c931cc41f9c09607bb00202b903c8912d188434dcb52131011ba5ae4b5f01ab1c7e5b2c0430cb9⟩,
⟨3221,0x8240d80680328154088024,2,0x5f78696⟩,
⟨651,0x33a024b06082d81520a004c824410e08003f81c40d80680308124080031,54,0xd78607090c23e049d0ccd192a015c1458aea02f85348a54949f178e2bf847a89dd2aaa53e8a9a15bd2b3c5674ace0ba90fd61b243f4079b192814e8009801015c851b84db8c4226b6349469b96d015f64c4046e96b92d7c06ac0ab8e3f11005b2c0430cb9⟩,
⟨3220,0x1bd6dd4eb1b3a024b07c83a81820a9050026412208703881b4080031,16,0x16ba36d45a38acd106c484c95787b80f8434f84400e3f2d685a90b5c96be⟩,
⟨651,0xce8092c1820b6054828013209104382000e20680308124080031,52,0x17de1a580be813117aa32f45568aae0308324caaa8d661bd85678ace959c2286451461415e917523868506886a272636e41458c940e840040572115e225a5aac9ad8c3128dc310869b96a42d902becb5c96be03565b2c0ab8e3f110032e40431310⟩,
⟨1858,0x36a1a6c07c83681740b0054828013208804381c40d2049,7,0x3b406680e2a15fe2c0468a912d⟩,
⟨343,0x33a024b06082a4140099048821c1000710308124080031,21,0x14621c3a280070b087c05161d086928d372d725af80d5815719725b40b658086110038fca37135b⟩,
⟨651,0x1b4ed916b1c16c08003f81e40e206a03401840b404902000e806e0310140060020005,24,0x35e181c24309d911ea1b243f402c310dc1f080ae093e00260188ade953429f456a402615562b5824745720af3⟩,
⟨3220,0x1b4ed9088242e008003c81c40d8068028011c088024,5,0x69619ca33445600ba9⟩,
⟨3230,0x37adba9da76b235379fc05802a413209104381c40da065,4,0x1b6a33b46708cda⟩,
⟨3231,0x1ba9da76c8b537a3e12582d8152099048821c10007903881a00c205a0248100074031,46,0x328049e094006bc2430ab21272334464f06c90fd00b0c3e10c9400b404bc02601842b0e5558acf94fa2a6856b4ad615aa2b5256bc48e88dc0a74004c03100102d862b902a80cb7110010983c88d362d685b0457996be⟩,
⟨1104,0x1ac8d4de8f81e00e005b82a4140099048821c0d806802d01600a004902000e806202e,29,0xb1a173a0c780bd95612ab44f245a295542aa63cd479981841cd42b0819f0450058601880080b13084c38fc3c88d362bbc59387628880⟩,
⟨1104,0x6a6f47c0e005b82a4140099048821c10007903881b00c205a0248100074031,23,0x36004588c0d103856acacf0ba90f701fac3dd84502d862b9044016b415e65b2c58516be1a6c021865c8d54⟩,
⟨343,0x19d012582a4140099048821c1000710308124080031,58,0xa1a90dc278438286f295eb2012583c76010001bea3b8090987fa0f700b0c3e10d3e08a057bcaef0ec51c263abc64f8d241b2806ac6af94cf161453506b716c12d7c5ad069b16b9146026300ab935b188426dca370d541972018800816bd2d9602188af0cb71100109871f8791⟩,
⟨1104,0x24b0b004d822c0b604001e40ce061028012408e03e01b8098030006,10,0x32804a0093c06bc2430ab21272154065b8af8⟩,
⟨3231,0x4960b6054828013209104382000f20710308124080031,70,0xb13160e23c041ec1dc0db51df82d6c6708cf119a211406dc828b0d921fa03fd07ef07481f0864a005a009815ec09781842b0e54c4aab159f29f454d0ad695ac2b5456a4ad7891c11b04c4029d001300202b902a80cb71100109871f8791225a28bcb608b0a1aa8357c6b70d24299e5350b5f16b92d645b2c69a81572d7a021865c8af8⟩,
⟨3231,0x24b07c02a4140099048821c1000710308124080031,19,0x3d2870b09fc1d5e327c6ca0cb9162632dc4400e3f145e5af404316c12d7c5ae4b590157⟩,
⟨133,0x6f5f69db22d63892c16c08003881b00d006102c01240800370188060020005,6,0x428ba903085688aac8ae4⟩,
⟨3232,0x1b22d3767444960f907503a01820ba054828013209104381c406202d,13,0x11a822921bb44388996110038fc3c894d42d7c5ae4b5907c5⟩,
⟨3309,0x6eab58e24b06082ec1600a9050026410e078,5,0xd871d904d5c8eb912d⟩,
⟨391,0x1ba9da76c8b53622107f03f01c00bc05802b414809104001c40dc06c03401840b405802480f806e005,28,0x19ae4ac864a8fff00b42f3480a004c025e23d40c395872aaa5584aad15bd1b7236d4ad0159e2b3a5670ad10ba92d862b90b6096be⟩,
⟨343,0x12582a4140099048821c1000710308124080031,70,0x66b8fbd16b64e685a290141ffe34f80c387a828c251889c98a1b2c4c58b8b07160c1f703d7c90992960fd61fa03fd09960f341eb850a09b5187a45248a18c28194021c467692941b36327c6920d5f299e2c28a6a0d6e2d825af8b5c96b4145e34d4b5916b102ae355065c8e5000205abcb5e96c62d865b2c0430b13196e220071f912d⟩,
⟨2612,0x6b1c1d408003c81c40d405a02c014009204101d00b8058005,10,0x5608a34181a0610ad5955705aa0b5c0310b0b⟩,
⟨3231,0x67404960b0054828013208804382000e2061024810405c02c,27,0x2f345f88abe0308291460695552b56567851b0a341616365057981ab188426dc65c80102d96021857216c12d7c5ae4b5207a4⟩,
⟨3463,0x1b4ed6385e410007903881b00d005a02c0140092005,10,0x2d0c94009804bc0c215562b3e56b0ad516c1⟩,
⟨3569,0x6d3b645ac70bc02000f20680308168092041,9,0xaef179a33445f8895c148a5b04579897f⟩,
⟨3596,0x369db22d6382000f206803081680a004902080f0064005,17,0xab219a22f346728bf108880150026012f03085558ad615aa1be225fcb608af3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨343,0x92c1520a004c824410e0800388184092031,39,0x38bc70c8ed0229236507060571112e26d44ce0d241614210469a8c9f299e5350b6096be2d725a903d207c10fd2055c6aa0cb900205b2cb5796bd010c2b902a8115e196e220071f912d⟩,
⟨5842,0x37559d012584001f00b0054828013209104381f00f006c0308140092040,60,0x1b6a55989b10323069446185a385c11e4a20d8a4c85a821bc5780b2c817c252e52407a28f3f2c50589cb120be41df43bf075991dd142448087ae8e2b1c5437b097e8e772c1a57a45068a002d4828a8b5c96be1860489ca6c16c11b30365065c801022bc32dc71f912d2d5651b8621135b⟩,
⟨5843,0x6eab3a024b08003c01520a004c824410e07e03e01e00d80610280124080031,53,0x1025253e2b346d6947917462e889e48f251e665940af016992c4e5890b1191dd1410324c7158dec2c1a57a4a6914d12d90283443d0afe15f65a905150d662d72450c8a296be1c3406acb690c3126b63108a3716ab19725b2c589915e196e220071f912d⟩,
⟨343,0x4960a905002641220870388184092031,39,0x583470c1625141447743d709b5229232804388d201b2833b4a6a0d6e2d825af8b5c8a2f1a6a5ac8b698c9d193421bc42a8c9b1b7e055c8968d5419725b2cb5796bd010c2b904400e3f⟩,
⟨3232,0xd9169bb3a024b07b03a81500a004c824410e07102c00d806202d,16,0x1e5c585c8cc08c910ce3abc7310eff258e1bd438f872d0faa220071f8875⟩,
⟨5843,0x1a6ece8092c16c0a803880d806202c,9,0x12a60fb61ee0397889c0dea26584db935b⟩,
⟨3232,0x33a024b0bc028013209104382000f20710350184092031,30,0xae88dfb2bd0579c70510da115c219cb698ca01b00303440e0cb922bc220071f88752d7a51b89ad8af318845af8b5c887602ae5b2c0430b0b⟩,
⟨5844,0x33a024b05b028013209104382000f20710350184092031,61,0xdf023c02d146da8b5b19c233446dc845005161bd429d00132d86457844004261c7e44c854308752d7a5b046af8d6e28dc4d6cad7953429f4561cad6818400b00130aab15ac0fd01b2416987c21b0e2bcc6210d24299e5350b65808619722c2cb5f16b910ec055c57215a9194026dc0310010⟩,
⟨3232,0x19d012583e0140099048821c1000710350184092031,51,0x520850616a0141427dcaf489ef2da84abc375005800981f08ac395561b0e56b4ad60ca01a48355065c801016262b908af0cb7110038fc8990a8610ea533ca6a146e15e63108b6596b5132c26dc9ad96bd1616365004316c12d7c5ae443b0157⟩,
⟨3232,0xce8092c1f00a004c824410e0800388184092031,28,0x37224a012d15ab2a525484acf159c0eba01600958afc0e1232805858d9400260040b5e96c115e63108b5f16b910ec055cb658086⟩,
⟨133,0x67404960b6050026412208704001c40d806a030812406202d,71,0x558cac30323174c05ec62790cf0c102d146da915f0bc23ccc04291bc1cc41bd47e2033e0e5a1f5472800102d862b908af0cb7084c357c6b70af318844e4c9c9084f162657b4afa0a192c4e57ac8990a861bf65744af404d2229221d4b5e853a26b6579c7108ca02d5651b871f88801614355069214cf29a85af8b5c887602ae5b2c0430cb9⟩,
⟨3151,0xdd4ed3b645a9bd37088437c19007f03f01c00bf05e02e816c0a8050024411008704001c40d8068030816809203a01b80c4058028,16,0x1e4a398481091ae030e1fac3fd06ea0dc200404400af32d7c5ad44cb09ed⟩,
⟨133,0x33a024b05b028013209104382000e206c0350184092031,55,0x555416a804c0e5e016062796d3010a01880080ae4196e357c6b709b715e631089c99392109e2c4cb0e8a192c4e57ac8990a861bf65744af404d2229221d4b5e853a26b6579c7108ca02d5651b871f88801614355069214cf29a85af8b5c887602ae5b2c0430cb9⟩,
⟨3151,0x1b22ce808c044221d08083e41e40ea06d030417e0bc05d02dc14009b04c82280b0031,13,0x10b71f72433ca48115f26044ca4a6e12c7237e219c89915ed⟩,
⟨5843,0x3753b4ed646a6c4cc24b07e03e81980710368160092005,12,0x2ab22a246688db517122d6c5ae817b27f82d14b6096be⟩,
⟨5844,0xdf03f817e0ba05b024411e087,3,0x46b87308e62⟩,
⟨133,0xce8092c140099048821c1000710350184092031,53,0x16d3010a349000816c3299e357c6b7134d2d1a4e489880f332da8313caf60af3188453508af0e501432589caf591321bf65744af4161d2bce38849c9884f150c2c4cb558cb9110013488a48ca02d9651b8b5f16b910ec21d40ab96bd010c14e89ad8e3f⟩,
⟨133,0x67404960a004c824410e0800388184092031,58,0xaaa82892ac41da002c031e0e122c7c693808502f60d285a28f251e665b506278a191bf6589cae8961d09a457b0af595e82bce4e4c8a48e21109e3280579935b188451b8b55853a1972394000816c316262b908af08801c7e44c854308752d7a5350b5f16b910ec055cb658086⟩,
⟨3151,0xda76c842f012804001e40d005802480a4048008,5,0xcd104e22570606875d⟩,
⟨133,0x4960a004c824410e0800388184092031,66,0x6da939202c2287866887532bd209b846c0e1f0f5e38348a48d94189e56b4a9615342aae5560aaa15532ab201305798571112e15c04da899c13681cb43a080580256349058507271a6a02146aa0cb900205abc5898ae40aa0457865b88801c7e44c854308752d7a5b04a6794d42d96357c6b716be2d7221d80ab8086⟩,
⟨1967,0x34dd9d012584001f20ea06402a0140099044021c0e2031,7,0x213c9ad946e2d5622005430875⟩,
⟨133,0x24b05002641220870388184092031,32,0x1c3e3834af49149143c26d44da07410e4e1ebc6ca0c9a1b7e0214a6a16c12d7c5ae4543113210ec21d40ab8e3f19725b2cb5796bd010c2c4c8af0880⟩,
⟨343,0x36f9ac707501a80d005a02c014009203a01700b0010005,5,0x155700980b5c6920062⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨128,0x19d012582801320870388184092031,51,0xe040d483750ca002000c214f72b0e5554a7695a02b3c567057e0157161632686ca01ab15e6533ca6a16c12d7c3914b5c8404080e0ff01ff83e800a65ad41e089962d524d6c62109b72d5632e400980102d7a5b2c0430ae40aa032dc4400085⟩,
⟨651,0x4960ba05b028013208704001e40e206102d0124080031,64,0x1eba3bf05030cf1242636e4228129a05161b243f407fa28d826d81d203c100a601300c207c22b0e54c4aab14fa2a68361cad695ac2b5256bc48e08d80a74394000980102d5e2b908af0880225a3914393874c010a5b046af8d6e1614355069214cf29a85af8b5c96b22d9634d465c8af8145e0200b5e8086⟩,
⟨651,0x24b07c02e814009904382000e206102d0124080031,22,0x70909fc051632e45898cb711003914393874c010a5350b658d942d825af8b5c96b2145e0200b5e8086⟩,
⟨1104,0x69bb3a224b05d82400e2031,5,0x3c1080c4d684da16af⟩,
⟨1967,0x69bb3a224b04801c4082031,5,0x9b60782210420496af⟩,
⟨2127,0x69bb3a224b04801c40b6031,7,0x10181e0857118825abc2a8115e⟩,
⟨2566,0x69bb3a224b06d82400e2031,5,0x406078226d4a3616af⟩,
⟨651,0x24b07c02801320870388184092031,14,0x64d028b1b285b04b5f16b92d6411403d7884f01000214b5e8086⟩,
⟨128,0x12582801320870388184092031,20,0x229221c41458a06145e1ebc22814d41c8a5af839396b90e985ac8040008519725af4b658086⟩,
⟨133,0x369db22d6382000f207103601a80c205a02c0124060005,16,0x1146057055f0ac100980610aaa95a3181a2070acf159c1b0e20985720b0b⟩,
⟨348,0x8003c81c40d006702c014008e030,6,0xacf95ac105230345600ac1⟩,
⟨651,0xce8092c1d80cd06082c015a0a90500264122087,2,0x41b1213⟩,
⟨2161,0x6ea769db22d63ea6f4dd9d012583a81820b6054828013209104382000f207103681a80ca0580280124080030,29,0x7f91b7220a418c959f05a636d4ad615a92b5e247044e07b805162d143e78b5b02b4355003100102d865b0458580c1132c26dc9ad8d3e⟩,
⟨3232,0x8003c81c40ce0580280124060005,9,0xcfb10523034ad015ad2aae06100ae0b0b⟩,
⟨3463,0x12583e01e40ea07003201820ba05b82c01520a004c822010e040,2,0x70909fc⟩,
⟨2161,0x3753b4ed916b1f4dd9d012583e01d40e006082a4140099048821c10007903881b40d40580280124080030,33,0x7f91b7220a4434159f242656b0ad787b812385ad03cd88dd2d485ae44388d871626457871f946e29a82c2c0608996136e4d6c67887cf19a25b046500010⟩,
⟨2161,0x6b1f3a024b07c02a4140099048821c1000710350184092040,49,0xb86214c1fd06fb082920f656883dc0c9e168a1e90b5a16b9146026304388efc0f9e2d6c6788cd1010a349065c96c322bc32dc71f946e299e5350b658d5f1adc2c2c6500d942d82206c621008015c800400608996136e4d6cb5e8086⟩,
⟨2161,0x358f9d012583e01520a004c824410e0800388184092040,32,0x254c1ee03ed889c125056ac6c3959e146020743fc07d21a6c21c40608cb9162632dc0400e3f132c26dc9ad96bd10363108a6a16cb16163650b608086⟩,
⟨5843,0x6df3645ac7ce8092c10007903881a80c20580248104060005,21,0x7f1101620a4aa3159f146856b8ad607cf1be233440428d24197226dc62116c1161632805720a86⟩,
⟨2161,0x1ac7ce8092c1f00a9050026412208704001c40c2049,21,0xc9f0f3c1fe03e916d310e23650a6794d42d820040b6580801c7e26584db935b2d7a206c6210086⟩,
⟨5845,0x37ad9d0125883441217e07c03181520a004c824410e08003c01c40d8061024810005a00c,45,0x8f8035817cc30384bb1b7221849ca0e620b9a25f444c16d21b6a1bbc3f3830d062a04b03dd801300205af45720080225a366091388dc1b0e53606ca00860e3a1e44515135b1c7e32dc5898cb92d485ae4b5f0871⟩,
⟨2152,0x6f5b753b4cd9008242fc0da06082e81600a9050026c13209104382000e206c03401980c205a024810006e02f,14,0x47a87ed0ff22f3c6dc8c9502fa04c44340cd319e632e40081227⟩,
⟨2152,0xce8092c1f00a9050026412208704001e00e206c0340184092040,59,0x69c303835c13b21fb46dc8a5b19b22b0036b8aae15823368434079b2daa2b080c200792aaa53b4ade95a12b3c5674ace15a2104c004c0080ae422bc020021309b7103636606918c2d188451b869b88dc1b0e53606ca00860e3a1e44515135b1c7e32dc5898cb92d485ae4b5f0871⟩,
⟨5845,0x358da3e05c02a41480a004d824411008703881b407402e,7,0x3d6c3f387dc0e3a5ae4b5f0791⟩,
⟨2152,0x67404960f8054828013209104382000f00710340184092040,61,0x9fd0fda36e45590ac11512296c0c200792aaa5678ad1082902f61b283fb0b4719b2334c41b08690f721ee03fd07bb2daa34f8434053a00202b908af0080136e206c89696b41b30489c6918c2d188451b869b88dc1b0e53606ca00860e3a1e44515135b1c7e32dc5898cb92d485ae4b5f0871⟩,
⟨2152,0x33a024b07c02a4140099048821c1000780388184092040,14,0x6698aff160221a06918c2d19720218a370c421a6e5ae4b5f0871⟩,
⟨2557,0x69b049617807c03041600a9050026411008704001e40d006102d0160092040,10,0x45989fc1b002374606881c19722c4c65b8d37⟩,
⟨2651,0x1bd6dd4eb1b47c0da05d02a414009b04c824410e071036810007402d,21,0x115f237857b47958e62140657706da8b470dde1f9c3ee07d30f981eec71f871d0f2228a8b5c96be⟩,
⟨5846,0x6b1b3a024b10285c01820a9050026412208704001c40d0066028011c06002c,24,0x197a20786038b47037c20d890987f40f701e6c0098010136e34dc38e87912d685a90b5c96be2a9a20a469f0826⟩,
⟨2152,0x19d012583e01520a004c824410e0800388184092040,36,0x244e5b20b6a8a5b0f765b580c208262aac567cad615a92b5e27f46500b0b10d028a80080ae422bc020071f946e136e4d6c40d8c42010c44b4b52071d2d725af84388791⟩,
⟨1515,0x1b20ce8092c2e208003401840b00500248104060005,18,0x1848abd0b2619402f5818400f25518ac395552a1c5684ad0159e2b3a32dc543066d⟩,
⟨1515,0xdd4ed33641ac6ce8092c1700a9050024411008704001c40d006102c0124082030,27,0x4ac46da954710d2056840587b819a61fc43dd87f62daa20a441305eb00202b908af09b70e3a1e44b5a16a42d725af85431227⟩,
⟨1515,0x6ea7699b20d6367404960b8054828012208804382000e206102c0124082030,4,0x19a62bfc58085eb⟩,
⟨1515,0x3755ac6ce8092c1f00b8054828012208804382000f00710308124082030,12,0xbd6348c6cc0c2d1b2832e4a37081b188434dcb5c96be⟩,
⟨1515,0xce8092c1f00a9050026412208704001c40c2049,25,0xcbd12b825e8ad595432a8218b04bf8ca0161617ac33688681a6e5ae4b5f0871225a004057200801c7e206c6210086⟩,
⟨2152,0x1b4c10681a00b005002480c0052005,8,0x19a61b5c0a78184024a5554a94812b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2102,0xd6367404960c1052028013209104381c40da065,11,0x20d83dc0b470f9e2d6cb5a109e2d485ae4b5f0d3e⟩,
⟨2153,0x37559d012583e01d40a8050026412208704001e00e20580280124080030,28,0x2a58556009281840db22b00669883610522098acf08680256348c515076e0e5234dcb5c96be244e5b046168d94002051b8621135b⟩,
⟨2161,0x6df358fa6e07502a00d406802d01600a004901d00b8058005,3,0x1600ab86e1⟩,
⟨2557,0xd646a6f3a024b07703a81ce0e006082e01600ae05002441100870270130080018,24,0x236e4de48b8144a143228685bf96271f985978b2384d22bc0577079990a61e36398c5c30b451ca04578a37135b⟩,
⟨5845,0x6803281600a004901800a404c005,5,0x152c2ab004940a78131⟩,
⟨2557,0x3591a40ce8092c1d40e707003041700a8050024411008703881bc0d006502c014009804902000c005e018,10,0x4fe96b90e361ca4b6a87f40d98350c00807fa⟩,
⟨2557,0x1ba9ce8092c1ce0c1054028013209104382000f207103501940c2058026012408002f,37,0x9f713de1c6c37a814f1038561caaa95ab1b6a5680acf15a2105227f4899053a1aa832e4b6196cb1626457865b8e3f28dc31084cb09b726b65af4043015a002002005858ae4⟩,
⟨133,0xd63e7404960a8050026412208704001e40e206a0308160092040,32,0x2a58556013c814f00b01ca0b5a0a3013fa21c43e78b5b19e233440428d2419725af44db8c42161632800400ae400205b04a6794d42d96357c6b70086⟩,
⟨2557,0x1a6e05402000f20710358124060005,8,0x4c81d7402c012b0e1234a06938b0b⟩,
⟨133,0xce8092c1f00a004c824410e0800388184092040,29,0xcbd12f4053cad615572a5454aca9382650eba016009587292d725af804289fd19402c2c4348cb900205af457200801036310804305eb⟩,
⟨2153,0x6eab3a024b07c03a815008003c01600a004902080c0040005,15,0x550c31608680eb8348c3b707291a6e5ae4b5f16c1185a3650a370c42⟩,
⟨5843,0x3755ac7ce8092c10007903881a80c20580248104060005,4,0x2da6533ca6a16cb⟩,
⟨133,0x67404960f8050026412208704001c40c2049,22,0xa951544029a18b039496b92d7c5b4c4fe897f10d219b404285eb19720040b5e8ae40100206c6210086⟩,
⟨1515,0x67404960f8054828013209104381c40c2049,66,0x6d693622386461881b944a0516457cb2c95ed2bf24f28a4d92971e8a5890b11920219b23be875991dd14244bf441b0d3e1eba38ac7150a002da42c4c5720cb7193632746cc12271a4634dc6168c4222645834b2a0e1d1bd857a4506915e213c5a9065c8dbf28dc28a8b5c96be2d82365064d008614b402149ad8e3f⟩,
⟨2153,0x6c03401940b005002480c0052005,10,0x13289862a581a58aac1554029e05f40958058⟩,
⟨2152,0x1b4c03881b00b005002480c0052005,13,0x152c2ab004940c206d91580334c4348825025656784340768⟩,
⟨2153,0x1ba9d36066032210006d02e81600a004d826412208703e01a00b00500248100060029,13,0xdb526d00b3850d08dd2c4e27e0af00062002038fc8990a2a⟩,
⟨133,0x33a024b07c028013209104381c40c2049,50,0xaab952b051004940bd86c1168e1f70799886919a620d8434076800b004ac39485eb1bd857a4506909e1a4628a8b520d372d725af891396c11b3030b46ca0c9a14b4326c6df8085103632e4008008615c845780400e3f28dc26dc621135b⟩,
⟨1515,0x1b21d36092c1f20da05d02c01520a004c822010e08003881b00ca06102d0160092040,35,0x315c5d30a13157a5348a680bc71b6a2bf864a815a02fa04c46720cb714545b20ad1159c2b3a561cad001842aaa5678413008000202b903a10d251a6e32e4b680086⟩,
⟨2152,0x1b50d7a668849620507c83a81b40b0054828013208804381a80cc064,11,0x2f5476d84d61c5e3b406038bf019a032f429d1133⟩,
⟨1515,0x33a024b054828013209104382000e206c0308160092040,50,0x18f0b4702f82e9c7318bc716342e205590aae19fc21a02f5818400f25554ab0955a2b3c5674ace08260a74004057200802d5630c4621113315f628a83a10d251a6e5b40b5c96be03565b2c65c808528dc38fc0608996136e4d6cb5e8086⟩,
⟨2102,0xd6367404960c1054828013209104381c40da065,8,0x24261ee041b07cf2d685a90b5c96be⟩,
⟨2152,0x1baad90ebd34d99a212583e41e40ea06d02e81600a90500264110087,10,0x5ea8edb09ac38bc6038bf01da02bf829d1133⟩,
⟨2153,0x1ba9d6368f81b40ba0548280136099048821c0e206f03681a00ce058028012408003a,9,0xa5b2ab21e6c0c207f615800040b5c96be⟩,
⟨1515,0x19d012582a4140099048821c1000710308160092040,45,0xb5d1b6a2d1c566828b255e1ee052d95a2105221a46680868106c34f82f587422d905ad06928a2a15f65a9069b96b92d7c06ac0608cb92da02b908af00801c7e5aac618946e2d9631084cb09b726b65af40430085⟩,
⟨2153,0x6c8b58f9d012583e41d40a90500264122087,11,0x3f10af3908e211e38840d58e501c7e5aaca37135b⟩,
⟨1587,0xd3605c41e60e006002000c20580280104060020,8,0xc665518ac3950e2b425680ace959c⟩,
⟨2579,0x1ac612583e81520a004c824410e07103781b40ca03a,22,0x7098c962620398c5a40b881712484c3fa07b80f362d1c3e78b5b1c7e1c743c896b42d485ae4b5f0d3e⟩,
⟨1515,0xce8092c1520a004c824410e08003881840b0049,45,0x13101d8a2d20aef07cc17121f7064f8b970fec33405098829104c18cc3368a860bd62b9065b8080136e5a903a10d251a6e5b40a69086815f61c74b5c96be10d21e440428c312d9631089ad946e2d5638fc0430cb9⟩,
⟨1587,0xce8092c1f20c8054828013209104382040e2061,54,0x812929f159a36b4a3c8ba317444f247928f332ca05780b4c96272c48588c8ee8a08192638ac6f6160d2bd228789880a2a1400327452d0c9b1b7e355065b91332d485b20a6894d210d02bec38e96b92d7c21a43c88c312d9631089ad946e2d5638fc0430cb9⟩,
⟨1515,0x33a024b054828013209104381c40c2049,25,0xbd515da2ba82f5863328a651144340afb0e3a5ae4b5f08690f2232e45898e3f2d564d6c618946e2d9602186210085⟩,
⟨362,0x37adac7d4de74049617e0b005302900c1058028013209104382000e20680308160092040,38,0xb50afd02b427b46da8db914324e484fc8dfb143c32e400816c315c84578040135b2266357c6b715e92bda579cae895f42bd0577caf516272bd6388404296ab2d96021871f946e⟩,
⟨362,0x1ac7d4de7404960b0050026412208704001c40d80680308160092040,29,0x5800981ca069216b41a6c28c00b515872aaa5584ade95a02b3c5674ace15a2104c32e400816bd15c8020062105eb299e5350b658086⟩,
⟨1587,0x6eab58e0ea05401c40d2049,5,0x7090ed02c286aa16bd⟩,
⟨2056,0x1bd7da76b23537a6e0c802c01500a0048822010e08003881a00b40580280124074030,3,0x2020ad11559⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2579,0x3753b7cd646b1f537a6ece8092c44822110e86401f20ea06082c01500a0048822010e08003881b40d00580280124080030,29,0xfff1f723f1080487fa1c063ccc4388b4519ae1f4c5ae815a1b6a4e486fd8a1e1ca00040a37135b2d82574469f08081a48349c62109b7⟩,
⟨362,0x6b1f5379d012582c0140099048821c1000710308160092040,47,0x6e84148156024a5680aa3152c2a42555caac15530098016009587282d6828c05098d241a4e05a800980102d7a5b0c57200801884533ca6a0d5f1adc579caf415e92bbe57a871080852d565b2c71f946e0c6617ac0430cb9⟩,
⟨342,0xdbe6b1f4dd9d0125830015008003881a00c20580248100060005,23,0x6e84148156024a5680aa3152c2a42555caac15530098016009587281a485ad069b0a301972004c5720c42⟩,
⟨342,0x1ac7ce8092c140099048821c1000710308160092040,52,0x10523354ad0015a2aae554c6da8db90098050c02c0d240e5234dc9c916b9143c05a84fc8fac02ac394000816bd15c845780400c4226b644cca6794d41abe35b8af395e92ba257a0aef95ea2c4e57ac71080852d565b2c71f946e0c6617ac0430cb9⟩,
⟨362,0x1b7cd63e9b01d40a803881a00b40580280124082005,8,0x2aae0130a958058029a34903948d37⟩,
⟨2579,0xd916a6f3a024b0cf05c4140099048821c1000610280124082030,5,0x80e2a8c561cad095a0⟩,
⟨2651,0x1b7cd646b1f537a6e10e86401d40ba054028012208804381c40de06d03501a00ca05a02c014009203a,14,0x79310a61cc640505c30fc40fe81fe84388b450f9e2d6c7280010⟩,
⟨2062,0xd916a6f3a024b0cf0524140099048821c1000610280124082030,5,0x80e2b0c5518aab1558⟩,
⟨342,0xd63e7404960a004c824410e08003881840b0049,38,0x6688ac014b634900c2081d101c20a44130a132d7205a80ab06332bbe57e4af515e71c42533ca6a16c119720040b5e96c32d96021857200801c7e5aaca3709b718844d6c04285eb⟩,
⟨2062,0xd3601c40de06d03281600a004901d00c0052005,5,0x6cc0f365b543e78768⟩,
⟨2579,0xe406f03501a00cc06402480c0052005,11,0x1d4c0dd0265024a5488a938cbe197a004c0958058⟩,
⟨2651,0x35e99a212586601f20a004c822010e073,4,0x1acc3b6c26b053a⟩,
⟨2811,0xdeb6eab58d9a212583e41d40da05d028013209104381c40de06d03301900b404902000e8060029,33,0x7f91b721f704fc96272bbe5744af495eb2bd457a0af38a5b142630ac6918cd019a600408af0e3f18625b2c8998d251a6e5b403b4109e14545a90b5c96be⟩,
⟨2062,0xdeb6eab58d9a212583e41d40da05d028013209104381c40de06d02d01600a004902000e8060029,13,0x15572a5606100928ac00db22bec40716b92d7c04ac0080768⟩,
⟨2811,0x1af4d1f668849617107c828013209104381a80d00580280124060029,30,0x7319411038857a85950eaf14b6358c46e08de197a05ec56107530dae1b78144814f0308099409295552a525678ace00131c7e04ac02c0010⟩,
⟨342,0x67404960a004c824410e08003881840b0049,32,0x2a8618b0a94875c029a19b44070829104c2bec0a187680e525a9069b96b92d7c055865c801015c80200b5589b726b630c4a3716cb010c310804285eb⟩,
⟨2062,0x6642000f907503681820ba0500244114040,4,0x143c3eb0af395e9⟩,
⟨2811,0x6eab58f9a212584001f20ea06d02e81500a004c824410e07e03e01a00b40580280124080030,32,0x11b84cb03a98e1004ca5374a960db91b6a5560aac804c00b004ac3940d242d6834d8518080e1c4245246af94cf29a835b872800102d7a5b2c8af0e3f⟩,
⟨1238,0xd36668849610007c83c01d40da06402e81500a004c824410e040,11,0x284476d84d6101c427851516a40a74394071f9133⟩,
⟨342,0x33a024b050026412208703881840b0049,22,0x57d86332d7c5ae426b0c9d14b4326c6df81561aa832e40430b1315c80200b55946e18844d6c04285eb⟩,
⟨2577,0x37520fc04001c40d806802d01580a805001800a4048008,14,0x4be89c204ca358c6b095292b6e2f1c6da959e2b3a5670ad10826⟩,
⟨2577,0x3753ac6ce8092c1f20ea06c03201500a004c824410e08003881a00ac0540280100060008,40,0x13ba2f1cade959c10521fe46dc825b0fb828444f68a191bf6589cae895eb2bd0579c2690e1d213c4e489c98a2a09ac14e86aa0e3f2d5651b84db8c4226b644ccb52012b0e525ae4b5f0010⟩,
⟨2577,0x33a024b050026412208704001c40c2049,29,0x15430c5854a43ae014d0cda284465c8b1315c802000428c282d902f3c5768aea00b000403b407292d725af8579815618845b2c04305eb⟩,
⟨133,0x19d0125828013209104381c40c2049,19,0x135852d0dbf14225ae4b5f0af302ac17ac042935b188451b8b558d5419725b2c0430b13⟩,
⟨342,0x6ea769dac8d3767444960f807903a81c00da05d02a4140099048821c10007903881b40d00580280124080030,34,0x7318162170c2b085cc8db9030820a48f00df02aac567c6da95ac2b5e247046c0d871626457871f9132212428bc0ad0b4516b6334465000102d825af8b5c96b2⟩,
⟨952,0x34dd9d112583e01e40ea07003201820bb05802a4140099044021c098010,10,0x9880e111d900ee08ba11d7255c4b2c8af1132⟩,
⟨342,0x1ba9da76b234dd9d112583e01e40ea07002a4140099048821c10007903881b40d00580280124080030,31,0x20a43fa159f171256b05a4079a123846004da88d8262005586c383b80f9e2d6cb578b1322bc109871f9092145e334465000102d825af8b5c96b2⟩,
⟨342,0x37559d112583e01d40e0054828013209104382000e20580280124080030,26,0xacf0697104c0558672817d026233446500d9400205b0cb608d5f1adc2c286aa0d24299e5350b5f16b92d645b2c69a96bd⟩,
⟨952,0x6c8b4dd9d107c83a81b40ba05802a414009b04c822010e040,7,0x27ec8a494d42d7c5ae4b590a2f⟩,
⟨391,0x3753b4ed916a6c4420fe07e03801780b0056829012208003881b00d006102d016009203e01b80c005e005,6,0x6dc87f92b44061c4130ae4⟩,
⟨1515,0x1b4ed646a6c4420f407403501900bc05c02c015a0a904882280e206d,13,0xcd71f7a2d6c9cd0b4520283ffc69f16c12d7c58b87dc1213⟩,
⟨342,0x12582a4140099048821c1000710308160092040,67,0x61c62005eb0f5051887600e17235c27b49c98a1914345898b0e960e2c18582c7af9213254c1eb83cd07b70dda5ad44cb0a14136a46a08e89441077033b494a0d9b02ac42483c88e5000205abcb618b1315c8457865b80801c7e5b046af8d6e1614355069214cf29a85af8b5c96b22d9634d465c9132145e0214b5e8086⟩,
⟨391,0xda76c8410007903881a00b005002480c0052005,9,0x15ae2a5825701328cd10eba32800958058⟩,
⟨952,0xda76b1c49617104001a00c20580280124010005,8,0xaf60130ac395552b4056782a80cb7⟩,
⟨2577,0x5240de06802480c0052005,11,0x1d4c0dd0265024a54b0a9095582aa6004c0958058⟩,
⟨2811,0xda76b1c49608003881a00c205802480c0052005,10,0x6688ac0029e061050888290770016057216c1⟩,
⟨2813,0xfd07603341600ad0548298132091,6,0x7ff960c202841ec9589213⟩,
⟨354,0x6d3b591a6ece883f41b40c605d02c01580a9050026c13209104381c40da065,5,0xe62252c0588b5c96b2⟩,
⟨2983,0x12588142800bb04001c40de06a033013008e04101c00c0058005,21,0x47f11bc226025a8abe169020040df0b890d981fc43fa02d322ea26d0009806222bc2a18a9a154d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨315,0x92c1f00a004c824410e08003881840b0049,65,0x9b502c426585d396b50f6e2bf45a2813b10522b083e78b5b1a7c5518ac394f62b3e06106da86962b5c56b4ad615aa2b5256bc77e0ce5147605680be813112b833c4668897f19403650b5796c315c84578b608d5f1adc05583938afb1a48533ca6a16cb161434d465c8d542d7c5ae4b59008000205af40430085⟩,
⟨354,0x34dd9d105d02c4152091,3,0x4a58847108f⟩,
⟨2983,0xd916b1c1f20ea07403681600a90500264110087,6,0x7a88e2f22923b40a6a112d⟩,
⟨1515,0x369dac8d3767fb3a224b0b803e81d00de06a03281900b0054828013209104382000e206802800e806002c,16,0xbd6385c70993100f5a20a44130e502d725ac8b060f5f24261edc71f912d⟩,
⟨1515,0x92c1740a004c824410e08003881840b0049,56,0x1b724cb03f807a811b018c830d95462b4256882f5879a0dda5ad44cb117d230045e82b689b5235051045d381622d5e5b0c5898ae40aa0457871f8d5f1adc2a180ab129402765b043938afb1a48533ca6a16cb161434d465c8d542d7c5ae4b59008000205af40430085⟩,
⟨315,0x4960a004c824410e08003881840b0049,52,0x37c2af455c8ac00ca020a40c215872b3e5554aa695452a88550caa0861b0cd622d05d3914922e445d09ab85eb252804ec54301560e4e2bec009801015c8457865b80801c7e5b045850d541a48533ca6a16be2d725ac8b658d35010a5af40430cb9⟩,
⟨342,0xd3767443320f907903a81740b80548244110087,4,0x1c5e0588b0715ea⟩,
⟨1515,0x6ea74dd9d107e02000e206d03401940a004901d00c0052005,7,0x96c3cd0db50f9e05680958058⟩,
⟨1960,0xda769bb3a217007f03f010007203881a00a004901d00c0052005,16,0x1b7233e80d18cd10bd620a441300131a6a5b046af96be2d725ac80958058⟩,
⟨1965,0x4960a004c824410e0800388184092040,60,0x720194ca8f95872b401ea09c909f91f582038517853a1ca000405720080084c35b85850d541a48533c69a85c60ae215ac2a815e72bd25744af415df2bd4589caf5872702ac387c706915e185031008998c3f15e65abc6ca0af802765b04a6a16be2d725ac8b658e3f19725af40430085⟩,
⟨3115,0x69bb3a21480a301c40de06d03401940ac05002480e8010005,8,0xfe806f83cd02850f9e05f466d0013⟩,
⟨315,0x24b050026412208704001c40c2049,74,0x2230891262023785ed880116541f4c3e3017b01b81e681428b890fec2b005cb8cd1185620a4413159e2a86555caa6952a2a5254aca9415270eb8053454307ad00b004ac39381561c3e3834899857f0ae230fc6200d9415e62be05768aea185004ec00816af15c815408af00801c7e5b045850d541a48533ca6a16be2d725ac8b658d35010a5af40430cb9⟩,
⟨1965,0xdd5674449610007502a4140099048821c0f0040,31,0x286c3d716260dda58384cb0e18136a46a00ab0ba719da424869007912d5e38fc69a96b42d6235b8a6a16cb1b285b04b5f16b92d6444c851796bd⟩,
⟨2062,0x3645ac708003e41d40da06082e814009b04c824410e040,8,0x1c3e383440711491ca038fca6a1132⟩,
⟨2542,0x1ba9da76c8b58fa6e12584001f20ea06082e8140099048821c0fc07c03881a00b00500248100060029,24,0x1a7c477c4f714dd104a5680a960db91b6a2844aab95582ab22658026117c136a310040716af22bc44c802c0010⟩,
⟨3219,0x6c8b58e24b08003e41820bb0500264110087,9,0xe1f2bd258a0b12914923c64d5ca6a1132⟩,
⟨133,0x125828013209104381c40c2049,36,0x15e631004f7080e19261c9c3d68d94145e327464d0a5a193636fc09d8d241614357ca6794d41adc5b04b5f16b91a6a5ac80428e3f1aa832e4b5e96cb010c2b908af0080⟩,
⟨315,0x1b4ed63e74049609004001c40d006102c0124060005,12,0x238555440e804c07702b90621005307d00f04b5496ab⟩,
⟨315,0x1b7cd63e74049609004001c40d006102c0124060005,12,0x17c53dcaaa95a02b3c2074692013b19720f04b5496ab⟩,
⟨315,0x6eab58f9d012582401000710308124060005,15,0x564a7b95872b402074585013b15e6533ca6a0d5419725b2c5720c42⟩,
⟨1965,0xb8052028c08003881a00be0580280124060005,7,0x6f855c8abd158020a40c20013⟩,
⟨2542,0x67404960a9050026410e08003881a40c2049,48,0x11803abc4f109ed11b8202c30e098c24c4296c4340c2d1ae2348c65f8cd019a62bfc5858b011a2a26dc9ad8c3118845b2ca3716a40238349469b8cb92da05514a7b811d2d725af809d8086002002001f403c12d525aac0428e45⟩,
⟨3231,0x2e01600a405181c008003881a00c205802480c0040005,3,0x1eb43280ae4⟩,
⟨2542,0x33a024b054828013208704001c40c2049,53,0x8c01d5e27884f688dc101618704c61262251e21a0af38d6a14b62f3c5e3881b15da2ba864f89ee1c8a32e465b89b726b630c462116cb28dc5a90a79954f2aaa047069b95452b4053dcac314f6023a5ae4b5f013b010c004004003e807825aa4b558085⟩,
⟨2542,0x19d0125828013208704001c40c2049,30,0x3a981ba105202bc12c076802561ca44f715a02a4654a4a7b811c023a34dcb5c96be0276004c0430ae40100014c00803e807825aa4b558085⟩,
⟨2651,0x6eab58f9a212584001d40da05d02a414009904381f80f8078,19,0x53746d6933f26744a3cb4615e71c1a38848a48d941abe53506b716c12d9645788968e45⟩,
⟨3309,0x6eab3a024b08002a4140099048021c0fc07c03c01a00c20580280124080030,37,0xd6a10d036505e50bcf009205f04c802892b605554931131029ec53cc08e0a2a1400047469b96b92d7c296c7228cb9136e4d6c6188c422d9651b8029801007d00f04b5496ab⟩,
⟨3617,0x1b7cd63e74049609003501a00c20580280124060005,11,0x130aaa8d24023832e4621005307d00f04b5496ab⟩,
⟨4575,0x674049617103881a00c205802480c0022005,5,0xbe29ee5554ad0159e⟩,
⟨3617,0x1baad63e74049609003501a00c20580280124060005,4,0x1c42533ca6a16cb⟩,
⟨3309,0x33a024b050026410e07103401840b0049,45,0x7b20f7620940dc01ba0ea61b5c05782580e525ae4b5f0e212b2205f409714f401980a240c200be2aaa548ca94811c106a477c6768013010c2b90040005300200fa01e096a92d5602146df8c9b14b4326864e89ee⟩,
⟨3617,0xd3666882000f907503601820ba0548280132087,3,0x498870d0e45⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3309,0x19d0125828013208703881a00c2049,48,0x144a22d498e932c11b81d4c057812b0e5238849b40db91b6a54a4a7c811c14540474b520d372d725b2089996be179e206c5798aed15d430a06768cb900205b2c043008018844d6c1f403c12d525aac0428dbf1936296864e89ee⟩,
⟨2651,0x1baad63e68849610007503681740a004c821c0fc07c03c01c40d2049,2,0x3198a5b⟩,
⟨2542,0xce8092c14009904381c40c2049,31,0x1d086168e450df2348c6928729145434dcb5c96be14b6334c3b40aff160233b464e8c9a14b4326c6df89ee26b631084db946e2d5632e4b680086⟩,
⟨2651,0x12583e01740a004c821c1000710308160092040,75,0x1fe83d0060c25345aa41cf839007822d142b10c9f01941eb43e78b5b1a7c4da0a8f95872aac567c34b154d1b6a56b4ad615aa2b5256bc48e08d81b0e4984517853a2d865ab0b578b130aa032dc0428d5f1adc44b4722813102fa05686728cd11df833c46500d9415c85b043938afb1a48533ca6a16cb161434d465c8d542d7c5ae4b59008000205af404309ee⟩,
⟨2651,0x92c1f00ba050026410e08003881840b0049,36,0x193e561cacf954d2b5a56b0ad48a3b148a19a852d8ce519a232806ca00102d5e2b9065b8080010a5b045850d541a48533ca6a16be2d725ac8b658d3513dc5af40430cb9⟩,
⟨3309,0x92c1740a004c821c1000710308160092040,47,0x1fd80ab8cd10fa605686da95591052209802603b800a60f0450a09b528d831005d39261145e5abc57200851abe35b8722929414b65b043938afb1a48533ca6a16cb161434d465c8d542d7c5ae4b59008000205af404309ee⟩,
⟨3617,0xda769bb3a224b0a403e41e40ba054828013209004381c40de06d03401600a0049,26,0x90987b71ebc5ad4768099628d826d81e080ca1df81f3c0be8cf119a22b000c200102d5e44b472292942d825af8b5c96b2⟩,
⟨2651,0x92c2e00ba050026410e08003881840b0049,44,0xb9e278c2b487f10ae0194030d86322b0c5518a9d95562ab0554c7108829104c2b902a80cb70e4e2bec69214cf29a85b2c5850d3519723550b5f16b92d64020000809ee14b62a183350ced2d5e5af40430085⟩,
⟨2651,0x4960ba050026410e08003881840b0049,41,0x5c10aa22f342b80569157a18c8328064f0af60610aa315872aaa541cad095a02b3c567052d866a150c33b400816cb2d5e2b902a80cb70100021458516be2d725ac869a89ee2d7a021865c8d54⟩,
⟨2651,0x24b050026410e08003881840b0049,40,0x6ea177c328007e02ba5618a7c15562ab001301f300530782160c61f919626b4296c00816af15c815408af0cb7010002145850d541a48533ca6a16be2d725ac8b658d3513dc5af40430cb9⟩,
⟨2983,0x1baace8892c1d40ba054828013209004381f00f006802c0140092040,28,0x9855640298db507822850a360c40174e49846900e4500205abc6af8d6e1a48533ca6a16cb1a6a28bcb5e8d942d825af8b5c96b2⟩,
⟨3309,0x6d3b58f9ba125852012007c03881a00b005002480c0052005,33,0x7bb0f6406a441282092b3c53dcac894ed2a5254aca941527024a2ab836b8ac0078205ec668856b18820a240a7804c030801e4009855022bc5b040958058⟩,
⟨3309,0x1ba9da769bb3a224b08003e41820a004c824010e07e03e01c40d00580280124060029,22,0x45a91e426584c7446c075304ca4da0a960db91b6a5560aac8ced00b004ac00816af2d7c5ae4b591132⟩,
⟨2651,0x125828013208703881840b0049,33,0xc93174e39143938ced1b2828bc64e8c9a14b4326c6df8a5b15c8020004296c11abe35b85850d541a48533ca6a16be2d725ac8b658d3513dc5af40430cb9⟩,
⟨2983,0x1a6ece8892c12008003881a00c205b02480c0040005,16,0xdc1e6810c021f29ec567cac3065315c815c42a8115e00a60f0462096af⟩,
⟨2555,0xd3767441f20f207503681b00c105d02a414009b04c822010e040,2,0x93089fb⟩,
⟨2555,0x34dd9d107c83c81d40da06c02e81520a004d826410e040,3,0x27ec7228a2f⟩,
⟨3309,0x1b4ed3767442e010107c830410007203881a00a004901d00c0052005,3,0x1ea09c91393⟩,
⟨3617,0x1b4ed37674446017007f03e41b40c105d02000f407203881a00a004901d00c0052005,10,0x9b3136829ba36803d416922d3034f84130ced⟩,
⟨4575,0x1fc0fc07002000ff07e83e41d80d806082e0140040,6,0x9be8a2526cc4e1c9b414dd⟩,
⟨1515,0x1b4ed3767444601c00b803e41b40d805d02e014008003d01c80e2068028012408003a01800a4010005,24,0xf341f4c3fb0db519a2068c2f591df1c4233b469f0829104c004c69a96c11abe5af8b5c96b2145e04acb461698⟩,
⟨4579,0xda769bb3a20f907903601740a004d826411008704001c80e206802d814009204001800a4036008,49,0x9d913da36e46c00a2511944e1c9b413921d5e36d40dd08d80aec1d4c4c3097d0dbc099412c15292b6e56f4a90959e2b3a5670ad105eb2c4e585caf595e71c3e5a3070680131abe5af8b5c96b2188015f42b8857f226628bc0958010⟩,
⟨5842,0x369da6ece885c01fa0f907903a81b40d805d02c014009b04c821c10007a03901c40d00500248100074030,19,0x51507108edc270e58a0b1196892bd2286c50696b42d6244cc676872713f600409b40a2f⟩,
⟨3617,0x1b4ed3767442e00fe07c83681780ba05c02c414008003d01c80e2068028012408003a01800a4010005,18,0x6dc87f904b61f909620a252c503884b588d5f2d7c5ae4b590996025620a46768a2f⟩,
⟨5843,0xd916b1f37419808003fc1f20f406d0360140099044821c03c01c,14,0x8781687239c4d082ef94540b5050d48678edb1d3c44cc7220e4b⟩,
⟨1515,0xda769bb3a21990b803e41b40d805d02e014008003d01c80e2068028012408003a01800a4010005,4,0xbd6589caf615eb⟩,
⟨1515,0xda76c8b4dd9d10b803e41d40da06c02e814009b04c822410e08003d01c80e2068028012408003a0180078038008,19,0x5b4871087a82da6436886f0e9e0bd633b400816af226628bc39389fb29a85af8b5c96b2⟩,
⟨1960,0x34dda3f08003e41e80f207503681820bc05d02dc1600a004d826410e040,8,0x1db844c0b1196892bd2286c5069133⟩,
⟨2206,0x37adba9d916b1f3741980bf04001f20f406d03601820b7050026411208704001e80dc05e02000d803c01c,10,0x4f6889e13b44c906dc94352da63b6c74f1133⟩,
⟨1515,0x125828013208704001c40c2049,87,0x4ab49b30a151b402328b1396942d1a585caf595e82bce22783d4136829ba4e486da81ba11b015d83a9898612fa099412c15292b6e56f4a90959e2b3a5670ad105eb1c8e39108f1812b0e4e27ec51783e0174e004c57200802d685ac46af8d6e1614355069214cf29a832e46140c40187e17182be85710afe15ac2a8115e22662fdc5768af81a6a014c1e08c4115e6296cb5f16b92d6427b8b6596af2d7a02180428010⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1960,0x1a6ece887f03f41f80e004001fa0f906d03601740b805882800f4040,8,0x1b40477c9b312ad142a4da0a6e8a2f⟩,
⟨2206,0x37afa6ece8e5d812007103401400740300148080010005,10,0x3cd037a00dc096003e82182a5a53e41e0812b⟩,
⟨2581,0xd916b1c2000ff07e83e41d40da06c02f01740a004d8264110087,18,0x8949224286a522c97d95eb2bce4ce8a2a14aa2658387cb460e101c1a535089994dd⟩,
⟨128,0x92c14009904381c40c2049,63,0x1ea050f16272d165a50b4695e92bd657a0af396d3142a4da0a6e8db91b6a227839389fb145e19f064e8a5a193636fc2f58053078244cc2b5857f0ae231042e30c3f18802fdc5798af815da30a052d8b0a1abe53506b716be2d7234d4b5909ee010a02008af05501aa832e400816cb2d5e5af40430ae4⟩,
⟨133,0x1b22d63e9bb3a024a0a404702000e106d02e81600a004e826412208703401840a004901d80d8050020,27,0x234480891bc1c2417582f0860f0bc6577c8ed15ea2bce3eb87d904d4228e14e865c8e5022645aaca6a0e3f11bc433c8cc1385⟩,
⟨1507,0x22c04701b006002e006,2,0x25a81b0⟩,
⟨133,0x6b1f3a00ba050026410e07903881a80d006102d0160092031,62,0xafa15e8222e3d148b18eae0bc206a82f18085233016a017b018400f25558a8714fa29da545042315ac2b5456a444b888f0ade11986f88e0c14683490693053a1972004c00816bd15c82968b6094cf29a85b2c6af8d6e010c22003a307e90f822138425065f270a38fc1e0840914660200b5496ab⟩,
⟨133,0x358f9d005d028013208703c81c40d006102d0160092031,18,0x5e68abe17e206106068a452aaa56acacf0a36010a0040b65808615c829685198080⟩,
⟨1515,0x8003c81c80d406802c014009203a01c00b8058005,10,0x5608cc2030830344ae15532b520b601698062⟩,
⟨1551,0x6d3b64224a07001e40e206102d81600a0031,7,0x56ac488158511bc2180a418a33⟩,
⟨2542,0x674049410007903a81b40d805d02c01520a004d8264122087,22,0x8088fc40bac46f030611da22d415386fd95ef2ba45778af38e771c323b3c7281132270a5aac71f8587⟩,
⟨2612,0x33a026612506601b00a004c821c0b603e0170080034010,19,0x17840d514ed2a283ab825d950d1e94132429d0013002028cc89913851c7e0f04b5496ab⟩,
⟨2651,0xd37674049410007903841b00ba058028013609904381840b603e01700a0040010,26,0x2e591da1d5c18306fd916a2c4e577cae895ed2bd657a8af415e7146827b82c38cb922644e1471f83c12d525aac6200cb8⟩,
⟨3309,0x36439d0133026813208804382000f2068030816c0b005002080ec04001b,14,0x5258f432b563ab8ac295890b501784326855f0ace15f42be16ab⟩,
⟨3617,0x668849421d0ce06401c20d805f82e81600a004d026412208704001840b605802800f004001f,12,0x2b10544832684350b88036c2d40ca70c0a18300080e3f⟩,
⟨2612,0x358f9d005d028013208703c81c40d40680308160092031,60,0x1cb4172c65790331cc23ab82f08e2123b437ecb1395df2be85744afc95eb2bd457a0af38a3419da296c8a388461970183c2f58d241a4c32e400816bd15c8296889916c1299e5350b658d5f1adc021844007460fd21f0441f084e1094197c9c28e3f0782102451980802d525aac6200085⟩,
⟨133,0x1ac7ce802e814009904381e40e20680308160092031,42,0x8d50eb614b616a08a3938b05fe11b0430007914962914ac395552b565438ad0159e2b3a568851b0a341880021400816bd15c82968b5596c129a85b2c043088008121d183f4884e0cbe4e145198080⟩,
⟨2612,0x1b4ed916b1f3a024a08083e41e00ea06d02e8140099048821c0b0031,41,0x13bf2820070479a903b1cc43ee4aef90b72cea4348af515e82bce5250a1a895412a253707a513292648219c757931011bc520c5418a8427264e287280013002028cc89913852d82220071f9149⟩,
⟨3309,0x1a6ece809282000f907903681b00ba0580280136099048821c0c2028,23,0x172c8e20eae0c1847686fd916a2c4e577cae895ed2bd657a8af415e71c3e383489913851c3438fcb558cb9⟩,
⟨4575,0x1b22d6386601f20da0500264110087,5,0x14351d603b6c7a51149⟩,
⟨4579,0x36459d013383a81820bf05e02800b0031,4,0x12ac219c98808de⟩,
⟨5842,0x668849421d0ce06401c20d805f82e81600a004d026412208703080ec03e01b,5,0x5a8194e15643060e3f⟩,
⟨1483,0x34dd9d012508743200e106d02fc1740b00540280132091043818405001e,4,0x1d5c172c2f08e3f⟩,
⟨5843,0x1ac8d4d86401600a004b8244110087030817808203e010007c03a01a,9,0x1152a1c2d14a8a8f3308e8399025d8010⟩,
⟨5845,0x369db2112507f03f41f808003f41f20e906c02fc1780ba,8,0x26fa4d2c9b29499292852949c39385⟩,
⟨5846,0xda76c8b58f9d011088741f20ea07483681820bf05e02e816e0a004c82280b0031,13,0x10b721a43ee4a4a143529644b1c99493022648219c89916c1⟩,
⟨5847,0x37c1900c603f817e0ba05b02c014009e04e0244110087,6,0x80f12a61e4a3ccc8d716d4⟩,
⟨5848,0x6c8b58e21d0fc04001fe0f907b03a81c20da05c026412c087,10,0x8780f1c289c522ca1a94a02668453ca6a1149⟩,
⟨5846,0x6d3b58f9d006d02e814009904381c40d006102d0160092031,71,0x42dc8691224286a5250a2a14a529645b60b6b92fb2dac5b4c2d40ca72da4180430605cb170c39f070f148323c647686fd96272d16577cafa15d12c3a57acaf515e82bce477c67696b902d420fc70d0a342292355065c8e5000205af4b618ae42264533ca6a16cb11001d18427065f270a38fc1e0840914660200b5496ab1b28021404316c1⟩,
⟨5847,0x6c8b3a024a08083e41d40d905b82800b0031,5,0x86728c42a0c5199385⟩,
⟨5848,0xd3707041740b005602a014009c048822010e028,3,0x3988796871e⟩,
⟨5849,0x24a0fe07e81fc0fd07c83941740ad,3,0x4ae09a59385⟩,
⟨5848,0x6d3b58f9d012506601f20d905d028013208703881840b0031,57,0x15130c1010c021905c70be05b64b6c1694292833c4b46962426584ca47a311da0ab2178443391e30b5039c486d046e1e8a382852d11322d82357c6b70746109c212832f8e3f07821024b5496ab1d5e20fc48c94d4110023789c296bd14665b5c988148322965b2c0430cb9⟩,
⟨5847,0x369dac7ce809281f20d905d028013208703881840b0031,27,0x478c8ed0dfb2c4e577cae895eb2bd457a0af396d82dae4c40a41914b19725b2c0431132270a220071f83c1081228ccb5496ab⟩,
⟨5848,0x6d3b58f9d008082e814009904381c40d006102d0160092031,54,0x48995bd0c1036e4ac195890c9e31382f805da2bf233c4b5c95e7265205a87a508671c243abc98808de29062a0c9c91393271432e400816c315c82968a6794d42d96357c6b70880109c197c9c28e3f0782102451996a92d565b58b6b8d94010a0218b608080⟩,
⟨5850,0x6bdb591a9b0c803841ac0b0050026412e091043818408203e010007c03a01a,4,0xc1239f0b698e3f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5850,0x6ea769db21d7b6b23537a6ece8092833010007c83601ac0d405d02c0140099048821c0c203e01d80e0050020,51,0x10c42e3950e1b6a54d4a9d04891b005b548ed13421cbe589cb4496942d1a577caf015de2bba5770b6d088f2906156437a93100bc216a086b90da21bc43602370eaf1d6639907570eb5097613507a08f4a0a7428cc89913851c3438fcb558cb9⟩,
⟨5842,0x334424a10e86703200e106c02fc1740b0050026412208703080ec03e01b,2,0xb690587⟩,
⟨5843,0x6ea75379a2125066417e0b6050026412e08703881840bc03701900c403e01a,34,0x48995c1035836e47d495182a2c54682d404742da612ec65c8e5000260040b6196cb010c296844007460fd220f8427065f270a38fc1e0840914665aa4aef95ea⟩,
⟨5851,0x1f80e304001f20d806b03381900c7,4,0x28ac4f209e313b4⟩,
⟨5852,0x8741fc0c605f82e816c09e04b0244110087,7,0x70492096d4235c004c008161d⟩,
⟨5853,0x369db2110e83e41ea0f207502d80fc07803881a00b004f02480f807803801b80c805c0280100074034005,16,0xd6c2fd854401b502fa3400ad215352aa8548866b948b022452806be8013⟩,
⟨5843,0x369dac7d4de68833210007083601ac0ba05b028013208703c01c40d006102c012406201f,73,0x151406a4554c1c6818403822ab891b8cf1294a4d0899f96dd0b504b307d48dbb2db85b4cb6906090c18394000980102d8c2b90a6a0d5f1adc1fa441f084e1094197cb0295f423b4589c6fd95d12bd044c89c28b862d865b2cb6d8e7c2bbe57a8b4595eb2c5e579c589888f0dea1d1841f8e1a1c7e0f0420496a91b285b044400cb92d7a02185198080⟩,
⟨5843,0x369dac7d4de74033210006b02e816c0a004c821c0e20680308160092031,44,0x28ac492492392371bd246f073085e12da63868b0296db1cf8520c8f191da2c4e44c86fd95d12bd038fc9c296cb1972577caf503c1081228ccb5496ab11005a2caf5962f2bce5b5c0400d94010a0218b608b13⟩,
⟨5842,0x369dac7ce802e814009904381c40d006102d0160092031,76,0x2ad4545c1b28352172e2ab81c68cf103825b483049329248a17684338eaf2da65b6c5c30e7c2906478c8ed0dfb2c4e5a2caef95f42ba258bcafc95eb2bd457a0af396da2d7205a841f8e1a2db05b5ca2694412dac32e400980102d7a5b18b618b1315c844c8a6794d42d96357c6b708800e8c20f8427065f270a38fc1e0840914660200b5496ab1b28021404316c1⟩,
⟨2329,0x4940f907903a81b20b00548280132087,7,0x246498808de2906452c5199385⟩,
⟨5843,0xcd109281f20f207502e81600a90500264110087,7,0x520c988138a1c24386848c9385⟩,
⟨133,0xd63e7401740a004c821c0e20680308160092031,48,0xb963884a4191e323b437ecb1395df2be85744af595ea2bd0579c67691df14683100b6916d71a481c24b698d94010a38fc1e0865f10941d1820488801aa832e4b5e8ae414b428cc899138501005aa4b5596c1299e5350b658086⟩,
⟨1484,0xd37674049416008083f41f00f2077039c1b20c805d02c0140099048821c10006102f01600a0028,18,0x2e60e730b503c0470885b30bca4c40328148327162a1065c8a3322644e14b558e3f⟩,
⟨2612,0x19d012505802000e005e02e81600a004c824410e08003081780b0050,8,0xbc239d02f293100ca0520c5199385⟩,
⟨3617,0x8142b807c03881bc0d406602e816809804702080f4058005,10,0xdf0be50fe8167c16985ba1338004c031154d⟩,
⟨1484,0xda76b1f3a00f806c82e81600a004c824410e07103401840b0049,65,0x2d3112a1fc4222061f1c4219343340c40195a451c51a05cc1a8620a43e78b5b0f5a4da0aa315872b3e1a58abd154d1b6a0150ad715ad2b5856a8ad495af03080a244ae0a3b19ca05680be813119c033c4668818700c45af45899132270a5350b658d5f1adc328052d008515c800404bf8d94010c5b045198080⟩,
⟨1484,0x6b1f3a00f806c82e81600a004c824410e07103401840b0049,47,0x179432801a6228e0d985d28b92188006f85e68abe17e206106068a452b0e5554ad5954d29da559cad0159e2b38207458f8d280ff034902e604261972004cb5194cf29a85b2c6500d94010c5b0452d0a33010002145720010⟩,
⟨2612,0x6c841f007903281840b00500248104010005,2,0x268a3b⟩,
⟨2612,0x36f9b21cbb03e012007903881a00c20580248104060005,17,0x21800f253dcaaa95a02b3c20746920cd114680f8002983c11972328052d0ae4⟩,
⟨1484,0x1ac7ce803e01b20ba050026410e07103401840b0049,26,0xc38d240e3c27f484c90952124173051a0d9419720040b5e8ae4270a296851980802d525aacb6094cf29a85b2c0430085⟩,
⟨5842,0x19d006d82f816e0910438184082021,8,0x22c61a1473085a80bc216cc2f296ab⟩,
⟨5846,0xdd485041fc0fc04001c80e206a034018409203e01b80c003e005,7,0x56865e8db50be25504aa38ae4⟩,
⟨2056,0x369dac7cd104041f20e005802a0140099048821c0e206a03401840b405802480c004001f,34,0xaf495de1ce620202d406260b561878b6b05f22d7a5b0c52d0d5f1adc4c4047388de290638fcb5c816a299e5350b65808614662b900080cb927264e489c28080⟩,
⟨5847,0x369dac7ce804041f20d9058028013209104381c40d40680308160092030,50,0x9029494273440947808f2e21ae3ccc2eb10c41ce63828aef96892c3257a4b1515f92bf857ecafd0e610bb0178440416d228c25188a2f8a84162628cc9c296ab2d82452461e96c622863abc9881483229638fc48c94d42d9602180400cb9⟩,
⟨5842,0xce809281c00db048821c0c2021,7,0x47102f096d20bca28cc9881483⟩,
⟨5848,0x6d3b64206b,3,0x334467c8ce0⟩,
⟨5850,0xcd109281c00bf054028013209104382000c205802800c004001f,19,0x1940ac386082a8a551c2d585a81cd64c745410cb9270a239c75793100be42378a418a33⟩,
⟨5853,0x5041c008003881a00c205802480c0040005,9,0xc9f2b0e567caaa954d2a8a5510aa19541⟩,
⟨5850,0x334424a0a004001c00b0054028013209104382000c205802800c004001f,17,0x16272bd6476873989ce0b50187c2d596da0be444c89c2931011ce2378a418a33⟩,
⟨3700,0x9282000c105d02dc1600a004f8264122087,3,0x46607388e74⟩,
⟨5854,0x33a024a0a004001c00ba05802a0140099048821c10006102c0140060020,7,0x39d02f096da270a5aac9881483⟩,
⟨5847,0x1b4ed63e7402020f906c82c0140099048821c0e20680308160092030,3,0x5b5cb6c16c1⟩,
⟨5855,0x358f9d006c82e81600a004c824410e07103401840b0049,30,0x132005802561c246940d271a485b5cb6f091919725af457214cf29a8239c46f14832dba5b488a496cb010c452c2e6008514b428cc0400010⟩,
⟨5855,0x1ac7ce803641740a004c824410e07103401840b0049,30,0x64f959e2aae561caa695292a56549c0a6871b2dbe265830f16dd2da40040b5e938514b402148a496cb010c239c46f1483229617305198080⟩,
⟨5856,0x1a6e0a48500150071034018409204101b80c0022005,7,0x2c40a695a029f054b0aab9558⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5857,0xdbe6b1f2ec148075024010007103401680b005002480c0040005,9,0x15a0103a53dc6920218009801e402983c1⟩,
⟨1484,0xd63e7401b20ba050026410e07103401840b0049,41,0x6e600dc087c10c09190f225680a7c16e02aae5560b7089960c3c5b741f0005307825b7c47388de290630f48a585cc19720040b5e96c615c84e1452d0a3301005aa4b5594cf29a85b2c0430085⟩,
⟨2785,0x6b1f3a00f807002e81600a004c824410e07103401840b0049,38,0x57095872a1c5ae451d95ad2b541ca46688910030e34904fe8f4a1c243abc98808de2906355065c96bd270a533ca6a16cb0b9838fc6500d94010c5b0452d0a33010002145720010⟩,
⟨5855,0xce809281c20d805d02c0140099048821c0c2021,25,0x10111f883fe48de15e71f5c47687d904d42330433c6570cb00b50178433405b30bca14e865c8e50146644c89c296ab⟩,
⟨5858,0x668840a15c0a004001fa0f2076039c1b00c105802a4140099048821c10007c03881bc0d406602e813008e04101c00c0058020,18,0x7670c401eba3884913061f26c427b4b4a91da1df839dc7640010226438fc9b40c57⟩,
⟨5858,0x6d3b58f9a207c03841b00ba058028013209104381c40d006102c0124060020,67,0x51386d014351b54511ca34947226c4479cb4c16922cd039ec8538b452d721ca4b710c570c9a20a43e78b5b1a7c1eb49c593682a8c561cacf86962af455346da95ae2b5a56b0ad515a92b5e06104ae0a3b19ca05680be813119e23344b6c01872d864e14a6a16cb1abe35b86500a5a15c800404bf8d94010c5b045198080⟩,
⟨2785,0x358f9d007c02e81600a004c824410e07103401840b0049,38,0x4f691da0c3e4e2c9b409cb14962914aa315ab1d905684acf15a213fa207469216e22dbe2b8465c80102d7a296889913852d56533ca6a16cb010a17304bf8d94010c5b045198080⟩,
⟨2785,0x1ac7ce803e01740a004c824410e07103401840b0049,23,0x61c692071e13fa426484a909215c2365065c80102d7a2b909c28a5a14660200b6094cf29a85b2c0430085⟩,
⟨5858,0xce8092843a1d00c803c01c00c805d02c0140099048821c0c2021,26,0x9df01c1279240dc7411016238839842d405d60bc219a02d985e51972004c0080a3322644e14b558e3f1d5e4c40a4195f9⟩,
⟨2056,0xda76b1f34410107c83801600a8050026412208703881a00c205802480c004001f,21,0x6502b12181431308080be42b909c28d5f1adc021847388de29065b7452d0a3301000040b6c16c1⟩,
⟨5859,0x674049421d0e806401fc0f007503801900be05d02c0140096048822010e01e,18,0xa0785da277c07048e30e821e663cd481b8e811cc2178400980102620520cafc965e⟩,
⟨5860,0x358f9d007002e81600a004c824410e07103401840b0049,43,0x2074ad10d240c4c20202f916e315084e4cb6f16dd2dc4593caef95ea2bce3d2875788e726202378a418d5400202c4c572138514b428cca678d5f1adc02142e616d315c238fca6a16cb010c5aac0400cb9⟩,
⟨5861,0x6df358fa6ecd109282800e106c02fc1740b0054028013209104382000d406803081600a004901c00c004001f,29,0x87118801fe88b58fc4194e41d0aef95ed2bd4579c7d704d4219e1f184ce05a80c3e16ac29d0cb91ca000405199132270a38fc30609ed⟩,
⟨5862,0x3753b4ed9083f81f808003881bc0d00500278124060005,5,0x15a1b5a33445cc8b97⟩,
⟨5863,0x1ba9dbe6d3b64221d0fc04001fc0f906c03040e206e03401840bc04902080f8060005,12,0x13b23600ade8db9031c5674ace15a2102432e45720a5a⟩,
⟨5861,0x369dac7cd105001f20e106c02fc1740b0050026412208703881a00c205802480c004001f,49,0x14552daa537467896e6172e5b9c3008b861cf85a2caef96942d1a57acaf515e82bce3d2898e8eaf2d721bd439488e70eb85b9454109ed00205af4b618ae414b428cca678d5f1adc5b4c71f94d42d96021865c938a270a0200b6c16c1⟩,
⟨5862,0xda76c8b58fa6ece806602800f906c02e016c0a8050026411008704001c40d00580280124082030,10,0xaab952b0098053402c06f518801ff88ef8010⟩,
⟨5864,0x369db22d63e9bb3a014008003e41d40d806082f81600a8050026412208704001c40d00580280124082030,13,0x11da1bf6589caef95d12bd657a8af415e72dcc37d08990e3f⟩,
⟨5861,0x6d3b58f9d00a002e81600a004c824410e07103401840b0049,40,0xdea239c3ae061f0b7416a080885d62bbe3f10af515e71e9446f073a0eae0bc25b944f696e81ca05af45720a5a14660214b698e3f29a85b2c04316ab19724e289c28ae12dbe5b902e60080⟩,
⟨5860,0x369dac7ce802e81600a004c824410e07103401840b0049,54,0x73d9698214e4d809b40b451b6a2d6c0ad0cd12d72315c69f0ac00e5219344148826030805343d695872b3e5554a94954d2a8a5510aa195412a8e5b9400816c315c84e1452d0a332d82357c6b700852da62b8471f94d42d960218b558cb92dbe5b902e60080⟩,
⟨2785,0x1ac7ce802e81600a004c824410e07103401840b0049,22,0xa94814d2b3c1c2440e8d242dc85b4c65c80102d7a296851980802d56533ca6a16cb010c021471f8ae1⟩,
⟨2785,0xd63e7401740a004c824410e07103401840b0049,27,0x1ff8aa188d12a523abc0a68f4a0e3c579c84c90951f5842485708e3f1972394000816bd010c29685199132270a020004285cc⟩,
⟨2612,0x1baad63e5d81f009003881a00c20580248104060005,6,0x51a0d942d82533ca6a16cb⟩,
⟨5843,0x66884940f907903a81740b00548280132087,2,0xb698e45⟩,
⟨5856,0x1a6ecbb09281c00a804801c40d006102c0124060005,19,0x327cac315a02a9a53d8a7b94f3043001e4b7008de2dba520c5720a5a00a60f801e08a33⟩,
⟨5860,0x19a206082800e2068030816009204101800a4022005,15,0x19343d6959e2aae561caa68c572a5254aca9380b801722b9052d03e0⟩,
⟨5861,0x369db21cbb052012008003881a00b005002480c0040005,12,0x10522b00ad00cd129ee05f410c00ca030801e402983c1⟩,
⟨5861,0x358f9a206c02a0140099048021c0e20680308160092030,39,0x3fe47d7119f2330433c5a2834a02ba02ac10c14f82ab05b94b5c8d240e521c24b700cb91ca05af4b618ae414b444c8b6094cf29a85b2c043005307c05b901e096a9270a28cc0400010⟩,
⟨133,0x6b1f3a00ba050026410e07103401840b0049,28,0x2516523476e92812d0e579c7e30fc424a4495853f96d32dca28d057085cc010a32e4728001014664e1404016a92d565350b658086⟩,
⟨1484,0x6ea7645ac7ce8092846021d0e806402020f907803a81c00bc05d028012c091044021c10005b02c8124076031,20,0xc8036b46dc85ec1b00217cb718a8427244e4c5898880109c212832f93851466225c9881483⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1484,0x6c8b58f9d012503e41e00e005d028013209104382000e406102c8124076031,40,0x2a1a10d806d8c390b5039ac8ed91da0b983abc98808972906004089916ab1abe2ba8576884e1094197c51995ec2c9e589caf58dfb2bbe57a89c295d12bd032e4af391df18802bcc4400e3f⟩,
⟨1484,0x6b1f3a00ba050026410e0710308164092031,73,0x89a14b215004d395ba1b6a5444a869513086a036c2d40ca70ace18302e596d523b4296c70f0c19271417306fd96272d16577cb4a15f42ba25a34af595ea2bd0579c8ef8d241c7e1b8438483c12da6197c425084e0f821fa43a304091100355065c80102d7a29685199132270a0200b5496ab299e53506af8d6e1850365057c16c118802bccb658086⟩,
⟨2651,0xce8092843a1d00c803c01900ba058028013209104381840b2021,2,0xb71067d⟩,
⟨2785,0xd63e7402020e005d02c0140099048821c0e206a0340184092028,58,0x37510112d6a1f182d205a8132c187c2d586162dac45a82f9060c2dc62a109c9139300205af452d0d5f1adc1730b6994d42d5657b4afa0dfb270a5744af40cb914b6593caef95ea2bce477c71f8d9415f05b046200af32d9602180428b131aa8239c46f0a331d5e4c40a418080⟩,
⟨5865,0x6d3b58f9d008003801740b0050026412208703881a00c2049,52,0xb5616a0b6b05e12daa39ac4f68e742262476c8ed001014b444c8b5594d41abe35b861405cc2bd85a34b4a168b2c4e57ac6fd95df2bd44e14ae895e81972579c8ef8d9415f0310057980852d96021871f88e711bc28cc757931029060200b6c16c1⟩,
⟨2785,0x369dac7ce803801740b0050026412208703881a00c2049,43,0x1898b6b152d0be40534b718ae115084e489c996e92db032e4008138514b4357c6b705cc14b6593caef95ea2bce477c71f8d9415f05b046200af32d9602180428b131aa8239c46f0a331d5e4c40a418080⟩,
⟨5865,0x1a6e05402000e206b0248104060005,5,0x1529029a5678384881d⟩,
⟨1483,0x1ac7ce802e81600a004c824410e0710340184092028,72,0x172e3344414815a2b3e36d4a8805ac086a16e806d85a8194e2e1830616b90b9633b439496c315c8357c6b715f414b6593c5898d541cf85b5470f168b2d285a3461409ed23b44e285708d242dd25b4cb5585cc14b428ccb5e8010299e5350b1395eb1bf6577caf515d12bd032e4af391df1b282be0b608c4015e60214b6580861c7e44c89c28080⟩,
⟨1483,0xd63e7401740b0050026412208703881a00c2049,58,0x30f89c62a8636d4a94952d0eb805342e589ed2daa476870f138a15c2296c6fd96272d16593caef96942ba25a34af595ea2bd0579c8ef8e3f1aa82c4c89913851abe35b86140c4015e63490b7496d31b282be0b6096ab0b98021452d0a3301005af400814cf29a85b2c0430cb9⟩,
⟨2651,0x3753a6e0a004041f20c105401c40d0061024810407c03701800a0022005,7,0x568805886260c440f804739392⟩,
⟨2651,0xdd4e9b849414008083e41c00a803881a00c204901800a0022005,18,0x5e0dad1b721b8447d87ec138a296c30f0a5a07c0239c46f148314664e4c9c91385⟩,
⟨2785,0xdd4e9b849410107c838015007103401840b604901800a0022005,16,0xca830dc61a95871b7236d4aa2954714b64e489c98ae4270a29681f00a33⟩,
⟨3239,0xd63e74028010007c83801b40d805d02c014009904381c40c204901f00c0050011,46,0x5206220bc25b548e211312d305a48b4611da1f601b847d910cf0f8c27382d4061f07ae39405721132270a5b046af8d6e1a485ba4b6996ab2d7a0040a6794d42d96021865c93100c3c29681f008e711bc520c5198080⟩,
⟨3239,0x6b1f3a014008003e41c00da06c02e81600a004c824010e0710308124060028,39,0x164075d80951b7253d8a7c821800dc178437088fb0be41fb0653861e2d7a2b9052d1132270a357c6b716d329a85b2c0430cb900a600401f003c12d525aac98808e711bc520c5198080⟩,
⟨2785,0x1ac7ce803801740b0050026410e0710340184092028,51,0x25580c7168c23b4579c7d80fb209a84660867815d29ec5510aa11547194e2b8429d0e5022644e146af8d6e185031005798d242dd25b4c6ca0af82d8217300428a5a14665af400814cf29a85b2c0430cb90782172cb5496ab11bc4c40a418080⟩,
⟨2785,0xd63e7401c00ba058028013208703881a00c2049,35,0xb54037021f04305678a7b95292a5602dc05c8ae100c42b90b7496d31b282be0b6094d42d9632e42e6008514b45af4043005300200f801e085cb2d525aac5198080⟩,
⟨3239,0x3591a9bcd104401c20d805e02e014009904802280c205002480c0040005,12,0x1ff23eb88cf90cf168a0d280ae80ab0430014c1e096a9⟩,
⟨3309,0x1ac7cd103e41c20d805f82e81500a004c824010e07103401840b805b02480f8060028,61,0x9a70dc226fc3fb07d3130c25f46788db50c445294b6a818e2d305a48b4613382bce3ec026a10cf0b5020a4413009d2b4056dca8714f729e853e46538a820a743940b618ae422645b046af8d6e18803490b748a5a2d7a0040a6794d42d96021865c83e007825aa4519938a270a0200b5c8729⟩,
⟨3239,0x1ac8d4de6882200e106c030414009904802280c205002480c0040005,4,0x2330329c0ae9132⟩,
⟨3309,0x6b1f3440f907083601740b0050026412008703881a00c205c02d8124060028,29,0xced13da47687d911980b500274a8714f4194e5ae43948e5000205b0c57211322da65350b65808619720f801e096a914664e289c28080⟩,
⟨1483,0x6b1f3a00ba058028013208703881a00c2049,45,0x61f13da1f748ed16b91f644660653821f02ba5678aa194f72a5254ac3ae00b919da30649c50ae107c0014c1e085cb1ca00040b618ae414b428cc899138501005aa4b558c2815e65b2c6ca0af8010c5b042e60085⟩,
⟨2785,0xd916b1c1f20ea06d03041740b10500264122087,5,0x15e723be3eb071f8e50⟩,
⟨3309,0xd916b1c1f20ea06d03041740b10548280132087,7,0x57a47e311df24a449587228e50⟩,
⟨5866,0x1bd704001c40d00490178080022008,3,0x87cad114f9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5867,0xdd4ec8b58fa6ecd1099c2800f906d03601820ba05882a014009904502000e2068024810407c0300140080022008,28,0x286a44c08d194dd1b6a5ba87fc968c20463ec07d706ea0dcc433cb5a89c60f8c16a04cb061f07ae18588990a7f14fa4c4047388de⟩,
⟨5868,0xcbb050412008003881a00ac05002480c0040005,18,0xdf0ac007040a1403c007e043020a4a7b159f2aaa5534aa215432a82004c02983c1⟩,
⟨5867,0x6ea7645ac7d3766884ce24a0a003e41b40d805d02c41500a004c824011408003881a00a004901800a0040005,31,0x3ec0b4610cf270e16a06da932c012a0c546dc94f629e853e410c006e02581b9847d85f20fd85bac899138500a60f04b549310132c185846f0a33⟩,
⟨5867,0x1ac7cd105001f20e006c02e81620a004c821c0e2068030816c092030,39,0x6a45c90605043e086432a159e29ee561ca768c572a5254aca9380b801725baca418e5000265af45720a5a1abe35b8029801007c00f0457096a9146633b4620138501005b2c0430cb9⟩,
⟨5869,0xdd4edf369db21cd104442000f907903a81c20da06c03041780ba050026410e08003881a00b80500248104060011,31,0x4bfc99610b71b72489067d149419e25294a59018e2d184ce0af595e82bce3ec026a10cf0b5020a404e95a02a1c53dca7a14f90a7439400081132⟩,
⟨133,0x358f9d005d028013208703881a00c2049,60,0x206e3ab88b50cb42bda57e47fb0ff92bce3eb826a10cf071a0d280ae807e04305bb460c96eb2dd83490b748ced07c0014c1e08ae114fc29f453f85cb0b9831006ca0af315f02bb461400850a7432e472800102d7a2b9052d0a3322644e1404016a92d565b04a6794d42d96357c6b70086⟩,
⟨1483,0x358f9a2058028013209104381e40e20680308124074031,57,0xb451e562d502d4038d0c9a0c041b30ba517242f340df0abe17e211b00c200791496303452295872aaa56aca87154d2ace5680acf159d2b38568851b0b1f1a5033e4b5c85eb1084197c3e087e900260040b6196cb15c85a8c9c28a5a2d8235b80430e3f15f025fc5198080⟩,
⟨1484,0x19d012502ec140099048821c0c2021,16,0x2bf2579c8190f4522c439848e10eae0b5017842d985e514664e14b558e3f⟩,
⟨1515,0x674049414007c03801900b0054828013209104382000c2030,7,0x385841b8cb9270a38fc9881483⟩,
⟨2103,0x1ac7ce803e01c00b0050026412208703881a00c2049,37,0xc9f2b0e567caa68a3b2b5a56b0ad48cd1122034904fe85eb11bc5b74a418cb92d7a2c4ca6794d42d96173065005cb13680214b558a5a1466020057c0d94010c5b045720010⟩,
⟨5867,0x19a2070836c1820bb05802a414009d04c824410e061,9,0xca82bbe57a4afb15f5222e45a09a80e3f⟩,
⟨5867,0xd916b1f34414007083641820bb05802a4140099048821c10006102080e0060020,21,0x10d71e7e3d747338e642c1a57a4796962523b427b430f85ba0b505bac659914722644ab89a80e3f⟩,
⟨5869,0xdd4e74032014008083841820b0054828012208704001e40d006102c0104060020,12,0x148a272c311861f0bf817847438a4719604e309c5897f⟩,
⟨5870,0x3753b22d63e7402800e106082ec1600a9050026412208704001e40d006102c0104060020,20,0x23543ad82d405ba0c4629144e5861f22e827b48ed16ed2bbc39dc76416eb22645aac9a8097f⟩,
⟨5871,0x28208003c81c80e206602c0124070030,8,0x197a20744ae159f2b565510aa19541⟩,
⟨1483,0xd63e7401f00b0050026412208703881a00c2049,60,0x180238840df061f0fe81fc4370864d10522d6c3e787ad2b0e567c34b157a2a9a56b4ad615aa2b522a1c4ae0a3b19ca05680be813119a2061c69209fd2ddc5bbc41b8ca00b9625fc57c0d941972004c00816bd15c84e1452d0a332d565b04a6794d42d96357c6b70086136817300428080⟩,
⟨2103,0xcd109281f20f207502c01580a90500264122087,8,0x2c1c38bcaf50e75123244c89c28e3f⟩,
⟨2557,0x358f9d007003641600a004c824410e07103401840b0049,34,0xafc85da1e8c5b688a496d715c838fc69216e9299e3abc98b931029064e14b6e85cc107e20dc2e592ae29a85b2cb558cb92d7a02184da008514b428cc0400010⟩,
⟨2056,0x1ac7ce803801600a004c824410e07103401840b0049,43,0x40788b10f331cda39842eb05e12bbe574440415ea2bd037d03ff09fd2dba44c871f85cc1a485ba441f88370b964ab8b5589b414b428ccb5e8010299e5350b6580861972237898b931029064e140400085⟩,
⟨2557,0x6ea74dc14008083e41820a803881a00c205b0248104074037010007c034005,17,0x37d0dc220a40a683520f8c5688a96951a0c3e189830285f215c8296841f88e7⟩,
⟨4319,0x33a00fa06c030417c0bb05902c014009904b024410e01e,15,0x407879990df1cc217582f09132255c4d40ae895e82bbe57a87a50e3f⟩,
⟨2056,0xd63e7401c00b0050026412208703881a00c2049,47,0x5b584fe85f221be161c8ab14642d1a4e489c995eb2bce31006fa0f4a15e630a04041301262e3abc98808de2906357c6b71350270a38fc2e616e9107e20dc2e592ae29a85b2cb558cb91368021452d0a3301005af40430010⟩,
⟨2557,0x6d3b645ac711088743200f907083041780b2058028013a09a04c824410e061,25,0x1224292842dca5294b221e039a873214351e6a468865a0cae1c3c3ad888b90cf197244c8b6094d41c7e452c9c515f4⟩,
⟨4319,0x1ac7ce805001600a004c824410e07103401840b0049,45,0x6f511ce1d702d585a813fa577caf515e82bce1784b7311c222e84c0c98b89ed2dd02b9089913501c7e3490b74883f106e4ab8b5589b4010a296851996bd0020533ca6a16cb010c32e48a5938a10104e1404005cb⟩,
⟨4319,0xd63e7401600a004c824410e07103401840b0049,60,0x1cf65a608539360168a36d440f015a19a25ae462b8ac01a7c1ca43268829104c06100a687ad2b0e567caaa95292a9a5514aa215432a82551c86f96c315c85b046af8d6e26a04e142e60d242dd220fc41b92ae2d5626d00428a5a14660200b5e8010299e5350b6580861972452c40405cb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1483,0x6b1f3a00b0050026412208703881a00c2049,67,0x6a01a90b990ff253b4a8a0db92a1a16b02ad04350b74036c2d405e113fa5b9c8e1117426064d444f691da2c4e5a2caef95eb2bd457a0af391df1880307057990df2714452c4040d242dd220fc41b85cb0b9838fc2130cb900260040b5e8a5a146644c8b5596c1299e5350b658d5f1adc02184da12ae26a002149c28080⟩,
⟨2056,0x6eab58f97607c02400e20680308124082005,6,0x57c0a341b285b0420483c1⟩,
⟨2103,0x1bd6dd489282020f903881a00c205802480c0040005,13,0x617138c23786da8db92dba520c9c9139327144e1452d0a33⟩,
⟨2557,0x668849410007c83c81d40b00548280132087,3,0x386848c8e45⟩,
⟨2103,0xd63e6881600a004c824010e07103401840b0049,21,0x114b2dc05b944fe8837018a32e4b5e94d42d96357c6b7040907c00f0440416a9146602000430010⟩,
⟨2612,0x6c8b58e0f907503681700b00548280132087,5,0xe2f23be3b4072294d4⟩,
⟨2651,0x3753a6e12505002020f907002a00e20680308124022005,15,0x23ec6dc8626058e296c9c9806215c84e1420483e011ce2378a418a33⟩,
⟨2651,0x375214007c83c81c00da06c02ec1600a8050026410e0710340184092011,21,0x11301db84378b4495e91f5e5894b1191da14b64c5c98814831ca00040b5e808622644d409c28080⟩,
⟨177,0x37afa6e13f050016c0a804801c40d00610248104022005,11,0x1bd405880402b4453e4b578ae400a65ba42048a5a⟩,
⟨4319,0x358e14007c83681b00bb0580280132090044021c0e20680308178092011,44,0x226a36d4a52815a19e2334467d0db901625b9c9a8931713da4768b13968b2bd6579c70f11df15c85a8cb6093501a485ba42048a5a14665af400814cf2714296c51a11321972357c6b714d42d9602189c28080⟩,
⟨5847,0x334419806c02e0140096048021c0c205c0248104060018,6,0xa7b151002ba132826a0010⟩,
⟨177,0x3753b7cd90e9b84fc21d0fc05001f20e907083601820bf05d82a013209003881a00c205e0248104022005,20,0x226a36d4a52815a19e2334467d16e71b7202c49a8931713da2b9069216e90812296865c938a⟩,
⟨177,0x358f9d0058028013208703881a00c2049,48,0x23b402c4b13968b267057acaf396d71c88437c60e0c192714296c51a0c402dd82bcc5768c28106e20201f004090782172c29d0cb900205af457216a314b428cc89916a92d565b04a6794d42d96357c6b7008626a002149c28080⟩,
⟨1483,0x6eab69db2107c030416209103901c40d00610248104040005,43,0x300471081be0c3e1fd03f886e20c9a20a45ad87cf0f5a561cacf86962af45534ad695ac2b5456a4543895c147633940ad017d02623344b778187194025fc57c0d9400265ae057216e92124220052d16bd⟩,
⟨2103,0xdd4e90b3a026712506602800db05d82c4140099048821c10007803881a8092020,43,0x1f4c5ef0bee05fc0c4818984492a260be46dc8074025845bc87306e20bc222443f605f2029a185c30f80610b7416a02370e731c14018800816ab13684d404400a7e270a38fc47388de14663abc9809310⟩,
⟨2103,0x6ea74859d013389282800db05d82c4140099048821c10007803881a8092020,26,0xa3390b41e8845a086785a80b5617c82ed15f42bf257a0af388372d564d404400a7e270a38fc47388de14663abc9809310⟩,
⟨292,0x1bd7d916a6f3a0190070028013a091044021c10006803081680b0050024810404001f,8,0x170c3cc82f20a370248562400816c3⟩,
⟨292,0x6ea7645ac7d4de7401f20e006d030416e0b205882b0140099048821c10006803081680b0050024810407a020,26,0xa1a9130223853746da81240bc239c82d409c60b7432e489916ab14fe29f884911492bce57a0aef95ea2d1657ac8ef8e3f⟩,
⟨292,0x358f9d00a00380140099048821c0e206803081680b0049,61,0x150e05ec561003a00db0ca016a02c38c5f1ce439b47300e6110e217843f605f20c3e0490b5c816a15c85aac4da12ae14fc239c46f130126204524afc95e723be20dca418d9b1abe5ae02e58d242dd242484400a5a2d7a533ca6a0cb90b9802140588d6e2d824e145198080002038fcb658086⟩,
⟨2615,0x1ba9dbe6d3b645ac7ce808b044221d07c83801b40c105b82c81620ac04c824410e080030816c0b0050024810407a020,24,0x286a4c9088e018e1b6a5610ac486500c0a178473905a8138c16e865c801022645aacb608a7f14fc42488a4968b⟩,
⟨292,0x1ac7ce805001c00a004c824410e07103401840b0049,56,0x864171006d85a80b0e317c7390e6d1cc039842f085f20c3e28dc09215f92bd657a0af391df229220dc98088e726202378a4196b815c85aac6af92ae14fc38fc6cd85cb1a485ba4849088014b45af4a6794d42d9632e42e60085016235b8b609385146602000430010⟩,
⟨341,0x37afb4ed646b1f537a6e0c802a014009d048822010e08003881a00b40580280124074030,16,0x1e64398c5c30b450fe820780aa8cd1158020a441301842b44556400816c1⟩,
⟨2103,0x6d3b58e07103401680b00500248104052005,5,0x15572a5601300a68058⟩,
⟨2615,0x3f81ec0ce04001fa0f907803a41c20ac0500274132091,5,0x12a0293246b083a94dd⟩,
⟨341,0x1ba9da76b2358fa9bd37088432014008003e41d20e105e02ec1700a8050027413209104382000e206802d01600a004902080f8060020,24,0x26021bd485b88e72448528030f8cd7138c05686da8a3702aa433c6aa16c113684ab871f95f42ce05a5041b8010⟩,
⟨2651,0x369db22d63e9b84421b607c83a41b40be05e02ec1700a804c821c06c028,14,0x85b90d2244850d4a4a132429643c0446606f326023abc37a96c1⟩,
⟨341,0x1ba9da76b2358fa9bd37674044221d0c805001f20ea07483841820bb058828013a099048821c10007103401680b0050024810406e020,10,0x2f905e102aa39c88991350110029fc53f1092⟩,
⟨341,0x3753b7cd916b1f4dd9d012505001f20ea07083681760b1050026412208704001c40d005a02c0140092020,49,0x151305ec36e42c391d200e839b481a8e611d5c21c42f087ec0be4185c30f85ba01b616a00aa88e714b620dcb5c816a2d8644c8b5589b426a029f869216e9212422000080e1e29a829fc5199385229657a0b0b95e72bbe57a88ef8e3f⟩,
⟨2161,0xdd485001f8080038812408203e01800a4040005,6,0x4e30db50c3e54b43ae014d⟩,
⟨4319,0x3753b4ed916b1f4dc2210db05001f80f9074836817c0bc05d82e015009904381c40d006102d816009204101f00c004001f,21,0x35206fa15f0414864d2b445624a8d0db50dc227183e3061f11ce296c438801015c829684da0605⟩,
⟨4319,0x358f9d00a0036814009d04c824410e07103401840b0049,57,0x64d186a561c6da952b059e053452d85f212fc437c30285e1146e39c86aa006222644ab89a80a7e1c3c29fc8a596172bce57d0b3816942bd0477c71f81550248172c69216e921242200b6093850020173005880851abe35b8a6794d414b428cc0400ae42d965af40430cb9⟩,
⟨5850,0xda76c8b58fa6e125088436c0f9074836817c0bb054026410e039,7,0x296c473875c146644c89a81385⟩,
⟨5862,0x4a410007103401840b805802480c0040005,10,0x32687ad2b3c555cac3954d2a5254aca938ae4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨341,0x1ac7ce805001b40a004c824410e07103401840b0049,61,0x15131b720c048e90074206a398475706e20bc21fb047d85f214b60534b73061f2db417102dd00db0b50437c0aa96172bd0579c70f11df2d702b9089916ab1abe4d4053f8a7e1c7e452c09205cb1a485ba4849088014b45af4a6794d42d9632e42e60085016235b8b609385146602000430010⟩,
⟨4319,0x37afac8d4d87381c20db06302380ec0710338184092041013008003a005,7,0x2d145bf0b24170c045435e9513⟩,
⟨1779,0x6b1f5379d0070836c140099048821c0e2068030812406c028,64,0xbf85b9c67d06071b72437c2d410cf216e489099e14a0292833c49960d801e02399c78186de11981bcc2ed168b2c8e585cafc95eb2bd0579c7a513011d5e1bd4b6191322d56357c9a80a7f14fc38fc8a585cb1a485ba4849088014b45af4a6794d42d9632e42e60085016235b8b609385146602000430010⟩,
⟨4319,0x6701c20db05e02ec13a099,2,0x8b41117⟩,
⟨292,0xd63e7402800a004c824410e07103401840b0049,49,0xeae0bb017842f9061f0b7416a086f95f42bf257a0af387fe11ce1bccb5c883702d431000aa914b02482b9089916ab26a029f871f85cb1a485ba4849088014b45af4a6794d42d9632e42e60085016235b8b609385146602000430010⟩,
⟨292,0x6b1f3a00a004c824410e07103401840b0049,69,0x141a16fe398cb238b861b725a4c85387f40ff24d805a286e11b6a20783e7815a19a25ae462b8ac01a8634f8561071d0c9a20a44130184029a1eb4ac3959f2aaa54a4aa696dd2a8a5510aa195412a8e0490b618ae41abe26d09a805cb1a485ba4849088014b45af4a6794d42d9632e42e60085016235b8b609385146602000430010⟩,
⟨341,0x1bd707002000e2068030816c0a003e01800bc04001f,9,0x35206fa15f041486542b445624a8d0605⟩,
⟨362,0xd916b1c45822108003f41f20da06c02e016e0b205602a013a099,5,0x143522604470a6e968b⟩,
⟨341,0x3753b22d63e9bb3a022c11088742800f907003601820b705902c415809d04c824410e07103401840b604902080e806e020,22,0xaa86e11b6a21c40b509c60f8c187c2f905e11ce432e40080ae414b444c84400a7f14fc424862008e7⟩,
⟨341,0xd63e7402800e0050026412208703881a00c2049,64,0x2b10544832a02fe18be01d07300e610dc417843f605f2029a187c03085c40b74036c2d4015500c45ae057216ab1abe26d09570a7e185057a0af595f92bce477c6200af30248172c69216e92124220052d16bd299e535065c85cc016235b8b609385002038fcb65808611ce237851993012620520c0400085⟩,
⟨341,0x6b1f3a00e0050026412208703881a00c2049,49,0xcfa1b7233c4414932c294a567c0c715442a84551c0aa91312620520c5720d5f14fe30a0af395ec2d1657ac8ef8c4015e604902e58d242dd242484400a5a2d7a533ca6a0cb90b9802140588d6e2d824e145198080002038fcb658086⟩,
⟨362,0xdd485001f808003881a80d00500248104074030014808003e005,15,0xd0018a882605a656786da85e72a5254a0a93952d10e205340958062⟩,
⟨1779,0xdd4ed3b645ac7d3767402800f907503a41c20da06082ec1620a004e826412208704001c40d00500248104070020,49,0x141a16fe42a473193c6170c36b467887f40ff21fd86a188292b4436d437089c60f8c187c2f916b914b61c740b505e1146e39c86aa16c322645b044da12ae26a029fc53f16e92124220000816172c8e579cafa16702d2857a08ef8e3f⟩,
⟨4380,0x19d012504701b00be04c824410e06102e016c04001d,9,0xe6d0bc2161c21a843001b600402dd0a33⟩,
⟨1779,0x6b1f3a0140050026412208703881a00c2049,59,0x474881a8e611d5c36e42f086170be4296c0a695292a1e544c88e061f0b7416a03798ae422645aac6af935018325b6870f015514fe30a0af416172bce477c71f8c4015e604902e585cc1adc5b0469216e91100296800814cf29a832e48490a7e01624e14519808501005b2cb5e8086⟩,
⟨292,0x358f9d0050026412208703881a00c2049,66,0x3e986e21b6a1fd851b8cf10b5020a4413014d294a4470acf9529031c5438aa215432a84551c3798e1e18320554b4596942ce057d0af595e82bce477c6200af3185004902e58d242dd217308490e3f1aa832e400816b82d7a2b9052d16ab2d82533ca6a16cb1abe35b804312ae010a220053f8a7e01624e145198080⟩,
⟨341,0x6c8b58e10007c83a81b40b70548280132087,7,0x44c494795ec2bce477ca6a0e45⟩,
⟨343,0x6df3645ac7cbb024010007103401840b404901d00c0040005,15,0x55c037021f103a0860ad014f82aae5560b708af319722b9002983c1⟩,
⟨1779,0x6c8b58f9a208003e41e00b805b82c415c0ac0500264120087030816c092041,15,0x17102d416d709a857a4b09906602aa3abc29d0cb91100310061e96c6⟩,
⟨2651,0xd916b1c2000f907503841b40d80548280132087,6,0x94795e71c3c477c72294d4⟩,
⟨133,0x1ac7ce8028013208703881a00c2049,43,0x3e48b6b91df1d3c57a460d16132dca419852d948326201bcc61e8c4002ae0f8040403c1024829fc44000b1255c4b2c4da0085299e535029d0d5419720040b6316cb010c29685199132270a0200b5496ab⟩,
⟨177,0x34819d012503e01d40e006402c0140099044021c0e2031,7,0x385843c885b14664e149881483⟩,
⟨292,0x19d007c03801600a9050026412208703881a00c2049,25,0x16dd0b6630a02d40f4a1ce617ac70b0010270a296851996ab1d5e4c40a4180b11c7e5adcb5c96be010a02005898cb9⟩,
⟨1779,0xce809281e00e006402c0140099048821c0c2021,14,0xb71164f2bbe57a8af38e730b5017302d98a33270a5aac9881483⟩,
⟨5847,0x11603b01780b0056829013a091,2,0x8011011⟩,
⟨5850,0x358c21d0c803a81740b0056028012208804381c40da03a,7,0x1fe83ee0fc4132a3940b5c96be⟩,
⟨5857,0x1bd6dd4e9b049414008081c40da03a01b80b8052020,9,0x13941b6a36e43e986100f361f745199385⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨292,0xce803e01c00b0050026412208703881a00c2049,54,0x9ca0db910e21fe43f896e11b3037d0735919815f030a02d40c9f0c2c01843798829104c5678aa195572b0e5534a94952b2a4e54b40a68729024802c46aa0cb900c400405898ae4270a2968b5596b71a6e5ae4b5f00851c7e239c46f0a331d5e4c40a418080⟩,
⟨292,0x67401f00e0050026412208703881a00c2049,57,0xb4716a841d432a016a0c0a17847390d981f5c579c40d8af8185039cc8678c9f0b505678aa195572b0e553403095292a56549c2e6014d132a26c438e909e14fc220009208e726202378a418cb91ca00188008008615c829685199132270a0200b5596b71a6e5ae4b5f0085⟩,
⟨1640,0x33a024a07082c0140099048821c0c2021,7,0x32b4b6f85cc0cd028cc8991385⟩,
⟨5861,0x67403300f806c82c014009d04c824410e0710340184092031,78,0xadf85f40358291c5c00d942d9034008bf92cc259a489c95013cc22d421708ed0f5d0e26386085a10112c4e5834afa15ed1bf23c8c2f0888f2bc05778aee95dc1d6639907570eb5097623746540f451c1435500098010010c2c4c89916ab1c7e1d183f4883e109c26d042110cf23304e146140cb3196232c8b26166e2ce85a6073c0cad0248216c51980802d6e5ae4b5f0085⟩,
⟨5861,0x33a00f806c82c014009d04c824410e0710340184092031,15,0x215c72d160e2bbe57a8b728cad0248216c51980802d6e5ae4b5f0085⟩,
⟨5861,0x19d007c02c014009d04c824410e0710340184092031,63,0x5464ad70474103812ec6ca0e5c244e522c40d86011eba1c4ca350c400bc23be82c3916b2374217075b11da202232b86580f251cb4215c5c408dd2c1c39f070b15ea2bce57bcaef0e9e1d9039dcb729198219e32e40430a5a22645aac69b8e3f0cd004903a3084e270a216c51980802d6e5ae4b5f0085⟩,
⟨5862,0xce806601f00f306c82c0140099048821c0e2068030812406e031,37,0x6422a1c5780ad5160f121438a86ca13cc29b052a4a4f8d54162644c89c28d251a6e32e4b6800861c7e19a04da0842185059b873c0cad0248216c51980802d6e5ae4b5f0085⟩,
⟨5863,0x69004380d0058028013209104381c4082031,5,0x8571cb4582caee085b⟩,
⟨5864,0xce806602f20e106c82c014009c04c824410e0710340184092031,28,0x10ae583418595de00f21908aab150e2b5856a80080ae4270a38fc334084210b630a065915f92dce32b4b5b96b92d7c02145198080⟩,
⟨5870,0x358d9d00cc06401c20d006082c01520a004c824410e06101f00ec04001d,13,0x3522a281564300950d0bc20e345c406421d0e396873e0e3f⟩,
⟨1977,0x67403300f806c82d81600a004c824410e0710340184092031,71,0x61044095552a68543ca86830b06944008a4c885c0f7233cc9e60efa1df83d746918d5a244e35c46ca081c188050d0b73088f11ba355065c8010010c2c4c5720a5a1a6e1f0441f0c2822844510659166e1cf057e4b7396e82bc038608990e3f10ae5834aef16ee195a16a0b7296ab108421383340124270a216c51980802d6e5ae4b5f0085⟩,
⟨1977,0x33a019807c03641600a004c824410e0710340184092031,20,0x1d8a1ee4aef16ee0cd021389c2884210b628cc04016b72d725af804285a82dca5aac6568124⟩,
⟨1977,0x19d007c03641600a004c824410e0710340184092031,15,0x215c72d160e2bbe57a83dc8cad0248216c51980802d6e5ae4b5f0085⟩,
⟨5862,0xd63674049419807083601600a9050026412208703080f807601d,24,0x2a28543423a01150ab218045a385e1214e3ab825d96ee1e9400405198e3f0cd02e2073e15de1cee44c89c296ab⟩,
⟨1977,0xce803e01600a004c824410e0710340184092031,67,0x2a2440d8cbd162c358818e06b619d2558caaa953421585440a87950d0b7c05ec77e06de0c702d1c1a50caf10b23ccc7928e5a1e54223c42b8e2a11ba59b0b070e162bd45b985c40e7c2bbc39dc3dc85a82dca26d042d8842109c20f865c8010010c2b905199132270a5aa4b5596b71a6e5ae4b5f00851c7e19a00920080⟩,
⟨3240,0x1baad36674049419807c03c01c20d905802a414009d04c824410e0800340184092030,51,0x20703118d942d9045fc6201227254045ac8ed0f5d0e2642d080885f22c4e5834afa15ed1bf23c8c2f088e72bc05778aee95dc1d66399075708dd19503d147399198219e28cc89913852d5634dc71f86680f2230a06598cb12ce85a6073c0cad⟩,
⟨5861,0x3755ac6ce806401f00e106c82c01520a004c824410e080034018409204101b80c004001d,31,0x3650184881c086a0d4cad5950e2a28550caa115410c3e17c81a505e1071a2e207948e871cb439f069b96b92d7c38fc6140cad01b600402dd08e7⟩,
⟨5862,0x1baad79eb1b2ec1fc0d405042000f807083401820b805802a414008804381c40d006102c0124082037018008003a010,40,0x252e3be89aa03bb1eba0c086da8c30244e36606ca081c0b8e34f81808b470c9a209803c81150f5a561cacf95552b565438aa695452a88550caa115412a8e2b9052d0d372d725af806d8010⟩,
⟨5861,0x67401f00d905802a4140099048821c0e2068030812406e01d,36,0x206e398475705e10be427b430f96e62c1a57e4aef15dc2dca239c0430a5a22644e14b5496ab010a109871f86680f7230a06598cb222985a6073c0cad024816e85198080⟩,
⟨3723,0x33a00f806c82c01520a004e026412208703881a00c2049,49,0xda11b5445609b113ef204a4050b05916028684c747e50ee3262e3ca47438e7c11644768b1295ef2bbc3a2c70b8ec511ba5b942d40cb91ca044c89c280802d565ae4b5f00851c7e32cc6589142228832c8b2016922d3039e06568124⟩,
⟨3240,0x19d007c03641600a9050026412208703881a00c2049,39,0x5b707d491741cd439908ed0e871cb442d0b1395df2be83858af595ea2bd0579c6541198219e3a2c6588cb3195a355065c8e50010c29685199132270a0200b5c96be010a38fc09207b9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3723,0x1ac6ce806601c20d805c02c01520a004c824410e0800308104060020,15,0x4545a3950e214e16a0aa10df309a8205029d00102d565ae4b5f0e3f⟩,
⟨3811,0x1baad3609283f81ec0ce06683320f807803841b00d105802a414009d04c824410e0800308124060020,46,0x49915ab1b285b208d615432a8e489c91312a00c3e206c7ae87130fba310077d07fa22d64a5c8dd10111f5245d04f68ff91d6c47686570cb0214e39403c88ec82264381cb0715ea11ce237470b13851c7e32e451990cf⟩,
⟨5846,0x37539d00c804041c20c105802a414009104381e40e206a034018409204101b80c004001f,11,0x25b031196d62dda4e309c5801014b4239c2f90af8⟩,
⟨3811,0x19d007c02c01520a004e826412208703881a00c2049,58,0x4950a470c463ea48d611da2dac2be06ca16c8244e489895005f21eba1c4c80910110bc2399c7948e871cb43b8c6aa0e50010c34dc3c88ec82bbc57bcafa96712d2a39dcb558e072c1c57a847388dd1c2c3a2c65407b90cd004908990a5a270a38fc65c96b92d7c02145198080⟩,
⟨5846,0x358c1c007083441820bc05c02c01400910400184082038018008003a005,10,0xaa2861f2a2227b408a91da168e32c085385ba⟩,
⟨3240,0xce803e01600a9050026412208703881a00c2049,50,0x40e030115f056aca870d942a86550891385ab0be43d741a505e11cce3ca47438e5a2dac036c2d40ee311ce2374b070e071c2c57a874595de1d9039dc6540cb90020021852d0a3322644e14b558d372d725af80428e3f0cd0049004007b9⟩,
⟨3811,0xdd504a41f006f03501a00b005002480e0052005,17,0xd9412d8085465f00dc15800a240c2014f00f204ac02c15282aae54acad6152a⟩,
⟨1977,0x67401f00b0050026412208703881a00c2049,45,0x9ed23b4187c9c607dd1b721fd05cc8b881cf8589caef8e072bd657a86cc081415f030a077188292b3c550ca94952d0eb805343948ca80f7219a0008008615c829685199132270a020069b96b92d7c021471f8124⟩,
⟨292,0x33a00f8050026412208703881a00c2049,57,0x11751d6c51c88d5016a0bc25a5073905a82bd0579c88e0d981028306840d8af818503b8c69f0829104c5678aa1950e2a5254a02e6075c029a4a5c4d8871d2132425453f0a7f11001ee465c0124197200400430ae414b428cc899138501005aacb5b8d372d725af80428e3f⟩,
⟨1977,0xd3667404940f907502c0140099044021c0e2031,15,0x38689c5114b29064c4043e14d12da626d042d884214664e14b5596b7⟩,
⟨3240,0x668849414007c83a81b20b005482801320910438200060020,17,0x61f0b7427b42d40ec21ce6534470b0919270a38fc98808e711bc520c8a58a33⟩,
⟨3240,0x67401b20b0050026412208703881a00c2049,31,0x19403d6959e2aae561caa695292a56549c0a6872919505b74379914b185035500080b1315c8296851996ab0f72049071f96b92d7c02140400cb9⟩,
⟨5843,0xdeb69b01fc0fc03881bc08203d,4,0xff236b83ee89c6⟩,
⟨5846,0x67401c00b0050026412208703881a00c2049,55,0xc541a00dae0f56185c30f96d327244e4c8ed0e6b105220982d4159e2a860184a94952804a4053402c012b0e52589c7038e162bd63d2875788e72620237837994831aa801880080b1315c829685199132270a5aac69b87b9024838fcb5c96be010a020065c8ca8⟩,
⟨3240,0x33a00b0050026412208703881a00c2049,40,0xfba187c3fa09ed1710476873e16272bbe381caf595ea10522050acf15432a521d700a687291c3419a09c516d619501ee465c801015c829685199132270a0200b5596b92d7c021471f8124⟩,
⟨5846,0x33a00e0050026412208703881a00c2049,64,0x168e05ec799025e1cc606f85c4021b06fa1fd03ee861f0be41784aef8e722bd4579c2d407fe00c22bb461408de193e520c65c801300c444c8b558d371c7e29f809580580eb817304ca909e13625adc9c2954d2a4e561caab952b2a8620a4acf1529029a1c74b5c96be010a00404400ca814b428cc0400ae4⟩,
⟨362,0x33a00a004e826412208703881a00c2049,63,0x2b0065e8184029e2bb45760d672d9e05a851b93380bc2437c7390d54197234dc53e8a7e212442542e60995213c26c4b5b95272aae54ac414959e15c8579cafa16702d2857a06c8968b2bd6205071f88802a8654a40a6871d00202968b5c96be010a29fc6540a33010c452cb6b1132270a02006cd8124⟩,
⟨292,0x19d0050026412208703881a00c2049,49,0x17c17ba005818a807419c40b4c22507f100c216d42dd00db0b5005a841488262b3c550ca9515292a50549c2e6075c029a0160095899513621c7484f08801950366c092006200202b909c28a5a14660200b5596b71a6e5ae4b5f0085⟩,
⟨362,0xcd103801600a004c824010e07103401840b0049,33,0x2f10be453d803683d70b7411b80ae85a81c143d1430f0e161c8a5b74b700cb900205af4043138514b410241f003c12d52239c46f0a331d5e4c40a418080⟩,
⟨2615,0xd3603c81d40da06c030416e0b00548280132087,4,0x1c2a3b387618e45⟩,
⟨614,0x1a6ccd103e01c00b0050026412008703881a00c2049,38,0x3cd821f00dc567810c152904cc02e40958729146e536030f0c401b285bb040d8af815da30a00b508e726202378a418cb9010c2b909c28a5a00a6004020483e007825aa45198080⟩,
⟨3240,0x69b33a024a0cc050014009d04c822010e0800308124060011,18,0x1a794f30be40dac05286160bc2237475704bb1c143d1486785ca00204e141f00a33⟩,
⟨3779,0x1baa08883e010007103501a00b005002480c0022005,16,0x1b2830346b88d62197c2b000be882903080328ad015552b5653dca7a94f4⟩,
⟨3240,0x67401f00e106c828013208703881a00c2049,36,0x2bd232a0afa95462ab03fe48cc10cf00f20d280ae82181d86391439496e4196230a00430ae4270a296869b96b92d7c0214029801008120f801e081242d525aac5198080⟩,
⟨5846,0x69b33a019806c02e0140099048022010e0800308124082030,8,0x29ec0574aa204d4102814e800816ab⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5860,0x6b1b3a01100708360182099048021c0c205002480e8060020,12,0x1d5c178403880a504305ae4b5f005307825aa4b558010⟩,
⟨5861,0x6eab58c21d0d404441f00e105c02c015208804381c40d0061024810406e011,37,0x141a1b722e045c40913172e33cc7338efc1e06348c7ae8d5a244e350c6200c3a1b3036504148c1c10362be0ad015bd1d8653dca7994f9197200405720a5a1a6e5ae4b5f0409⟩,
⟨5861,0x67401f00b0054828013208703881a00c2049,40,0x233e3fe48cc10cf168e0d280ae80ab04305b9446e960e2be83858af515e82bce5b587228cb9010c2b9052d1132270a014c008040907c00f04b548a33010032a013301242d725af804296ab⟩,
⟨614,0x33a00f8058028013208703881a00c2049,24,0x233e2d1c0ae80ab29ee54ac05c00b90e525b941330010270a5ae4b5f008508120f801e081242d525aac5198080⟩,
⟨5861,0xd3667401b00c105b82c01520a004c824010e0800308124082030,5,0x16d61c2c391465c9132⟩,
⟨362,0x33a00e0058028013208703881a00c2049,45,0x1a90714087c41480a500fc1950acf14f72b0e53b462b95292a56549c05c00b90e525b9430f16ec11ce2bb4614131011bc05a8a41801315c84e1452d16b92d7c0214029801008120f801e081242d525aac5198080⟩,
⟨3610,0x334410007c83a81b00b00548280132087,2,0x70d0e45⟩,
⟨362,0x19d0058028013208703881a00c2049,28,0x233e2d1c0ae80ab29ee54ac05c00b90e5238689c5114b02d4099865c8010270a5ae4b5f008508120f801e081242d525aac5198080⟩,
⟨614,0x1a6cce804401780bb05b8280132090044021c0c205002480e8060020,12,0x22c437902f0834a014a057410c005307825aa4b558010⟩,
⟨5856,0x33a00e0050026410e07103401840b0049,36,0x193e5618ad015552a9a53d8a7b94f529e609984d912621c8a5b8000816bd010c2b9052d16b72d725af8042840907c00f0409216a92d5629f40b5138514664c40a418080⟩,
⟨5862,0x1bd6dd5088443a1e80d403e017c0bc05c02dc1640a904c821c0e206f03501840b2049,28,0x21d64c948690db9216e33e8a4d8cf3279852946918e281ab4489c6200c3a1b30365040d8d5419722c4c57c0e4521d4585c77d8eaf⟩,
⟨5862,0x33a00e0054828013208703881a00c2049,58,0xa47132925025b984148d9121d45680b45966c2c1c585ca7b94f92bd657a8af415e704cc4c04b6b0efb24c4391465c8086226434dcb5c96be010a29fc53e8a7e02d44e14757931018502be030f16ec15da5b80572001014b4102447388de29060f801e081242d525aac5198080⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7c00f401e003b113c00e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xf801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d07700130025804a009201206158047008c0114022004300840104020003f) else (if page<3 then 0x17e02f876180bd017802ec05d00b9017002dc05b00b5016802cc05900b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e02100418082010201fc03f007d else (if page<4 then 0x20003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c0 else 0x27204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a172c09181220242048008f811e023a04705d38c9f2dba329cb760157023621c408d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101))) else (if page<8 then (if page<6 then 0x2e405c40b8016f101005b80b6816c02d605a40b4016702cc05940b201631c1805840b0015f02bc057409d815b02b4132065001590f5a0560b748e2102a8054c0a9015102a0053c0a7014d106e0530771814b029405240a40147028c28445098afb028a05100a18187028405040a0013f027c04f409e013a else (if page<7 then 0x36606c80d881b00bc606bc0d701ad035806a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c48188030c06140c20183030406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba0173 else 0x3e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4)) else (if page<9 then 0x46408c4118022f045c08b4116022b045408a41140227044c089411202230444088411016ea043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f4 else (if page<10 then 0x4e609c8138827004de09b8136826c04d609a8134826804ce0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233 else 0x5660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a0c4f)))) else (if page<17 then (if page<14 then (if page<12 then 0x5e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b4 else (if page<13 then 0x6680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191031b06420c8018f831e063a0c7018d0318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f4 else 0x6e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b0335)) else (if page<15 then 0x7680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb0375 else (if page<16 then 0x7ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720edc1db03b5 else 0x86a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f6))) else (if page<20 then (if page<18 then 0x8ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436 else (if page<19 then 0x96c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c0477 else 0x9f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26a84d409a6134826884d0099e133826684cc0996132826484c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7)) else (if page<21 then 0xa7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f9 else (if page<22 then 0xaf015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d0539 else 0xb6e16d82da85b40b6644702d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd0579))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xbf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605ea0bd217a02f385e60bca17902f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175cb7185d60baa17502e985d20ba217402e785ce0b9a17282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b8 else 0xc6c5b7831a86341d1618c831886300c5e5b90133062e0c5a18b0315862a0c5218a0b7586270c4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c24184430816e10c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb) else (if page<26 then 0xcee19d833a86740ce619c833886700cde19b8336866c0cd619a833486670ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c0637 else (if page<27 then 0xd5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a8c9519281a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a5b4834205cc0cd01bccb6f96e20d061a0834086800cfe19f833e867c0cf619e833c8678 else 0xdde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b0))) else (if page<31 then (if page<29 then 0xe601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bc837886f0 else (if page<30 then 0xee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a987520ea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc3990731 else 0xf681ecc3d907b10f601eb83d607ab0f541ea43d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b98772)) else (if page<32 then 0xfec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043df87be0f7a1ef03dd87ba0f701edc3db07b5 else (if page<33 then 0xbd620d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440d08191030057040b8816102a205040988122dca5b584088810101e2034406080b1014202440388062dde201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f7 else 0x140c114043988720f7202c4438086f10dc21b4436086b109e478c433886610ca2190431886210c0183c42f885e10ba217042d885a10b21ebc42c085710ac215442a085310a42144428086a109c2134426084b109421244240847108c2114422084310842104420083f0f8020f841e883c107620e841c8838)))) else (if page<40 then (if page<37 then (if page<35 then 0x116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e843c887810ee21d843a8874 else (if page<36 then 0x11e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5 else 0x126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d081c1230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f5)) else (if page<38 then 0x12e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d127824ec49d0939127024dc49b0935 else (if page<39 then 0x136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca899413265b684c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb0975 else 0x13e627c84f889f013de27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c5b4c4e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4))) else (if page<43 then (if page<41 then 0x146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142828485080a0f141c283450600c1141628285048a08140e28145020a031404280450009fb13fe27f818c84d6101c2b344fe0d8713f427e44fc09f70f5027d84fa89f4 else (if page<42 then 0x14e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147437c451c8a38146c28d45198a32 else 0x15662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a74)) else (if page<44 then 0x15e62bc840d8af115e05b805778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab4 else (if page<45 then 0x165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c3458606330e842c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc0400afc010a32a00b516e602482be857c8af815ee2bd857a8af4 else 0x16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x175e2eb85d68bac17562ea85d48ba8174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f else 0x17de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0) else (if page<49 then 0x186030bc6170c2d185830a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf0 else (if page<50 then 0x18e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31 else 0x197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232986528ca4194632886508086193a327064d8c9a1932326064b8c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c72))) else (if page<54 then (if page<52 then 0x19f033dc67b0cf519e833cc6790cf119e033bc6770cec19d633a86748ce819ce33986728ce419c6338864f083619c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba else (if page<53 then 0x2db034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf9 else 0x1aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b15fc35686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d38)) else (if page<55 then 0x1b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d77 else (if page<56 then 0x1bec37d46fa0df31be437c06f796dc1bdc37b46f60deb1bd437a46f40de710c237986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db8 else 0x1c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38987128e241c4638888ef8e201c3e387870e8c931c3806ac70d8e1910d0386070b8e161c2a38507098e121c2238407078a151c1c38347058e0a1c1205587040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df7)))) else (if page<63 then (if page<60 then (if page<58 then 0x1ce239c04f70e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e632da839887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e34 else (if page<59 then 0x1d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0ae11cf639e873c88691cf039dc73b028b1cea39d07398e72 else 0x1dd23ba07738ee61dca3b907710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd14b63b300aa8ecb19da27f448c8e1a1d943b2451a0ec81d8e3b187628ec4146e3b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb0)) else (if page<61 then 0x1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea else (if page<62 then 0x1ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc64b0f321e623cc07978f2e1e5a3cb07958f2a else 0x1f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f69))) else (if page<66 then (if page<64 then 0x1fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa9 else (if page<65 then 0x2050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c80510092010401c80310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe9 else 0x20d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac8151029)) else (if page<67 then 0x214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909202c44244848108f211c4234846108b211442248441087210c4214842108321045b5c840908020fe41f883e907c20f62bf483d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac8351069 else (if page<68 then 0x21cc439487210e321c4438487010de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6 else 0x224c4494892112322444484890111f21be447888e911b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e7))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then 0x22cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127 else 0x234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b41167) else (if page<72 then 0x23d0479c8f311e523c847888f091e023bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7 else (if page<73 then 0x2450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e9 else 0x24d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac9151229))) else (if page<77 then (if page<75 then 0x25504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac9351269 else (if page<76 then 0x25ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab8b6c92ad25584aac95512a9 else 0x264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e8)) else (if page<78 then 0x26cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b2daa4d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328 else (if page<79 then 0x274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b41367 else 0x27ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed0b6d93b327644ec49d813af275c4eb49d613ab27544ea49d413a7)))) else (if page<86 then (if page<83 then (if page<81 then 0x284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e6 else (if page<82 then 0x28ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426 else 0x294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a339466)) else (if page<84 then 0x29ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6 else (if page<85 then 0x2a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e6 else 0x2aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a939526))) else (if page<89 then (if page<87 then 0x2b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab39566 else (if page<88 then 0x2bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a6 else 0x2c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e6)) else (if page<90 then 0x2cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b139626 else (if page<91 then 0x2d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b339666 else 0x2da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a6))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 44, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5868) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5842, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank26157) j)) : ∀ i<5868, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
