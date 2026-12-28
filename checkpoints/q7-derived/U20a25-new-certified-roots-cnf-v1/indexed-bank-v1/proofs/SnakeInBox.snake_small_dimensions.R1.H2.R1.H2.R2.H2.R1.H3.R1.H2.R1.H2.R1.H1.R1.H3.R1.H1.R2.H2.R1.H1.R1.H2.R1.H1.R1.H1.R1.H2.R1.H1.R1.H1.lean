import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x1af143c031e0502318a018040200404318a0180411f1805032eea1b02bb166a402010080302e9019d5b31e61f0918160a0709180c0230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,548) else (0x8042511070504030c09030425040c030309070133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a701de0207070a060401872f34bb0264071110080501cf140d0305018730fc01da01f11807090705018732ff01e0030701a708020e020806042d33d901e003071b028301ce121001070741090232860408340417390702019d31890201d5020205030f06070f320d022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a033383224f132910042103050a00,514)) else (if page<3 then (0x3192743b1804042f85028338019f0907090f0804359919780f0702100807191f0b0236da0c44030336da0c35030436e605300f1c050232c542021c570729070401c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c30419100403600197080c04320f070333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f0309050800,570) else (if page<4 then (0x32c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f0712040536e60907090f083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070232983706022050491f0c050a00,612) else (0x2d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d080705080201c01f190703021f07015c2d34a93710201f010907180b04319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609180604019d2f8603bb100f09070612090410180266040a61600f0907090f07042d01f931922f09172107090629110c0530b501b1100f091206071909035a5b02d131e6100f090707110f0a100d02318a018040200f050334e9447c0f2808030e07090a02328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040332a55940241b09180318090101fe0109050310040d0c2501160c01039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f2107071014050800,618)))) else (if page<8 then (if page<6 then (0x318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f050301e302d130fe681f09070704019d2f8601eb20301720280810280b0203180f032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a3207012c5b34c7071107070a0708050a0c02038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f040401e301f72f8503bb100f1018080304892ed802ea40070306081710090f0c03030c09031505042eea1b02bb11026d2f11080407080a0f04052f8501eb500180101f090705280201c60f0909070807190a0232c62f08060201a0060433c6280f062208112b080101a901e00b02050409030e05060411270e0132f003e70718180503029033cf0187070207071108032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280204018734d6090e0208070818090230a502f16011012f06033581310189050210080711090331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca0749070301da071f030403050202021b0604018730fc03cb0f09070907055b30fc02cd027c071f020f090430a403e10207070a0605338c03cb0f03082d35a10708091008071909035623018703045b34b8020634a83d01a2030501c01f081104030187029032d57a3a050401872f34bb02640708241607070b0231a93001873a07010624080130a402df3a0302040c3430011121050d00,673) else (if page<7 then (0x31f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c020020401cf111e030301c038020401e0180601110501018037190c0616010609090402d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e01070204142007051c0b023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f06111108182201820901018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a18040849090136de080c030336da150318040236e31309030805020180610f0c034806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a01800838173c050700,595) else (0x1001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121060600,376))) else (if page<9 then (0x1c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a0360019708090732060436d701086001900f091f1a0f0f080201b7308503f50d290408070c0c0a0201f730e7754b20030d050a090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091012070800,531) else (if page<10 then (0x33ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300811040401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c0201807050c080700,568) else (0x2021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020201c02718180701090700019e162ef002a36818180a15690a0161480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f78040201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330a402a301be0230050402a301c0012f0807060232ff01b808030421060101c0300807031e0601329702a8040201972006022d33a95001a80711100f20051c080c00,436))))) else (if page<17 then (if page<14 then (if page<12 then (0x33ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136de1110080719060336ef1008071108060336ef1008071207071f0801594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702058f31bd3b12030b110704379903041701020c070236fb1b0a170304080708012a060903020418060a09000180010132a91d4203021010020218010308084003012001031001b32d080709071101201e023e0d0120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e090400,436) else (if page<13 then (0x4008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020503028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f00206018070020601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a0702038c0c41030436da113c030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c03091806012f8601ac01823e3e04030b074c1b0b0233af02a0071504403b0908030904140d01348401bb0b152405027c3b18111807083010151c03110d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401895b31cb01fc140b25015a200a0501c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513050c0900,496) else (0x20010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e0d0400,424))) else (if page<15 then (0x1f00f030204380601500a26262a050104872f8603a9096127060103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130b86218462002160711014903030109060810120130a20390030710041559060a0e0b0131e1010431c320200185040231b81f1104080304031e6c0a020c0a6a030231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a014001021001020220020108180201103002022020020208180202201010030140040c0f0400,447) else (if page<16 then (0x400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a0806090f09010180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418090201f62fda02019d230a030c0203020a1005020b067812012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f03020438100700,521) else (0x1bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0818110600,466)))) else (if page<20 then (if page<18 then (0x1bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c0216020109120309140d00,476) else (if page<19 then (0x24002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d020109120109160900,430) else (0x32ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf290711116007012001020840170300,510))) else (if page<21 then (0x2d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f08190400,451) else (if page<22 then (0x1fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e1026407080751190b00,401) else (0x2f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c060120200403012f8602ae441a25080a2605013b0b0234885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c291b0c00,469)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x34e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c060235af019b200a0711060140010302100202080810030120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b07042f862d4d4001920e060a180a040a100a0509100330c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030130fd727868081007050c48160911330e0120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a1d0900,507) else (0x32e102c90801884105022f86028a4020260a080807080a071f090820100231bc3702b7030732c4690282030e2a5030080301f630b801b7092008070907080a071f20110f020180403f030401c7041c18030e060232c46902850e2a5006050180470830050c060201f631c02f09172809090807019c31c054010417070908012611070f0a0f0235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04045b02a530e25f0818060b070907080a071f2010042f33ab3840152f3c07081917090c032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022f85028b01c0030532ac0107019d31910180403f05043191552b400f30060435aa202060200a060335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e06022d02bd30a2028a3f01900433030905090c017030b862184620080709070809014903030a0608130132ac0180403f09080907200900018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f291f1f1000,590)) else (if page<26 then (0x20e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f030320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040001f831c010010608061103030b01a90c0102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f0a0401f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e0729080132e90180630c10090809270901019e2f85028b5543283f070230a3028b5553180f30070231d702da063a191828172109010180400b34031e060135ec10102638051c070130b808743b110f1107090708090126260f0235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a0801713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b01702f8601b17d3e122c04030b010616360e0335f7630c10061d02010a11200b00,553) else (if page<27 then (0x8010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a010503180501040b04080304080a630e0136de0d07030403941503180425060135ba044045040434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101105022d3298019901f007080504180903200c0136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f8602ea054a04042f862d02ec1804052f86038f1b03062f8602e93103072f8602da10181805072f8602e9091e04082f862d4d4001a010180e0a1007080a26400f010180010320023e0301018001032001032f8501cd01ff140a04060202023c0301018001032008020202060202040438030101800103201030210400,427) else (0x339701046f32aa20590605016f31e938070904030809015a050c014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c09012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546250500,370)))) else (if page<31 then (if page<29 then (0x4330e570503807051b1424120b024001031002060301400103100404290400018731fa100302019d329007090189050133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0133c6225e030132ff1046030233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c2007013291186818040132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c030232a93d3112040133b8010432d7350e720e050132cf3010018304022e6f30a901c01f083a07032e319601c01f19295906280900,462) else (if page<30 then (0x56b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a030333ae4f0203019d2f8603bb1f4005020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a0702019d32e0020432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a0707290900,466) else (0x1f00c030938050101f00c0321040201f00f020401fc03091820050130a303ad02610f0501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040132857c040a04013592051a400402329118373709050601349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad70040201b430a302f210306b0602338f081863040201b40130a201b301be2a07090711013f1a0d02318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b377030334e57202032f34bd026b10050231d90187020334dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe010433df79020434b9010634a90e7801070140070110010308023e030131d901870803030233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e2f290900,467))) else (if page<32 then (0x20838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f03015a2e31ae01e0100f09011604330c0c01338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e2c0c00,384) else (if page<33 then (0x2f86028a48181818070907080a071f0d0201ff0603073105015b33b301866a0708060433b301866a0906031e070201f00f03021c0502018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b03060531d001856b01020c06040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff030204040302bc32ee0838410f060532f37c010e070218070201f00f050517050235af7c0f09031520070135ad7e0f0918011f07017131e66b0f0918060301f00f090315031d070101f00f06220402029030d102c920135d090718090233b301866a0e01051c071909011b01db762b4f0f0306210902070809010f0809070231ff01f00f0702180306170901019e31cf1623087f060201811e210303019c30b858682018071101073f0b022f8501db3001cf060a20070201ff030607110f0602019c31f8170a0707090709090a06019c30b801c0201807090801071f0b0402e833f60810040401ff060a030401ff050407180811070132f10e061c4e220e12080233856a010e130e011108022f85028b0180401f20030e080102bf30861b02cd7e06090918160a0202bf30a101bb0192060e29020f100f0901070f07020e0a070f150201e55a30861b02eb06011305090807090f0901070f091810060a17012f86028a019f08191f29070201c10707010b0e0f11080230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08024330b701a2021c050430b858682018071101073f0a03018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c01011008382f0400,656) else (0x19d2f8602f04b0403019d2f8603902b1f050231de01f00708061a060231fa171010180502019c2f8602d10f3a0507702f8602d20e0a18181007110116400d0110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d22ee902fd2902031c070302d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f03052d31d702ea6708100603081f0a012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d280603019d2f8603bb030402e05b1f0303319801ff1008020816070332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007015b5b702c31f601180a0e090712470d0232bf3e090f090f0901182f0f0b010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b0701012e2d2d34a02020501917060a0c0133c43737030235b208061032301e20080201f831ce184f040333fb0104019d32e0020432ca010433c6373007040230861b018b01c3310b090810210e022f06090f0101800103400808030134a217092048380a063109002d2e31d902d10e340e285109012f861901f16040070e0b08022f8601941e58582d04070709070809010750100101f00f03020438300700,544))))) else (if page<40 then (if page<37 then (if page<35 then (0x19d31f91a0c0905051e210207092e05070705053f070304090712070201b7182906012106037a01c0043b0a080f0f0802019b1c190703170502080a0a0201c0380728080502182006010512010908070a0201c038072e02050231a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101c00f080a1701060e05500a0101b52d31a402a4400a070721010e02410d0171329b4b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219080332ee08080511191107090f0a470a0d01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a06050101804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da01082fa002ba350a0e05052ee902e73f110709071208022f8601b201a00e0a18180709071101560d012fa00188020e01c0171809071102550c01019c32904f030230a103a3020333ae18370302019d309101ff0603182f40310900,524) else (if page<36 then (0x1fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e050534b96b020b013506032e35ab027c07050536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c040302e8338f7602070202030208070d01030137100004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060231d702e00310080720070401a33f070710050331b60108019d309b01f80303120d070302b803152a040501cb380717071251360800,529) else (0x35aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334ab08066a16050334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f040301f8070f020707020f1209012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070201872d35a4060810061a08022d33a901ff03052f33ab018d720819060334a20f31480f050401990707010712060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a1907370800,541))) else (if page<38 then (0x1f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705035b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060234860188056b07051c070301f807140d0f11060133ab01800e6a0f070210110f0a0134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06380a0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f08012d2f33cf081a025416092a0a0135aa01062d34b1771030482121370900,522) else (if page<39 then (0x32cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050131a9018d01a6300a040c0f09011604330d0101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d070134c907050c04045a34c9020733ef070f02070722070130d002b118394f2120380800,485) else (0x1ff03020c040301ff0306030401ff050408102006010565021404012f8501b338019f0a071007080901071f0908104011000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a0030101803b0200,472)))) else (if page<43 then (if page<41 then (0x2d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f020501050c101d030e070302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a26190702010710090202ce040f0f1a18060301fd16290502110960080134a2070e221917060233cb080202030306082b031e07080202a4161019070a15070302a515101905020a100502590b012e338f0818040230f301f9261907050501991629050202180f080232ee152a18100851070132ec30140c0718034e08015d01c0112e090810164a09012d01b3019d31d137080502020b04090c0331ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e1011480601019d31d8070810021e11090502120c0202e608080511190a0707090f0b0330a202d308030619030b08035b01f72f8502cc020d06290b0607090c0501ca2ed702cb07090610120e1208070c045b33c7070f1019071a0502080a0c022f8502ce040d0229050c080702d30e0a0711070a070802d306080a1807070307070907110d0330a126018d01980102050816011f0a0709070f05075d3004018d1510190702080b080701b719030b019c0d060a061207070307100502080901471101019d2fd502023801c003041f021e020711263a100101ff030204083006013291552b030101ff0302041820400700,636) else (if page<42 then (0x33d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135b2047515040235af7c070e04022ff602cf7c0c092a0601463e7b122a0901060b10160711270e0101ff03050c240501021e0202041c020208180202101020030101fc03030618050235af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af018912140c050134a2110f20411f060333ab01800187020e050333d85101930418050233846e041f04032c5b32cf01f8071107071109022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a010133830180400300,527) else (0x10100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a460b012d018834a5047740410700,351))) else (if page<44 then (0x5b34e60204348e010435b2010533cf0197070110050102d32e901b02e05b2810070231f0400712160907090f090101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f05013395010432f41f0140040201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c0701368b07280709190601124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404470400,393) else (if page<45 then (0x2c5080403053d060201e0100f09393f060130e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040101f00c03091805012ff133039220190708101509011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd0273040301e333dd4237040301e432f31f200a0709071101160b030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b97801070120060133c8160a08711f060110010308021e030110010308041c030103ab07121610050201f708060a040201f732b0020731d8170839040732a010020731f037090712050532b007080a1609071808011010020231d101fb0735095706031808020233d4130186030334d001045b34ce1f030334e8070110490500,412) else (0x3b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f19404c0a00,412))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x2020c030101800103200802020206020204040851040032ae290186320807180a070f061b0c0101f00f030204050201f00f06031805010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202a6010b029f100e06040705042810400b0101cf0e10110144060202bf080601073d3d070101f00e0105410206020f050119040633bc061103080e01050416100f0901390a0130b71b018301e0100f41010d2c0a0101f00e010918050101e01e010504084e0700,403) else (0x101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d1018903035b31dd01e0100f0a060431d501e0100f410116070310101003010180010320020e0301181b03d11d04020180010320040c510400,373)) else (if page<49 then (0x2d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e550200,375) else (if page<50 then (0x703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801012f862d028162031b0b0a26060a011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b01805a0400,414) else (0x18a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030102bc33cf07280402368b07121604020201032d30eb0c074d340c1201800c1206021007020305071003020208090107010e1d02040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b600e00,473)))) else (if page<54 then (if page<52 then (0xe01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801022d5b01862d019f32cc0710080601f62f85038a180907080a1609030c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b0084043050232ae01af02300807180a210902318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800,408) else (if page<53 then (0x2d35b602013481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d101f80e081002200f310e0a0134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c020437090201e533930221070709071101160b022d35aa02032d35a8020334e57202032f34bd026b040308080803011002060301100402020202040301038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e0208030104670200,394) else (0x80202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020035e1010101e134d50201358d01022d358b02022d35890180030102983f0402142404081e0901018901b532f3070810200a0709071101150e012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d0700,413))) else (if page<55 then (0x1ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090131cf1001f5031810101030090134a301021211051e1b01230a0131993401fc0102241d2102210a0134a30e08120f12070721100a0134ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c02040204750800,501) else (if page<56 then (0x319501cf0a201005050a01b60a20030d050a0803161217030707100705308a01c0081808050712120c0307070907080401c4230d130a1005020809031001d010080a0706032e070a03029f380705041808050909020f05050f08071b08080806080c02319601f008071805042f8501b301d728080207070211190e07030601110803051b06011106061a080612200601060b060302b61e122104045602eb0e01091006040e080703020e0604029f1e170b180601020709040f0707050b030806080205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050150020e019f11102f0907110a0202d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001807d0200,508) else (0x5001a807210f11010e080301990707081205050106120f28050401910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e1007035b32af019f1f04052ed7019a01b807183a06040198019f07180406070708020707023808042f8501b301c0172105045b30fc02cb0738061b07045b32af01b707231706045b01f72f8502d20f3a06061001c0020701a6180228040601892d018801ca2ed702d2070810200a0b061001b0300804063e010701af290a030701b6082c0308038606011b0705070601070812170703050706080a07110a0601070709070c030703021a040803020c0e021e06065b33c70102040f10021c021a0b0502840e1122040602d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e0190605330503019d30b801a0070830020f18090330e21b01833801a503100f29090430a201b101dc1d04040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d0605019d2eeb1b01bb0196310f0a100f0a03141104080703090c080302ca4603071001030b0803308d02d70a2010050a090101870a00,583))))) else (if page<63 then (if page<60 then (if page<58 then (0x2ca460307110303070331e80e0209060f021d08042f8602ca0e0810021e0a080701a21c19070307070905090401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f050331c604080304290304080903200b020702b63707040507030503070a013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c080302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de021008030441080201b728080a0e210101870800,477) else (if page<59 then (0x1e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f09100f05053801ab0d0b04191007030f05230305190f200304190f02061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f1704035b33ce0f1019070911080402d9082003050f06130f19050508060a20111006045b01f72f8502d20f41060502e12002062efd02cd2008040601b2019b1311190b060708052f8502df1f0c1103040705308a01c0200804030907080302ca3f070307100106080301d70a1a030402b329030d120204080a01870a00,544) else (0x1ff0a0e0a07052b0702019f180c1428050207080622081117070202d10806123005032d32fb01c038040432a101be2119040401cd01db0703050e10019f3b06010707080301f107030410050201f10707050b050201c80718013905036001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a61803065b33c7070f0907022f080402c93102055b33c7070f1023060502fe07180b070e06045b33ce0f101907090808042ed802ca0707083a060502d107081129050531a2070f12280505101117030502bf0611020f081107055b33ce0f1022050601e920020602d0090f1108050502fa010602ee0106100f12030632fa081002170a0606380702060c1217070307070704121e0307020509070301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e021001870400,474))) else (if page<61 then (0x1c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba150901112706020c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0070909063006025b319702bc0c0c02020f052b1201870c00,482) else (if page<62 then (0x1b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b0316070401c103111020040807042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c0050531f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707031001b01028040501bf1001b03008070907110901321404030a041007011801a83f05040107070504090f0c01050304030e1f060301a201b20e310e050502d40e2a070509030d080301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72402041f1a030201091504080302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f07027c1001ae10190205030e0e02080c0231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d1003041f110c0309040f070301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a0703301d100304050402f4040309040308030601880a00,573) else (0x70c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c020100807050120020603014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a18031e01880700,437)))) else (if page<66 then (if page<64 then (0x220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0130ff2d029d070f12280710090202bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102b329070920050202a0130f1a03020a0117090a0202d90818081007060301b1019a152b22040807018a0900,493) else (if page<65 then (0x4080202020638030170018c030c060a312308014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d33080130010124018b0200,378) else (0x1c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e0301200103100838018d0400,389))) else (if page<67 then (0x2ee050a1008053b070120010310080202020602020404380301050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103100103019d329709080402071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb0105111f1d0304030d070232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c01900700,429) else (if page<68 then (0x241d020109120109080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202432eac018b01ff11010f0708020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c01910400,377) else (0x2f85038a0203202002022018020233ab1010080401276401c016101905020b0f070b01400103200206030131d902cd04182024060201bb061f011e0502018b0201c03d0502040602110a0202a1030901033806090c0902400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102ca0106051c01110a04060c060a01960e00,416)))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then (0x1fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e410701349101031808020233d001045b33ce1f030302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f062204042e32cc08100110190710090101c01f1907030d060102af281904060e0b070131ef40020208380801990400,382) else (0x4023e030133e8040739040101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050c0f24070101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc0309034103090702019b0b00,401)) else (if page<72 then (0x8081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f03020418070104111017030e06020703021c1703020c0802018b01c1023c090503018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220023e019d0400,467) else (if page<73 then (0x1c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c1001a10400,343) else (0x20e0201291001ec030d170409100406090c016f31e0400302083802026f329002033010020233ab0104019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301a60700,394)))) else (if page<77 then (if page<75 then (0x1f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090132ab01f807070812210e01a90900,430) else (if page<76 then (0x1f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110010302083803011001030220020208182003013001023e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01014e0201fc0104142b0d08013c010237199202053919910208360502301002020c0401ad0300,391) else (0x32ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f06033801b00600,384))) else (if page<78 then (0x1fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc020121040201f903031e032006014e0201fc01040d2b0708012d31d74e020201f80304101119030201ba0e003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e070301990707080207070220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711102101b70800,500) else (if page<79 then (0x1e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e030201fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd0400,371) else (0x8021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e007110701c50500,313))))) else (if page<86 then (if page<83 then (if page<81 then (0x20020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110021e01c90400,336) else (if page<82 then (0x20201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a00e01d10300,327) else (0xe010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e1040034f301011c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040201db0400,332))) else (if page<84 then (0x284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034e301013381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401e70200,316) else (if page<85 then (0x1ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028802890200,278) else (0x1cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f202a70200,278)))) else (if page<89 then (if page<87 then (0x196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a02cd0200,280) else (if page<88 then (0x1910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019902f70200,278) else (0x6301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a03970200,250))) else (if page<90 then (0x4301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016703c10200,216) else (if page<91 then (0x1804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014703e10200,222) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df70200,203)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5868 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5868, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2810,0x19d0070028013208703881a00c2049,43,0x6d41ca822b10640294040865d2b705444ad0950718ca550caa29541016e02e039c0b080c46047457b8afa11e423a4a4e801315dc4e7853396d32db02c2c02b001008260fa81e58b072d865b145208b0d⟩,
⟨2824,0x19d006c828013208703881a00c2049,3,0x2c288b20afa⟩,
⟨2826,0xdd4e9b0494111070836013a09904382000c205e01b80c003e011,15,0x3b182c711c306ba189c1bb05f7273c0fa8a97150d2abe54444790a41⟩,
⟨4214,0x3601780bb05c02c414009f04e8264120087,2,0x83b0ebe⟩,
⟨5868,0x1a6c0db02f81760b8054826410e036,3,0x3c4446188e8⟩,
⟨1590,0x33a00f8054828013208703881a00c2049,45,0x5e8161441d82d7809d1b4030b06150b04017a00406540d3e151232f8a94150e0c6c26f8b688afa07d42bb8b7616312c0220685840e5108260f2cb6196c5160e299c93c8a8a16122904b6996d81616452c9cf0b0d⟩,
⟨1590,0x19d0054828013208703881a00c2049,33,0xf75246e3c4895314a826b24a6031b16a52c505814b0216011034394465f8a6722965b4cb6c0b0b08260f2c58396c32d8a2a2c5848a41273c2c3457d0b08⟩,
⟨1590,0xce8028013208703881a00c2049,24,0x23702d600b500ab2a22551405b80b80e7018d857d03ea08260f2c58396d32db02c2c0080a41273c2c34b6196c5⟩,
⟨2181,0x67404940ea07003201520a004c822010e031,11,0x51f07b0888511103880443139e1d7e4ca0a4e888c⟩,
⟨2810,0x37540ea05401c40d2049,5,0x16d32db01ce058e0776⟩,
⟨2823,0x19d0070028013209104381c40c2049,48,0x1e9439c05ac0b99163217a841301142b4256e4a94155f2abc55702d905f70b5e30e02ef0e811ec257e07bf0e201daa1a388560d5c00204e7853396c51a3823c84748a411d7e3c44994149d110a394457d063619502c345920cbf⟩,
⟨2824,0x1ac7ce8038014009904381c40c2049,43,0x3b848078a8b2c1c3880b010f5c236243a41aa816a04485444add08261b382c64b6d8d5c2dca2bb89cf0a6716343afc994149d110a394457d063619502c9065f805600200fa81e58b072d865b145208b0d⟩,
⟨2825,0xdd56dec1f0078,3,0x35e86b10d9c⟩,
⟨2075,0xd3667404940f907902dc1600a905002641200870400184092030,5,0xedd103632fc520939e⟩,
⟨1589,0xce8038014009904381c40c2049,60,0x10041f984f5061c120c3704b710d7a2688557c66195d71ec45444a869513263218d44df127915142a2440d8b0919ac34a86960d3e2da25b4cb6c0b0807d40f2c58388851e223afc99408e9293a5ba85920aee273c299c5208b0d2d865b1468e0b1a19b22c385880e5115f418d86540cbf⟩,
⟨2075,0x6eab4db9a212503a81c20c805802a414009904381e00e2069,9,0xede27463670b6d96d81a2e5b4ca67939e⟩,
⟨2075,0xdd566884940ea07083201600a9050026410e07803881a40cc064,11,0x3b789d18cd6161234a86960d3e10365ba89cf0cd9⟩,
⟨286,0xd4de74014009904381c40c2049,35,0x544408f15ba22c820986ce0b192db65b606ae0e5c00205b74b728aee14ce22301f503cb2158206c31a8b0e16342c40592139e15f418d86540cbf2d865b145208b0d⟩,
⟨286,0x674014009904381c40c2049,44,0x1eea4980a54123728e02a08b52962828ce5814b020e2a103445905848cd61a5434b069f16d3023c42b0545888c103618d47288afa19b22c3858d0b101a3818d8b628cbf2dd432a05920a671482452c9cf0b0d⟩,
⟨1589,0xe0054828013209104381c40c2049,58,0x5cb8e7013bc2524aeb81cd1b82570cae493dc2c4a4cd44fd091b27c83bd870d8d9c21ec43c476e8c382ce238507b08ed61c403c44856001300205b745920a671482452c9cf16db1ad035dc69594e929dc5b60b6996cc2dca34f008f16d7195032fc72588e91d7e4ca0a4e8b0d⟩,
⟨341,0x1baad9084a41f006f03501a00c205002480e0052005,3,0x2c100aa8d9c⟩,
⟨1590,0x1b4ed7b6b1c1f20d904c81c40d00500248104052005,3,0x55c6260c38⟩,
⟨2074,0x6f5b75220508083e418208003901c40de0680280124060005,6,0xb38cdb1b7a37049d593ac⟩,
⟨1589,0x70028013209104381c40c2049,53,0xd011b8233e09a2134103342068b5296052c023d8431b0155106456e0aa195422a82551c0ac07540e6c18d475f88f2265023a4a4e80102dc02bb89cf0a6714822c34b6d8d681aee2c646ae0d2b29d253b8b6c16d32d985b9469e011e2dae32a065f8e4b⟩,
⟨2075,0x6d3b645a6ece889282000a9050026412208704001e40d006102d014009203e01e00ec05c020,39,0x17980db05af03760c08740819100f83a0871015702a505450a83952e11c65718ae215c30aec226c2378a4602de150465f801300205b2452096d82da65b302180e4b21584e784e00b04⟩,
⟨2075,0x1520a004c824410e0790388184092031,50,0x2a38583188a195844a15a12b8a571cae189161136238c70e1160189e206c4278b0415dc299c6b40d771632357069696db1a5653a4a7716d82da65b30b728d3c197e392c31a90ac0fe4215c4298668273c270042516d719502904586811e⟩,
⟨2075,0xa905002641220870388184092031,31,0x5a90b140ef41c4438489d191641a4e367040d89c0109432fc520914b1a785b5cb6d8d7729dc5b60b6996cc023c5b946540e4b0c6a42b09cf0b0d⟩,
⟨2075,0xa9050026412208703c81c40c2049,66,0x7a00e6e2c4e4ab47ba136b247a52309bd91f32d643de07439423212438088608b5616d835189d213810d4c36f4ae215c912ce33b40b3818a026e3c4866b8cf802ca262858200102dba2bb85338a4122965b6c6b40d771632357069594e929dc5b60b6996cc2dca34f008f16d7195032fc725863521584e78586881b⟩,
⟨2075,0x54828013209104381c40c2049,27,0x58a8b530e251de838f89d191641a4e367040d90ac197e4e785868d3c2dae5b6c6bb94ee2db05b4cb66011e2dca32a07258635⟩,
⟨343,0x6d3b645ac703881a00c205a0248104052005,3,0x55c57f8aee⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1589,0x28013209104381c40c2049,73,0x1042172847f85ab0f3c286806208618e701b8209ac5cb8d0115982ea067c14bf033459fcb5295f92cc2580cb0296042c024d407168c4f02ae4e8c8b201551a9620c8adc15432a84551c3b501580ea8016c0988736103618d472580102dba2bb85338a4122964e7858696db1ad035dc58c8d5c1a5653a4a7716d82da65b30b728d3c023c5b5c6540cbf⟩,
⟨2075,0x1b4ed9169bb3a224a07001e40e20680308124062005,14,0xb788a310d4214c4250aee273c299c52096db2db05b4cb660b04⟩,
⟨2181,0xe0054828013208703c81c40c2049,71,0x4638866948c15161ce4b0716b21c4058087e20b561b7a31947ae11b121d2209c0b38d46176e19c466b882f02c604800b2881b2b4255c0adc95672b8e5718ae195c91d7e245899408e9293a397000816dd2d8c5b24577139e14ce290458696db1ad035dc58c8d5c1a5653a4a7716d82da65b30b728d3c023c5b5c6540cbf0c6a1e7c7288b04⟩,
⟨367,0x369db22d3767472ee0c105802a414009904382000f206803081680a004902080f0076020,25,0x5ad06043d7003e0e201d7e55c0a9408e32b8c57102bb089b08de29180b78cbf00205b18b6496d82da65b307288b04⟩,
⟨367,0xf805482801320870388184092031,49,0x5470b06311432b15a111285714ae395c3113624584718e1c22c0313c0b789c00cd0214c42b884a11182bb89cf0a671a5653a4a7716e51ca205ec31a8b191a785b5c65f8d5c14822c340080b04110a367065416db2db05b4cb66011e⟩,
⟨2823,0x66eb34619806082641200880438184082021,6,0x75f0f5c0bcc19c42f596c6⟩,
⟨352,0x8142c015c0a001f00e206f03501980c205e02d01600a004c023810407c03801800b0040005,4,0x2c0189032b0a67⟩,
⟨938,0x19bacd183b019a0c105f82f01600a905302641200870308104042010,14,0x7ee91db23aa580c1d505e6160e16ec2f58cbf1cb85b188a58e51⟩,
⟨352,0xf805802a414009904381c40c2049,80,0xffa07283d40c111350058031203aa13f447cc7bc00132d92452c72896c302f618d44078f1219f0032454995942b42571c9c093a4273c058cab395c3149035183ec08322b725718a118b5616d81a98ae20ced026e0628b6e88851b7a57244b3898a02ce335c0b28b041b385b6c69594e929dc5b940080a6714822c340b78b191a785b5c65f8d5c15dc35a06bb96d82da65b3008f0ca8⟩,
⟨352,0x7c02a414009904381c40c2049,65,0x16ae2d6850949c59372286837045cb88020ffa1bd4545073902c0352c5ab083216d81f606a313a42b721a986de95c62b8857244b38ced02ce062809b8cd702ca05bc442898a1608367000816d22dba2bb89cf0a6714822c34b6d8d681aee2c646ae0d2b29d253b8b6c16d32d985b9469e011e2dae32a065f879f⟩,
⟨355,0x6d3b645ac712503e41d40b00548280132087,16,0x2c503df87188f12295c2a08a338ed91dba29048a5939e29dc394495596db⟩,
⟨367,0x7002a414009904381c40c2049,65,0x148322dc3c148c40808023e047033890e921a2584cb1416262c4a3dd491614ba29542bfc9a08c4f1ec43b8477113191e223afc99408e9293a0040b6316c914ce452c58c8d5c0c6a394495596db11182a2c5448a8a1482270039c816302c034aca7494ee1a785b60b6996cc2dca32fcb6b8ca8023c4e78586879f⟩,
⟨352,0x2a414009904381c40c2049,37,0x16a61f8e48dc8788f752c5038c478914ae1504519c715116402de2a2c0b192ab02c0394472e0a4122964e7858696db1a5653a4a7716d82da65b30b728d3c023c5b5c6540cbf⟩,
⟨367,0xdeb6ea76f9b4ed90882433210007c83c81d40da06c030416e09903881bc092005,11,0x34046e08cf8268852fc0cd114a2d4a5818b029601⟩,
⟨73,0x38014009904381c40c2049,72,0x19b601246e08623220019c4a2790e921e843e08790e571ca63bc87570f6102de3afc994149d2d8c452caa10c4f1822055cab395712a8a5574417881a2a82010431a805b2d7a5b246b40d77273c18d80aa88322b70550c3aa0a6702b01da8b6d873602c034aca7494ee163234f0b6b8cbf1ab85b60b6996cc023c29045868aee2dc05b946540010⟩,
⟨938,0x28013208804381c40c2049,82,0x8dc05ad23fc2cd45ab022400c850d00c4007b0d0a37045cb826b032234045d40acc19f052fc0cd08e32cfe5a940b796032c0a58047150e2d00ca5b74b6301312a84313c0ab95712a22551440d1541008218d402d96bd2d9235a06bb939e0c6c055441915b82a861d5053381580ed45b6c39b01601a5653a4a770b191a785b5c65f8d5c2db05b4cb66011e14822c3457716e02dca32a00080049⟩,
⟨2063,0x5200e406f03501a00b005002480c0052005,4,0x29a2b300ad0191⟩,
⟨2181,0x20503f81c80e206f03401580a004901c00c0052005,10,0x13581ca031434045d50cdb002604c402d9567⟩,
⟨2823,0x6c8b58e24a0cc04001fe0f906d036018c0a6050026412c087,9,0x1100289e43d087c10f21de43ab88a5939e⟩,
⟨73,0x14009904381c40c2049,83,0xc8403d8dbd0f5009ac77787ff15984f28a278cf8295451b8a5f861b0334238cb52816f26a05818b029601160e37044428685101e395c7298e500754012431b081a02aa20c8adc155d2ae2304462795432a8a5508aa0815700821da80ac075400b604c439b01600c6a34ac58c8d6829d253b86bb96db2db05b4c69e16cc023c452c533939e14825af45868aee1ab832fc00816c92dae5b80b728ca8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨286,0x1b4ed916b1f5379d00cc03041600a9050026412208704001e40d806803301840a004001e00e005c024,43,0x123c4fd04c414283d587a510ec12622d585f90bdd08a827ec0c6818e01b60704ad086a62a9c54ecae395c42b8625e46768f1219ae33e000980102dba270c62014880f3e4518b6d8c2418a237d45208e51⟩,
⟨341,0x3645a6d06d0364132048,4,0x22a82b90b6c96dd⟩,
⟨286,0x6b1f3a00d906082a4140099048821c10007903881bc0d40680308140080031,53,0xf4a2bf22d58b02018d023c1a986768d0119b639b83e381321b821fc0167885810ee1fd003280102dba270c3cf91461ca210c06b40d7715cc451044608f32b92570cae2093311d02164b6716be02aa52200248c2418a2290469594e929dc5b946540cbf⟩,
⟨286,0x358f9d006c83041520a004c824410e08003c81c40d40680308140080031,59,0x129c25701ba097c2d5824786c912883a1036c87f119ae1f0c1678ce90f9635185dc811e1a561504009806500205b742ab89c30f3e10c0b6d94e91ad035dc5731144197e53b844615c92a9c5450ae195b92b8c5684ae3893311d02164b6716be02aa52200248c2418a22904b728ca8⟩,
⟨286,0x1ac7ce803641820a9050026412208704001e40e20680308140080031,8,0x1a7c04780aa96e519500124a440a41⟩,
⟨352,0x6ea769db21d6467404cc2240e006a01fc0fd07503301820b8054828011008703c81c40de06a0240100062010,24,0x1b8206784238b5619ba2b90573122c1e1a3dd07880fdd0fbc0b3c3fa0e5c00ca0040b6c888c13864dd0520879f⟩,
⟨367,0x8003c81c40dc068032814009a005,7,0x56e03538bb9031a2db06768137⟩,
⟨938,0x3645ac711808b043a1d00d403f81fa0f807803941c00da06c03441980bf05e02e816c0b00548264122087,17,0x11e01bf04438a278f191d864f8c8a10f74264c3c7c91614b2228c3944b501313⟩,
⟨352,0x3753b7cd90eb233a026611207003500fe07e83a81c80cc06082e01520a0044021c10007903881a80d00500240100062010,11,0x2b985ab0f0d02de3c4866e94ae02c034ac008088c⟩,
⟨286,0xd63e7401f00c1054828013209104382000e20680308140080031,53,0xae41b4834f86988160075439987a50e6f144e52707020a0626502898b5d16682c7257b0b0296011c3838587728ed81d0c1368714811e0a82357065f96d92dba01248bb8cbd11185b14a44137414824518728843029d253b8b728d681aee3670b6d8ca8⟩,
⟨352,0x36459d007c03c81e00e006c83401820b005482801320910438130090040,32,0x29380f109c70a272c825838b0395fa2bee57d850c0e0c1c6e37d85ab0dff15cc5af88a981552dba45dca44137414825b0cb6291461ca210c0b5e0e87⟩,
⟨286,0x6b1f3a00f806082a4140099048821c1000710340184080031,24,0x1bec5af87a60bc71dca13680b00b5f17a80478a7705411ab85b74b728ca8009232f4446148826e829048a30e51⟩,
⟨1198,0xef03f81c00df06d035817e09b,2,0x8c491d0⟩,
⟨1589,0xd3667401f00f007503801b20c906082a4140099048821c080031,51,0x4b6c9729059095c50aca0b140a078852709c70a2727aa4fb45140e371c4437d4b5d96412c4e580cb07168f2cf05984b2a96072bf257e8afc15f72bec382c994088829d853aca61914422a245dc446148826e85b0cb6291461ca210c0b5f0a41⟩,
⟨1589,0x6a6b3a00f807803a81c00c105482801320910438120080031,22,0xa7612911c1638d899416281c40581070b04da1c5218d457316d30a8245dc446148826e829048a30e51⟩,
⟨286,0x19d007c03041520a004c824410e0710340184080031,12,0x1948367008f16db2db018d46ae0cbf1950012465e8a41⟩,
⟨1590,0x1b22d3767404960ea05482801320870388120062011,24,0x29543c7c789162829dc3854b0316042db02b903d596d30822101820496d92dba45dc446148813864dd08a30e51⟩,
⟨286,0x67401f00a9050026410e0710340184080031,32,0x1e3e52a87728f1229dc385870a96d802aa2b90b698997023c0f2c31b0e51228c32fcb6b96d92dba5b94654004922ee2230a4409c326e82904b6196c5⟩,
⟨2137,0x3753b4ed9083f80f2071037813c09a005,5,0x19e19ae37045d40baa⟩,
⟨2823,0x11803d01ca0dc06c0354192099,3,0x43709dd90ec⟩,
⟨286,0x33a00f8050026410e0710340184080031,87,0x571060e845d1b12062c5b18c0101b83c0c5f9144f160e33740b788591a5634c4a7c13651b48382c8c888722938289c5030e0416ac2e5c51316412bd65af0b56167c1c0e38205e396032c0a5808b008c241ad053a4a770d772db6385826d0e291ca45b6065203cb02aa2b90b69914b109a10384410881023c5b3c4d10c402d864dd062889c329105b142a08d5c197e0040b6b96d92dba5b94654004922ee32f4520888c⟩,
⟨2162,0x1b4ed9169bb3a219007c03801b20a9050026412208704001e40e20680280120080031,54,0x9bd149c1a8c4e385dc8a272b725ae8b57963f2b8c28583fa0e211daa24cc3dd07c2059e4ca047486fd2d9e380c4d1119523324dc04e091c1189e055461c0d5c00ca0040b6491771482223069e114b147a3948218079f252a2b90b6c96dd2db65b60b6996cc⟩,
⟨2162,0x3e01520a004c824410e0710340184080031,46,0xa528ea31e3e58047728e242332505870313282ca83b5072d0872285638205e392951cb639708bb8cbd148222308a58a3d1ca42b90b6c96dd009234aca7494ee2dca34f0b6b8cbf19483670b6d96d82da65b3008f0ca8⟩,
⟨2582,0x69b849619806c02e0140099044021c07602c,5,0x7bb21d23af87ac0f61⟩,
⟨2162,0x1f00a004c824410e0710340184080031,67,0x27ac4a495d71b822164ae195c9172e2d583b38e08140c3a3c47496412bf257acb038da42c065814b0216022c022858612057c0af015dc4e089c00f5a1d4039e073e0e6c21c800816c90aae45dc520888c229628f47290ae42db25b740248d681aee34aca7494ee2dca34f0b6b8cbf19483670b6d96d82da65b3008f0ca8⟩,
⟨286,0xf8050026410e0710340184080031,32,0x294a3c4878f96011c2a3b94712073602aa1d6843f887e10e453b872916d822962b90b698a3d2d98047865f96d72db25b74b728ca8009245dc520888c⟩,
⟨1589,0xdd567401f00ea07003041520a004c824410e0710348120080031,22,0xaa8d3e1c5234ac6688d1219c433f86ce14e929dc5b6cb6c06351ab85b944460d1c291029048a58e4b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2162,0x1baace8092c1f00ea05401c40d2031,20,0x1a563448a7496db19ac5b606960ce219fc5b4c38c084d11043570b7516d70eb252204e18c51⟩,
⟨1589,0x1baace803e01d40e0050026410e0710348120080031,22,0x6958d121b3853a4a7716db2db034f4b698a3e132e18d41e5863610e45b0c9ba09c32d8a5b5cb728a41⟩,
⟨286,0x7c02801320870388184080031,19,0x34ac6890d9c29d253b8b6d96d82da634f0b660635023c32fcb6b96e51950012465e8a41⟩,
⟨1589,0xdeb6d3b645ac7d4de9b33a02050b803a81820b6054828013209104382000e40710340140080030,20,0xfb836f43d48a0d0ffe370466b8cdb19d220c84178d5c2dba270c85616db1ad05b38b5f0a41⟩,
⟨352,0x358f9d007c03641820a9050026412208703881a00c2040,37,0x16016be2f5031a95b92b8c570cae4893311d0282057311441a565af869f01551ab832fc0248cbd023c52209ba0e4b215835dca7494ee194830906ce16db18a22904b728ca8⟩,
⟨352,0x1ac7ce803e01820a9050026412208703881a00c2040,58,0xa2790dc20663b0091c10f1247a3d000e692911ee8424c9f00ea31e2452941d50e661e763d28737949c144e28187021648144c5ae8b3416392bd85814b008ee51c3838587430ed809b438a40b014ee0a82357065f801300205b946541177197a5b14a4413741482452c72590ac⟩,
⟨938,0x34d99d00cc03e81f00f607803981c00d906483041520a004c824410e040,46,0x96d92e520b250aca0b140a07885270257138e144e28609ea93ed1c6e3888b5d96412c4e5838b4796782cc25954b0395f92bf457e0afb95f61c164ca073e0df522ee52209ba16c32d8a452c2180e4b21585af85209151⟩,
⟨938,0x69b33a00f807803a81c00d906483041520a004c824410e040,15,0x382c99415f91c4058101d514ec29d6530c8a214881c9642b0b5f0a41⟩,
⟨352,0xce803e01820a9050026412208703881a00c2040,28,0x29d84a447058e36265058a071016041c2c136871483aa15cc5b4cb6c0160215815046ae0cbf009245dc65e948826e829048a58e4b⟩,
⟨1589,0x1b4ed90e9b010007903881a00b003a01b80c0052005,16,0xfb01a9867687a919ae0174368069c04e404f8aa215c62b881d9c098876b⟩,
⟨1590,0x6bd3591ac7d4de7403300d906082dc1600a004c824410e08003c81840b0040,25,0x159e08ba062c60089fb17e417185ea0b5621ec11dc2d78f4c1e9438507408a051bea00408bb96c529104dd05208e4b⟩,
⟨2162,0xce806641f00f207803a81c00d906082dc1600a004c824410e040,20,0x14084548a4e0a06144c5ae8b2095f92bd6580cb0296042c0458048bb948826e829048a58e4b⟩,
⟨1590,0x1ac7ce803e01b20c1050026412208703881a00c2040,37,0x1151289e2b9887b06361c2821c84740635217034ac39c16be1a7c05546ae0cbf00205b740248cbd023c270c62014881c960580a7494ee194830906ce16db18a22904b728ca8⟩,
⟨2162,0x3753b4ed9083f80f207103401840a004f02680f8060005,11,0x34184ef15d71b82335cadb15bc02de20c842c8ca4⟩,
⟨2573,0x3753b7cd916b1f4db9d012586643200fe058028012208804381e40e2068030812007c030,26,0x49995c511d256e06d20bb81a6234ac4390b56172e381c7040bc715c85b4c65f80102db25b74a4413742db632906120c51⟩,
⟨1590,0xd63e7401f00c1050026412208703881a00c2040,64,0x20204d9481410e91c1645e050211d8256823a047486351a561ce069f0a0d13f452705138a061c082898b20960e2bd63f0cb0396bc2d58580cb0296022c02385826d0e290c6c30906520d9c1ad053a4a770d772db615046ae0cbf1cb80040b728ca8009245dc65e811e2910270c62893741482452c7258160⟩,
⟨2564,0x3755a6cce803c81d40d9064830413209104382000f20710340100060029,29,0x11d8141c45e074088e80c6a34acb0616061acc51248a9801022ee270c9ba114b1a7c5af861c11561ade45448a80c4029105b946288a41⟩,
⟨2573,0x26612587203880fa07403901a80cc0648244110087,4,0x1c2650ac9df9416⟩,
⟨964,0x69b32ec2000ce06682020fe07c03c01c00da06803341820bf05d02c014009b04c8238110010,3,0xf109c0149c⟩,
⟨964,0x1a6cce8080038019c0cd03f81f00f0070034019a0c105f82c01400990470220080010,13,0x11d322f04b1c8d88a28078845dca44137414825b0cb62914b⟩,
⟨964,0xd3667404001c00ce06681fc0f807803801a00cd06082c01400990470220080010,6,0xa4e11f7145c0f10520914b⟩,
⟨2824,0x8743800ff075030417e0b80580280114040,4,0x1fc628a0972138e⟩,
⟨2573,0xd3667404cc19807d03e01e00ea07303901c00d406483041500a004c824410e040,35,0x3af88bc0f56236243d05138b08078842ec50692672d765904b4296512c885838b0395f92bf457e0afb95f61c1639708bb948826e8452c21810b82d7c37d45208e4b⟩,
⟨2555,0xd3667403300fa07c03c01cc0e406b03501920c1054028013209104382000f20680308160080030,32,0x27c1bb8aa19104141c567c8ec09fb0bd02f502dc0f4c0b5e28147408ebf265028346fa8cbf002045dc65e96c529104dd08a58e4b0e7042e0b5f0a41⟩,
⟨2555,0xce803e01b20c1050026412208703881a00c2040,68,0x19ac05bc4f007fd1b8218342f407f002842d6c8ec12df13f44ca04748b9916b0289c7058e08140c381074796412bf257acb0396032c0a5810b01160113f653b0a6194b9140832906ce16e222a045448ab0c381ab800408bb8cbd023c52209ba114b1c962b98024873802c034b069f0cbf2dd432a085c16be2da65b6031b0a41⟩,
⟨2564,0x21d0fb03f81f00de06c035c1920b6050026411c087,4,0x24c04c987350f03⟩,
⟨2564,0x674049622c10e86402020fe07e83e01e40de06c032417e0bc05c02d81600a80500264122087,21,0x122720702c1c8a1144e140853e09b28f3b1c1639bc98993282d405ab070b13741c9652208bb9637⟩,
⟨2565,0x69b33a024b0ce066832010107e83241820bf05e02dc140099048821c0e2068028013c060029,26,0x47486d01c160d8ca4915b6202020c881410e907021ff48bc05e80fe0476096f92b422ee52209ba0e4b21705af86e389fa⟩,
⟨352,0x67401f00c1050026412208703881a00c2040,50,0xa760e0b14084ca0502919116b452705138a061c082d605cc8a262c825838af596072d7859f07038e082c065814b0116011c2c136871489fb21701ce0b5f0ae62da65b6031b01601c9615046ae0cbf009245dc65e811e29104dd0520914b⟩,
⟨1590,0xbc838010007103401840b0030010006c022005,16,0x36a0e001ca83880cb2020441915a12a2056e4a8395c72b8c570c009842b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2555,0x1a6c07c03641900c1058028013208804381c40d006102d0100040011,33,0xc130cb22f70ad08c0112f25518aa2876b01681ce050488e8183a24cc31b0ca41b3835dcb6d96d815cc32fc00816e5195001242ab8cbd148204782158c38⟩,
⟨2555,0x33a00f807903641820b0050026411008703881a00c2040,42,0x6098bd60cb23004ad08c1d12f2551431b076b016832903980d6f1b3845108a8115122ac27ec65f80102dae155c65e811e1880314421583f207960580b6196c518705af80aa948800925b946540a41⟩,
⟨2564,0x6eab58e0f807001c40d006102d0160060029010006c022005,16,0x18262f7432c8c012b4230744bc95450c6c1dac05a0ca41b385b6cb72842b⟩,
⟨2555,0x19d007c03c81b20c1050026411008703881a00c2040,43,0x304c5eb06591802568460e89792a8a18d83b580b4194835bc6ce115022a2455857316d814081c204fd80100aae32f408f09c326e83100628842b07e40f2c0b016c32d8a30e00aa948814820124b728ca8⟩,
⟨2565,0x35e817806b035010007903401840b0037,5,0xc0117ca25e449788f3⟩,
⟨2573,0x1e60ea05b82c01520a004c822010e036,2,0x70e88bd⟩,
⟨2574,0x67404cc24b07d02400f206803080c0052005,8,0x2a22551402400b405620f2cb6196c5⟩,
⟨2237,0xce803e01b20c1050026411008703881a00c2040,37,0xe1d117a1c2039c0a0e11d023a4502863619483670a7914ec28da517c4fd8155187032fc00800490aae32f408f09c326e83100a4416e5195031441f903cb02c05b0cb628a41⟩,
⟨2555,0xd9169b44601a807503681920ba05c02c01520a004d8264110087,7,0x52a87890f1f1c2a53b8b6c16d3⟩,
⟨2574,0x6ea769db210db04041c00c105b825810e08003c81dc0c205802b814006c020,11,0x4e386e088d42b463c5c32c8cf81826306460a8d89⟩,
⟨2574,0x1a6dce803601820b0050026411008703c81c40d006102000c0050011,60,0x1be233e01cc0d02010220c8a8815b92b4019646368f031816283875f8d2b0e081c604fd8a26197e5b5c620042b1c2c4dd08a5948822ee580cb1896012c5058107148ae42db25b7402496db29d253b86b40d771266362460e863607e432f42ab8010194830906288a412db05b4cb728ca8⟩,
⟨2824,0x8901d40c105d02c415208a,3,0x3f74934926d⟩,
⟨2827,0x3753b4ed9086d81c00c105b825810e08003c81dc0c205802b814006c020,11,0x4cd46e088d42b463c5c32c8cf81826306460a8d89⟩,
⟨2574,0xd36e7401f00c1050026411008703881a00c2040,66,0x6f88cf80730340804088322a2056e4ad0065918da3c0c6058b0b1d7e1c105840d2b0e3228386c48c1d1266281031b0c24194836706b414e929dc35dcb6d96d815c85b4c65f8e5c00205b64b6e80490aae32f408f0c4029105b9462889a213864dd0b6b8ca808560fc81e581602d865b14b0196312c0238a445e8a41⟩,
⟨2827,0x6eab58e0f807002000e2068030816806e030010006c022005,6,0x499863618483670b6d96e5⟩,
⟨2565,0x6eab5e80f80798380100071034018406e030010006c022005,7,0x18d85028c2f1b3853c8a36945f⟩,
⟨2829,0xd3608743500f207503241740b805802a4110087,2,0x9478e36⟩,
⟨2565,0x6eab4d99d012588743500f805c02c012008804382000e2068030812006e030,31,0x1668038002e04485444aa282720ec20ac40988738161a281457316d8161632fc0080557197a270c9ba0c4029105b94628842b07e40f2cb6196c5⟩,
⟨2564,0x3755ac707c03800e20680308168060029010006c022005,5,0xc261b382810b6d96e5⟩,
⟨2844,0x444100071034014006c0300148090010006,9,0x1c610640994add15432a765444a87950d⟩,
⟨2565,0xce803e01820b0050026411008703881a00c2040,37,0x59a00e000b81120b1c056204c439c0e2011d028146e38a26197e004c0080ca800920478a4409c326e8452c21583f207960580b6196c52c02580cb1416041c5222f45208a0e⟩,
⟨3305,0x34d99d012584401200500180080010005,8,0xb3401c0017022413860f2cb6196c5⟩,
⟨2237,0x67401f00c1050026411008703881a00c2040,40,0x23f64cd49c08dc11b7a329c6528dc7163823a06d00761016802bcaa1950f2a2633a415881310e10281450716412c0a38a445e8013002004784e19374229610ac1f903cb02c05b0cb628a41⟩,
⟨352,0x33a00f8060828013208703881a00c2040,24,0x14085b6039c0ae415cc394472908bd07e40f2c0b000102db25b74b728ca80092155c65e811e18a22904b6196c5⟩,
⟨2237,0x1b22d3683a81b40d806482e81600a9050026c132087,8,0x13f6385877291461ca453b8b6c16d3⟩,
⟨2555,0x369db22d63e8f810007903881a00b405801b80c0052005,14,0x9607d819da1ec866b86d00d381a68aa215c6126623ccb6d8131⟩,
⟨2565,0x369db22d6385e010007903401680b0038,8,0x182a335c5ee8ced180225e460e96db⟩,
⟨2574,0xd36e8fb2ec0da05d02c014009b04c821c0f207103401840b4030,40,0x178e0f2c41900af038c1a68adc95442a765718ae18a052bf2581077588e70ed627ec0988737117a004c0080ae42db25b740aa80492d9c34aca7494ee1a7a32fc6520c242db05b4cb728ca8⟩,
⟨2574,0x33a00f8054828013208703881a00c2040,57,0x12331d72362471a0ebf183a239c47496310c6c2c2cb0083f21dc80f2c70b12951dca28708a300100aae32f44d101551ca42b90b6c96dd009234aca7494ee1a7a32fc6520c242dca28386ce16db2db05b4c51f16d71950265c0b009c32d865b149ba0c51291004788bb8a41⟩,
⟨352,0x19d007c028013208703881a00c2040,60,0x39a3cac7380b97173c20c80e306ee07961a6805a16012b725510a9d8eeb1d7e5718ae188e7140a27ec3b581310e6e28386120ca41a563670a7494ee2db63948b6c16ce1a7a055457216d3147c265c0b00cbf00260040b6b96d92dba5b946540049023c52204e18c5126e82904b6196c5⟩,
⟨2555,0x6eab4dba4007c03a81b40c105d028013609904381c40d2048,18,0x45e87190e3034ac3cb0d121b3853a4a7716db2db0055457216d32dae5b64b6e96e5⟩,
⟨2574,0x6eab58e0f807501c40d4069,7,0x34ac6890d9c29d253b8b6d96e5⟩,
⟨3605,0x6eab4d99d012583e01d40c906082c01520a004c821c0e2069,21,0xcd319c433f8a6194b91b3845108ab0e292c0a58a471b148826e834708a596be1a5834f8b750e52⟩,
⟨3646,0x6ea81f00ea03881a80d2029,6,0x6950b0919b21e583c4878d⟩,
⟨2555,0xdd567404960f8075030414009904381c40d2048,15,0x385438407381c7c2b98b6c0a0e1a7c27ec8bb94881344270c9ba16d7⟩,
⟨352,0xce803e014009904381c40c2040,15,0x2838b6c0d3d2da628f84cb89fb02c04dd04e18cbf2dae32a00248a41⟩,
⟨2237,0xd9169b41d40da05d02c01520a004d826410e048,5,0x8bd02aa2b90b6c96dd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1789,0x674449619005d02c01520a004c824410e07903881a00c2030,41,0x15b92b8c20c849987fd11d21ea05cb8e030dfa2f1c7040e5219481e7c94a8d2b29d253b869e0ae42db25b74b6d91c12332309062796d82da626884e088bd2d9845dc02496e5197e5b24b6b8ca8⟩,
⟨2096,0x37559d107d03e01e00ea07403801b80b0054828013208804382000d0058028010006c030,37,0x15b9106057186a30c1d26f43624a4e08d3271c58c45138a292c4a43c8b5d16af2c7e388870a0e211c3a3b547888e201d7e238cb6716cb229628f4b6b8d9c2db65b60b6996cc⟩,
⟨2096,0x1f00ba05802a414009904381c40c2040,48,0xab60f781f20b0b106010ac1e586fd184846548cc9486189e22f472d92951ab8397000816c90aae45dc65e8a41023c452c51e8e5215c85b64b6e8049141c34aca7494ee2dca34f0b6b8cbf19483670b6d96d82da65b300b00ca8⟩,
⟨1100,0x6d3b645a6ece883e01c007903881a00c205a01b80c0052005,24,0x898228c4d407a80fb004b06768cd700ae1a7013901412a8857184998c241a785b6cb6c16d32d983290098876b⟩,
⟨2555,0x46019807903681b00b80500264110087,5,0x144e21d83b007ac0f61⟩,
⟨3605,0xda769b41b40c105d02c0140099048821c0f20710340184080030,40,0x10e427e85ab0b97144e3a3c5e38e081c08281865f80102db635a06bb96032c0e5804af596022bf25810b20960513f638588bb8a4102aa53b8b6c16d31ca42b90b6c96dd2dca32a0024914b⟩,
⟨2234,0x1b4ed9169bb3a397712588c04522240db03e01b40d806483041740b004c821c0f20710340184060029,54,0x81b901711744ceca5512ad25ae466ca2793b81cea39cc7b20f8e03a03cac5cb8b561a8c2e785af8bd4108020c80e306ee0d3456e4aa2153b1d7e5718ae188e3140a11306120c50197e004cb6496dd197a452c72914ee2db05b4cb660ca4026200403b59654⟩,
⟨3708,0x6f5b7522240e005f81d40da06082f01740b0050026410007a03c8178080037,9,0x9e8129237044fd0a1d144e45dc520914b⟩,
⟨3708,0x3e01b40ba05802801320870388184080037,60,0x1b7a27309c089db1cf816182c205830898155c65e8d681aee3290b2096052a8e575caa095d12a8402d01e588ba2c625804b01960413f63858729114b22ee055457216d92dba01245208e151a5653a4a7716e5147a283869e0cbf0e6c20c0b6b811e1b385b6cb6c16d32d9805806540010⟩,
⟨3805,0x369db22d6385e010007903401840b4038,2,0x5028c24⟩,
⟨3806,0x37adba9d2067f44481c007503681820bc05d02dc1600a004c81c40de040,9,0x8020fda370496f8a1d144e45dc520914b⟩,
⟨2234,0x1f00da05d02c014009904381c40c2040,68,0x1b7a27309c089db1dbc26882bc05860b063b744718e7c10645718adc15d12a88550caa11547016810ac1e588ba1c2a5904b1896032c0a5810b0089fb1c2c0554008055722ee290408f16cb229628f47290ae42db25b740248d681aee283869594e929dc5b9469e0cbf19481dac39b08302dae3670b6d96d82da65b300b00ca8⟩,
⟨2096,0xf805d02c014009904381c40c2040,41,0x1c610641a68adc95442a762f20ae315c311d23b742261199189e22e83b581310e6c20c0009801022ee32f4520811e141c34aca7494ee2dca34f0b6b8cbf19483670b6d96d82da65b300b00ca8⟩,
⟨2234,0x369db22d3767444521c807c03681b00c905d02c413209004381e40e20680308168080030,61,0x59e08a8339c2e907de180233748cd92ad17e44ee0739906b1ec83e380e80f2b172e2d585cf0b5f17a8210041909c200ae071837703cb04e41a6805a15b92a8854ec75f95c52b8c5710ae188e31dba113062000132d925b7465e8a4122963948b6d96d82da65b30652013100201dac39c8a3d⟩,
⟨3605,0x20504001fc0e407103781b40bc04001d00d803c00a,6,0x16e85d40fb0200866d9555⟩,
⟨3605,0x6f5b69da6ece8881436c09904382000f407203881bc0da05e02000e806c01e,25,0xb3b0faa2e6816f8ba80ffe33e045d93351b82385475f88e311d201940080a411a78452c51e96db1ad05b60b6996cc⟩,
⟨3708,0x20503f81c80e206f03681a807400a,4,0x5be1f604010cdb⟩,
⟨3806,0x1bd6dd4e9033fa24b112082440a1c007f83a81b40c105e02e814009903881a80740300170090022005,8,0x275a36f489d832100e21fb416f8065⟩,
⟨3809,0x133092c22007a03881bc0a00300178044010005,6,0x59d8072173408543fe8388⟩,
⟨3806,0xdeb6ea74819fd12588904122050e003fc1d40da06082e814009903881a80740300170090022005,7,0x36f49c0832100e23b7816f8065⟩,
⟨2234,0xf806d02e814009904381c40c2040,99,0x16742270ce700ec30d444f9328199008542468ee10ffe1fe81c406d00f8a3b786e08e7c1c2a20c84178582037456e0a8895a12a285518aa195452a845504aa380b4056210ac4d103cb0ae415e02c3058418a0173860888ba2c823f0cb1896032c0a5810b0089fb2ca838580aa85411cb8004c03296c90aae45dc65e8a41023c5b2c8a58e5215c85b64b6e80491ad035dc5070d2b29d253b8b728d3c197e329009880100ed61ce44180a3d2dae3670b6d96d82da65b300b00ca8⟩,
⟨2096,0x7c02e814009904381c40c2040,42,0xe308320d3456e4aa2153b17905718ae188e91dba11308cc8c4f11741dac09887391060004c0081177197a290408f0a3d141c34aca7494ee2dca34f0b6b8cbf19483670b6d96d82da65b300b00ca8⟩,
⟨2234,0x1c107903681b00b80500264110087,4,0x13f6580cb21163f⟩,
⟨3605,0x7c02a414009904381c40c2040,42,0x1f80b0b079622fc85600100aae32f408f0a0e1a7832fc6520d9c2db64dcc62716c9231a462c8bb91f0117405549b814ee2db05b4c7290ae42d985b64b6e96e500922904418114b147a0580b6b8ca8⟩,
⟨286,0x3e014009904381c40c2040,42,0xe308320d3456e4aa2153b17905718ae188e91dba11303b581310e6c38548c70c4e106032906958d9c141c53a4a7716db2db05b4c69e16cc02c0047865e9177148232fc00980102dca5b24b6b8ca8⟩,
⟨352,0x6c8b4dd9d007503681800ba058028013609904381c4090031,3,0x22f44418881⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2096,0xdd56b1f3a024b05401e40e20680308104060028,23,0x1bc42f687cf0b3418dc2df88142ac0572076e8d2b0e3032fcb6b8a671524270c628867529d253b8b72898a⟩,
⟨3605,0x1b7cd916b1f4d824b04001e40d006102d0104060020,8,0x2b8a3b74aae8d2b0c6434f865f898a⟩,
⟨3806,0x6df3645ac7ce8092c0f207103501a00c204101800a404800a,20,0x5be1f3c36d863710281a68ab015442b905718ae18edd1a5632fc5338a921386314433a898a⟩,
⟨4162,0xd63e7404960f805d02c014009904381c40d0061,36,0x38a243834d15c52a8654ecadc15b6107c3b780988830117a3854612098a1b3853a4a7716db002601940080a6718a219d40b01488152404788bb80492dca5b5c6540cbf⟩,
⟨4411,0x6c834d80ea06d03241740b00548280132087,8,0x2c022c347120ee5228c3948a791156⟩,
⟨5869,0x358d9d012585c024c0d8058028013209104381c40d006102080d8060027,17,0xb581c1857e45af8bd42c08207077581c611d0004c00816d31ca42b98b6c0049⟩,
⟨5869,0x1b20d6367404960ba058028013208703881a00c2041,46,0x3ec03220f523320368069c2dda014c1e582720d3402e0adc95432a765580aaf155d2ab8556c319076a02621ce089d91561af4004053396c32d8a270c33a816029102a488bb96e52dae32a065f8ae6009234f8b6996d8⟩,
⟨4420,0x69b347c0ea06d03241600a9050026410e036,7,0x3b5094891441dac28344740e52⟩,
⟨5870,0x5e010007903401840aa038,3,0x25e46008bf7⟩,
⟨4162,0x67404960f805d02c014009904381c40d0061,33,0xcc5182a33b460e8a4e181e2f5cb7709852b8a5574aad863213143670b768d3e2da65b6082101600cea3144a440a9222ee32fcb6b96e519500124533811e⟩,
⟨5869,0xd63e9b44940da05d02c014009b04c824410e08003c81c40d006102d00e0050020,37,0xc6d209c19648ee8e671cda3af8ad08bc72306571cafc96072c263b74b0216011a5627ec38c0e16117a32fcb6b914b273c53a4a770e4b15c85b64b6e815500923090b728ca8⟩,
⟨5871,0x369db2112503c81d40d806482e81600a90500264122087,8,0x293a396499412951c3839709cf0e4b⟩,
⟨5872,0xdbded3b58fa6dcd109282380da05802a014009904381c40c205802080ec06c031,35,0x4a07300fe12bf237f4b019604109e389ca4e870411d232fc72e00102dae5b6c6b40d770ea8214c334139e1c960f2c20996c32da62b90b6c96dd02aa0124b728ca8⟩,
⟨5873,0x33a019809b04781b00c905c028013208701f00ec07003701700a0040010,6,0x1d70eeb1c960f2cb6196c5⟩,
⟨5874,0x3591a9bd37668832011c07083241740b0054028012208703080f0050020,6,0x39681281cdc39807338010⟩,
⟨5869,0x358fa6dce809281b40ba058028013208703c81c40d40680308168082031,61,0x5e51d7e181863693280cb25274b790b971c102f1cafc96132c085804b7896f02dde5684a9402df2a5c5538ae395c42b863b746958d2d197e019400816d722965b6ca7494ee0fe41f2842b88531c965b4c57216d92dba05540248c242dca32a0b7683cb08265b0cb628668273c1d504c50a67⟩,
⟨5872,0x1a6e12503c81d40da06c03241740b0050026412208703881ac082031,15,0x5274733932810c03b9472d8e1c13441c604db0e5c22964e783aa0e4b⟩,
⟨1350,0xd63e9b73a024a07c03681740b0050026c13208703881840b6031,68,0x292a4eb46de8df1209c47cc43485462650568c8ee88a3293a19507338b56172e39b475f0e8f1c102f1c70211832bf257acb0396132c085808b0089fb2d4038582c70a671ad035dc42b88530cd05b4c45d0e4b22964e7869688482dde34acb7814e902aa2b90b6c96dd00920f2c20996c32d8a53b8b7296db197e5b5c654011e⟩,
⟨5875,0x6b23537a6ece803c81c20da06c03241740b805802a0140099048821c0c205b01e00ec050020,12,0x2a5c549c4d916f21cce57e4b0209fb1d1642f4b628e4b⟩,
⟨5876,0xd646a6f3a024a10e88101c00bc05d0280134099048821c10006102d814009e020,10,0x5ab10291bd81950624159d2a4e392c994149d⟩,
⟨1350,0x358fa6dce803e01b40ba058028013208703881a00c2031,70,0xe68e93159c312055b9528175056785938cf80cc22d586f88f4c1e9426c8a9715812de82e8c5cb886a1c102f1c70215f92bd65810b0116011dd63afc994149d2de6151842416ef2dda34acb78015515c85b4c65f801300205b5cb6c96dd0092299c8a594e929dc5b946ce16db19501d504298668273c410872583cb08260478b6196c5⟩,
⟨2154,0x6d3b643a40ce809281f00f207503801b40ba05802a4140099048821c0e2031,7,0x454c76b16ef265021e8a4e8e4b⟩,
⟨791,0x1ac7ce803e01b40ba058028013208703881a00c2031,63,0x25103630cc50ddc0350aa7086301b454aca949527206a16bc18b8ec61cfa0d5465a8cb4196c3cec7a50e66113657b0b0a95f810c023a07430ee51da645804350d2b0e70212c69f16d10a8c392c1e5866810a6215c3aa0413197e0040b6196c522964e788210d7729d253b8b72898a1b385b6c654011e⟩,
⟨1350,0x1b4ed9083c81d40da06c03241700b00548280132087,9,0x14aa1e243c7c7bf0e5a1dca4a5472e0e52⟩,
⟨2147,0x69b73a024a0bc83601740b605802a0140099048821c0e20680308104060028,35,0x1bc43fe87cf172e2070b790e08178e57e430d96040d1e201ca4e870426505b5c53396c522964e78b698e5215c85b64b6e96e519500124a9415c42b725718ab015c8⟩,
⟨2147,0x1b4ed63e9b73a024a0e005e41b00ba05802a0140099048821c0e20680308104060028,40,0x275a36f48f98ce7266a335c6e08ba817542e5c417881c1c102f1c70215f92bd65810b0116011dd6218c65f8a6722964e78b6d8d681aee5b4c7290ae42db25b74b728ca800925724adc95c6⟩,
⟨2154,0x6f5b753a6e125082440a1c00a002e81700b605802a014008003901c40de06d035010406002e0140080022005,20,0x270247cc6de93a525c80c8403881321b821fb416f8e7c1344186ca4e8704265001949cf0737⟩,
⟨2147,0x1ac7d36e7404941c00bc83601740b0054028013208703881a80d006102080e0060028,57,0x62313444fa83f68f811e2a07347958b97175033e06f896011dd63afc435038807300204417881c07d410ac1e588632ac05440adc95c82b8c5710ae195c900260040b6b8a672d865b148a5939e2db635a06bb96d31ca42b90b6c96dd009234aca7494ee2dca32a065f8737⟩,
⟨5869,0xda76c874dd9d012503c81b40d806482e816c0b0050026412208704001840ac05402080e0060028,37,0x3080b64170806d01370b5e33742fb9028279417a03968f8e1eaa0d547368e6e1cee39807a615f92c0827ecb2a0e8b217a1a3ca4e870426500040b628e520a8c452c9cf0cbf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨3566,0x19d012508a444821d07003241740b705802801320910438184082021,23,0x41547ee94981bdc3a4c8140e6c1d04477473685af0bb817a02dd85eb197e3970b62939e1ca43afcb0995f9⟩,
⟨5872,0x3591a9bce8092843a2040c803801b40c905e02e81600a004c824410e080030816c0a0020,9,0xb561d1e1950b7a159d2c0e2e5c7040e52⟩,
⟨5875,0xda76c8b643a6d10e86401c00c905b82c0140096048823811008703c81c40d006102c8104060020,14,0x40e15b91750568067c06611be23d305338bc7172e3820b6e96d3⟩,
⟨5876,0x99c40a071030813c082030017808003e00e,7,0x12d023f83630ffa1fd4474952e⟩,
⟨5877,0x1b4ed90e9b73a024a0bc03801b40ba05b82c01500a004c824410e07903881a80d006102d8104060028,43,0xb7c4d916f40fbc17a03968e6d1cdc0e60b79952e2de037b848b08e9293a019400816d714ce3afcb018e042bd658089cf0cbf2c022f1c5cb8e082bf2581077581551ca42b90b6c80492dba5b9465416d3⟩,
⟨5869,0x6d3b643a6dce809282f00f206d02e81600a004c824410e07903881a80d006102d8104060028,46,0x354152a16d833b409b8c4816ac3374814102b27942ad83968f8e1eaa39b873b8e601cce42f4b7a96522bf25810b008eeb2dda0040b6b96d31ca415180aa8ae42db25b74b728ca80092452c9cf0cbf2ddc26285338c11⟩,
⟨5877,0x33a02660cc03601700a004c822010e08002d810406e030,5,0x155f2a56201c2688541⟩,
⟨5878,0x369db21d646a6f4dda4011208103900e106c03241600a8047022010e071034018408203a01c00c0050011,27,0x3c647c7105427d04ee04fd0b5619ba18903ea87d80f9e1bc43f683881a960204417881c2a1a56d8aad801014ce1cdc21583ea⟩,
⟨5879,0x6641e40ea070836019e0c904b0238110087,7,0x3e040e693ea1e56004c0081601⟩,
⟨5880,0x1b4ed90e9033fa22406082c013e08e04381c40de04f,8,0x20a83c588ea8cf80fda2ea03fe8d4b⟩,
⟨5881,0x369dac7d36e9033fa24a0cc83841b40ba0580280136099047021c0e20680308104060011,39,0x32f082711f323aa1fb41bc80812a2256e840e16f8172e5bdc8d88ebe22f4460c65f80102db65b4c45d015529dc394857216d92dba5b94654004922964e7821583ea2c06584cb039601⟩,
⟨5882,0x1b22d63ea6c3320ea07083681b00c904c823810e04e,23,0x2e34a0514bd276e52a8a2793ca1d803e38b7b93ea1e023cac5cb96dd29dc3948b0316552cc25804b291604⟩,
⟨5883,0x33a011e04c825c10e061027810406e011,5,0x5f707a017a075f04c4⟩,
⟨5884,0xdd4e6884cc11e04d026412c08803081780b60500278104070037018007c022005,9,0x5af1eb41584313835d010217dc1bb83ea⟩,
⟨5878,0x1b4ed63e9b73a026612503681740b0050026411c08703881a00c205e02d810407403801b80c0050011,47,0x2542d795b91d8c207065d16f8209417a0b7e16fb2df254b8b7b09a200205b5cb628d681aee1cdc2a314ee2db610ac1f516032c265804b2916042df45bd4729114b273c299ca4e815515c85b64b6e80492da65b946540cbf⟩,
⟨5878,0x6d3b58fa6dce809281b40ba05b02c0140099047021c0e206803081780b604101c00c0050011,45,0x1ba036e0ddc5d4008110385440adc95142abc5574aad889b11f6186c3fc16f62df4150400980102da6304421583ea293a5bd438216d70a8c53b8b6d8cbf2650394857216d92dba055402496e51950452c9cf0a67⟩,
⟨2154,0x6b1f4db9d012503681740b6058028013208703c81c40d40680308104060028,67,0x2d5841390cf19ae1be83ff87c52d9e43a443509a20b5e20bc40e061b013a56e8aaf95282a225438a86951301020e60b7b160e2c045bd46160c2a122c5274382132800205b5c6b40d772da610ac1f503cb2dda3b7453388630a8c22e87290ae42db25b748a5939e02aa01244c50d2b29d232fca7716e519505b6cb6196c5⟩,
⟨5878,0x1c40d0067030810407803801b80c005e011,9,0x15b92abc207031207ff0fea299c21583ea⟩,
⟨5880,0x1ac7d3683d01c00da06082dc1600af050026411c08703881a00c205b0280104060020,37,0x65d2b422e8c63295ba172e2c1c40e0f2b289e352c0e80e6a20aa3c5496f80130020299cb699604295437c4b008e521d7e32fca7716061dd62b90b6c96dd02aa0124b728ca8⟩,
⟨5881,0x6d3b58fa6dcfe85e01c00da06082e816e0b0050026411c08703c81c40d006102080dc060011,46,0x9d691f41b82340440e15b914e45578ab0861b13441fb47f196f82dec36184ec0a70128833e06f88cbf1cb85b5cb6d8d681aee22e8a770e5222963b744c50a6708560fa875f96011dd62b90b6c96dd02aa0124b728ca8⟩,
⟨5884,0xb004781c0080030816c0a004101b808003e00e,5,0x5830cba0d742fb860a⟩,
⟨5881,0x369dac7d36e7f73a024a0bc03801b40ba05b82c014009904381e40e20680308104060011,34,0x3fe87ed172e39c873985e82df8268840e061b2b4056e8aaf952e2a205444a86808107305be4474949d00205b5cb6e939e2da63b744c50a672dca32a021583ea⟩,
⟨5885,0xda76b1f4db9d012503841b40ba05b82c0140099047021c0e20680308104060011,39,0x47cc8d88cbc1f7a39b08ec05e806ee0204a8895ba10382ea067c16fa1be232fc72e00102db65b4c45d14ee1ca4452c9cf042b07d43afcb0996011dd62b90b6c96dd02aa0124b728ca8⟩,
⟨5886,0xe006d81fe0e106082e016e0b0053028012c036,5,0x131d23e623489d29335⟩,
⟨2154,0x358fa6dce809281b40ba058028013208703c81c40d40680308104060028,57,0x624135026b073e0dc12dfc20bc40e15ba2abe5444a869513010239d01cc16fd12c432f8b7c96312c023bac75f886a07d410ac1e596ed1dba218c39b85461a5632fc032801014ce5b0cb6296db29d235a06bb898a11740554a770e5215c85b64b6e96e5195001248a5939e⟩,
⟨5869,0x3c81d40da06c03241700b00548280132087,10,0x7bf0f12251e52a8b0316011e3e38907728e52⟩,
⟨2154,0x1ac7d36e7404940da05d02c014009904381e40e20680308104060028,15,0x1c6043516d72dda055457216d92dba0124a7716e51950452c9cf0cbf⟩,
⟨5881,0x19d012508a444821d0bc83801920ba058028013208704001e40d40680308104060029,24,0x5be1f3c30d86241bdc1b9036803cb0d3402d0ab015442b905718ae180652d865b144c50131002023a4994149d⟩,
⟨5885,0x6d3b643a6dce8092845222410e83801740b0050026412208e04381e40e20680308164082030,13,0x16f31bdc394857216d92dba5b9465400491d7e4ca0a4e95f9⟩,
⟨5878,0x6b1f4db9d012503801b40ba058028013208e04381e40e206a0340184082030,51,0x1f787ed82df2df05bd805b03ea08560f2cb7e8d8613b029c0aa089440e8033e06f88e5c00ca0040b6196c5273c394875f8edd13141d9cb7c96032c085804775932802aa2b90b6c96dd009223a4a4e8a6710d45b6c69594e929dc5b946540cbf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5872,0x34db9d012503801b40ba0580280132091047821c0e206a030816c082030,40,0x5be26c8b7a07de2a5c17a07ed96f0172e39b47370e041bdc38205e38cbf1cb801940080a67273c5b4c72916012c0657acb0115f92c083bac994149d15c85b64b6e815500925b946540398⟩,
⟨5872,0x358fa6dce809281c00da05d02c014009904381e40e206a0340184082030,35,0x5444aa2808001680fa821583cb2de00e60b7b0edd2df2580cb0216011dd64ca0a4e801014ce5b0cb62898a15c85b64b6e8155009221a869594e929dc5b946540cbf⟩,
⟨5878,0x19107903681b00b80500264110087,4,0x13f6580cafd95f8⟩,
⟨5880,0x358fa9bce809f81c20da06c03241700b0050026411c08703c81c40d006102d8104060029,44,0x169646e09f4140e0b5e2d585db165c2caa3518038007206aa5be8b011601105e087426895b82a2254a0aa195452a8402d002a83ea08560f2c7338541197e0040b6e8a672d865b14b7b0e5229dc5b946540cbe⟩,
⟨5885,0xda76c874db9d012506401c20d805d02c0140099048823c10e0710340184082030,41,0x15b92a54209c18505c60b8403685ab05af19ba40ac81413ca1fb63e381aa8f55178e39b885e868f1cc032fc72e001014ce5b14b698e772c025948b020f611ce2394857216d92dba5b946540049⟩,
⟨5887,0x1b4ed90e9b73a024a0c803841b00ba058028013208f04381e40e20680308104060029,12,0x2a22551404000b407d410ac1e596fd07300040b6196c5⟩,
⟨5872,0x1ac7d36e7404940da05d02c014009904381e40e206a0340184082030,33,0x15462b9002d076e83cb2df0399cb7f96f01a5632fc0080a672d865b14b5e96db29d22628b69886a2dec394857216d92dba055402494ee2dca32a08a5939e⟩,
⟨2154,0xd63e9b73a024a06d02e81600a004c821c0f20710340184082030,51,0xdb80e48398125e3d305cb81c50656382034d03cb2b8a550cabd95672b0254ec02a805d00a656e0adb95b604e220f85980d2f1a5c3400b7816f6026221a8729015515c85b4c00980102db25b740248a672d865b148a5939e29dc5b94654098a⟩,
⟨5872,0xda76c8b58f9d012503e01d40da06c83201600a9050026410e08003c81a0082030,24,0xb6417a02d7956023ba27e87ae15c81c36388075f8916265023a4a4e916018705b148a5939e2db653b84c50e51⟩,
⟨5880,0x69b33a024a07903681b00ba05802a4140099048823810e08003901840ac05402080e0060020,27,0x189018485c201b416bc4fd0ec623e639f465a0cb606aa3998708100900205b1445d0e242dec39448a5949d26503b4c9cf0cbf⟩,
⟨5887,0x69b347d9d011208101820b0047021c0e2068030814008203701800a0040011,15,0x41508ea86ff0fe017a01c403761a96020440e150d2b6c556c0080a67⟩,
⟨5888,0x1ba9d3667404941c008883841b00b0050026410e08003f01840bc05c02080dc060011,13,0xb0a0b5e165c04e93a52a503704a87151300205b148a5939e⟩,
⟨5889,0xd63e9b347d9d012508143801a80b803841b00b0050026410e07103401840bc05c028010407403701800a0040011,26,0x66e87220fb01bfc3d9038801025c0073e082f103801940080a672db635a06bb8d2b1a7c53a4a7716e5195032fc7288738⟩,
⟨5889,0xd63e9b33a024a118089044221d0e006a01c20d805d02c81600a004c823810e07103401840bc05c028010407403701800a0040011,34,0x86894b5245852a87340ebe21d217a02d7837601020274ab015112a5056ecadd15b72e025bfc71b89a1197e004053396c529dc5b946540e3622964e787288738⟩,
⟨5880,0x6b1f3a024a0bc03681b00ba058028013208e04381e40e20680308104060028,68,0xa8e36c82c7148c1d8c470c9d20d461b7a16bc41789a6013a56e4ae895282abc5570aad9561113623ec30d89a82e020f2cb7c00102d865b146b40d771174452c77296032c0c4c4cb0096ae2c0438907288edd2ddc26284978a67177c30a86160685123623a06958d3e29d25b6ca4e93281da653b8b728ca80e7021a89cf0cbf⟩,
⟨5880,0x358f9d012505e01b40d805d02c014009904381e40e20680308104060028,47,0x5c0004083cb1cdc25247ee8a6b245433747ba07221ce80e60b7c0685185830a85df091b1cb8004053396c32d8a5b6c6b40d771a5634f8a7488ba22963b9447416031c483944a4e93281da653b8b728ca80e7021a89cf0cbf⟩,
⟨3709,0x6b235379d012504701e40e106d03601740b00548280132091047021c0c2041,17,0x5af1d8c045073e8b56196832d87a50e660d1e32fc00816c52dec39448a5939e⟩,
⟨3709,0x6a6f4d99d012505c028011c08803c81b40d805d02c0140099047021c0e20680308104060028,33,0x11d520a81bfc3f805e81342352c1c403760c36207004083ea08560f2c73e80102dba5b946540a672d865b1447416031c483944a4e93281da61ce09cf0cbf⟩,
⟨3709,0x358f9d007c03681900ba058028013208703881a00c2028,48,0x10210ac33c03cb1ce439b87ee922a1ee839d01cc0e7d2ac05440adc95282b905718ae216f82c06389077296f015cc3970008004914ce5b0cb62914b273c34ac69f14e929dc5b9465f8e510e7021a818b8d9c2db632a0821011e⟩,
⟨3709,0x1ac7ce803e01b40ba058028013208703881a00c2028,23,0x58a88a98e360a8c4a5473e8e510e70452c9cf0d2b1a7c21a818b8d9c2db6410808f14e929dc5b946540cbf⟩,
⟨5872,0xda76c8b58fa6c12503681b209904001e40e206801c00c0052005,19,0x33b42270cd700ae1a701391544113626a0ae315c40c6a1d9c474949d22c030e0b6d8131⟩,
⟨5880,0xda76c874d817003881a00c20500268104074030,8,0xffe1ea466b87d5104e20bc40e0a67⟩,
⟨5889,0x1b4ed90899c41a17804001e40e206802080c0052024,8,0x14d61bb466b869a0e86550c4c508e9⟩,
⟨5890,0x1ac7d3667404941700a003801b40d806402c0140099048823810e0710340184082030,26,0xb7c0bd416ac3d307a5061b2dec1a387258d5c2dba299c8a5939e2db634ac69f14e929dc5b946540cbf15cc0124474949d⟩,
⟨5891,0x49417008803800f207103501a00c204101800a4022005,12,0xe20b7caa0821d045a02d002a80b607d410ac0328a67⟩,
⟨5892,0x6b1f4d99d012505e01c00da06402c014009904381e40e20680308104060029,39,0x2e78b7e0b970bd039c073683982e041a381e597032a60543cadc159f2aba5c04474949d1ab85b74b6196c52db604c4b78001015cc012476e898a14ce34ac69f14e929dc32fcb728ca8⟩,
⟨5893,0xdd4ed3b64210006c030416e0b0050026412208703c81c40d0061028013c09a030,7,0x21c899a89fa1bfa32fc0080e4b⟩,
⟨5893,0x3753b4ed90ea6f4d99d012503c81c20da06c02c0140099048823810e07903901c40d006102d8150082030,41,0x5b20612170806d05af0bd03f008ee087213f447cc70816f511d05c1465b0bd406aa2d585cb8f4c1e763d2874696f611741a3c7258cbf1cb80040b6e96e51950299cb62914b273c26286088cbe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5894,0xd4de6881c20d8060828013208703c81c40d006102080c0052011,23,0x3f1480811b121d246e02d78b5600e001c81aa821d2a22551405a005507d410ac72e00102dba5b94654114b⟩,
⟨5895,0x1ba9d3667401fc091047821c0e206f030816c09e02c,6,0xa9a09b21b821ea45d507fd⟩,
⟨5895,0xdd4e9b33a01c00db03841820b8058028012208f04381c40d006102d813c08203601800b0040018,22,0x1ad81bc0c025450a970dc12b6c56f040e17072dfc23a0009801018220e607388e740c1417a07368b9e⟩,
⟨5896,0x69b33a0091047821c10006102d810407c03801800b8058020,6,0xa97155b136418903d487e6⟩,
⟨5895,0x358f9d012505e01b40c805d02c014009904381e40e20680308104060029,51,0x56ec40e03670ffa1b40b8407b82e0e58c45cf07de2c022e5c9570f611ce039b8738839811745c143478e4b07965c18b8216ee1dba1504b6e96c32d8a452c9cf16db1ad035dcb780d2b1a7c53a4a770cbf10d4262853396e5195000405730049⟩,
⟨5896,0xd63e9b33a024a0b805001c00da06c03201740b0050026412208703881a00c204101c00c0052027,11,0x1fc04d086d00c4639b8474868e2e0452746ae0a67⟩,
⟨5895,0x1ac7ce809281b40c805d02c014009904381e40e20680308104060029,50,0x3d487d80c36335c0e30ba80ffa20bc40e0b9e172e3a3434797082dec0b381e582720d3402d0ab015b92a8854ecae415c62b865c1c57300132dba0124b6196c522964e78b6d81312de034ac69f14e929dc32fc435098a14ce5b946540010⟩,
⟨5896,0x4481900b802f81740b0053028013a09104702281100710340184082030,9,0xd4b20a820707ee8bd420503d3079d8cbf⟩,
⟨3144,0xda76c874d99d012506402f00e006d03601920ba058028013208703c81c40d006102d8104060029,36,0x1bd840a08c192ae1cda39b8b840e781d26312070203cb2bd6581cb8196032c045804a8795b82a523bac75f97012650527465f8e5c14ce5b0cb62939e1a7c04c40080e52⟩,
⟨5896,0xd36674049419007083241740b0050026412208703901c40c205b02a0104070029,25,0x2df2a4e17b42fe030b0b7a0c242e100da0b5e40a03ef05e8255c0d547368e6e1cc0399c347806500205b1469f0c11⟩,
⟨3144,0x1ac7ce809282f00da05d02c014009904381e40e20680308104060029,56,0x23e632ec4fd1010236243a431205af2c1c1f9803803552c0408b410e84d12b705574a8895282a865514aa100b400aa0fa821583cb2e1032f862416ee1dba1504b6196c52db635dc45d16f61ca45c1cb780d2b1a7c53a465f886a1314299c00814ee2dca32a08a5939e⟩,
⟨791,0xd63e7401f00da05d02c014009904381c40d0061,65,0x7b808a816f42e10ced062216bc66e90280fbc4f289570f941f1c39b47370e771cc042f4733868f2df25948b0196042c02014c02b83cb103c09c805a15602a8854a0ae415c62b883120b7b0e522e0e5bc00988e7d1a5634f84350317197e004053396c32d8a452c9cf104229d253b8b72898a1b385b6c654011e⟩,
⟨2154,0x1af6d4de7403200db06c832416e0b0053028012208e044021c0c205f,8,0x37e4f483070f4c1c10004c0081467⟩,
⟨2154,0x6ea7645a9bce805e41b60d9064830416e0b0050026412208e04382000c2058028010406e031,28,0xc1c3cac2f081cd2c2657d8435095c10b84e046de8c5d0cb2196065f801300205b80b6e96c528ce19a072595c92b42571c8ab8ebf⟩,
⟨2154,0xdd4e9b73a027e0bc836c1b20c105b82c0140099047021c0e206102c010406e031,36,0x25b63c54a198b8d039a41686f8968f2cc23caca0615f6172e2d585e38b9e16be2f504350d5c002600405338e4b0796104cb6196c52da62b90b6c96dd2dca32a00248ebf⟩,
⟨2154,0xdd4e9b73a024a0bc836c1b20b0050026410e0710308160082031,35,0x19645cf060e172e06fc7380e771ce821a899408e9293a455c00980102dc0299cb5e94670cd04e7872583cb08265b0cb6295a12b8e5b4c57216d92dba5b946540049⟩,
⟨3144,0xd36e74049416009b04781c00db06c02c014009904382000e206102c00f807603801700a0040010,28,0xcb218387040bc70bc257e4b0996042c025bc499408e9293a5b808a5939e28ce392c1e596c32d8a5b4c57216d92dba5b946540049⟩,
⟨942,0xdd4ed3b643a6dce809282f20f206d82e81600a004c821c0e206102c0104070031,43,0x1c101d70eeb2c0657e0b790c482dde21a857216d3197e5b5cb6c96dd2dca32a00248a6722961d5042b88530cd04e7872583cb08265b0cb62954e2a5c0b7cae187ca0fe434fc03280102a505710ad095c7⟩,
⟨2170,0x6d3b58fa40ce8092823c11c07c03801b60b005482801320870388184076031,35,0x17245ee843b0a8815802d784770bbe58547ae07eb15203b547100ebf252a221899408e910f4527465f96e519505b6c62787f20cd04e7872583cb08260478b6196c5⟩,
⟨1611,0x67402380e1068030416e0b005482801320910438184076020,6,0xafc064b1daa388065f8e4b⟩,
⟨3144,0xda76c8426c0b6054829c10e07901f00e006e032,5,0x94419f01b1878906ee⟩,
⟨3709,0xd3604d824c0f207503401700b60580298140099048823810e03e01d80e005c028,16,0x382124068384c4295439903910f742c4e57e07a600130020392c7438738⟩,
⟨1611,0x369db21d36674026c12608e03c81c20d906082e81600a004c821c0f20710308104076031,34,0x73095fa025058a495708601cdc39f4624089b11d0192c5731157196632fc00816dd2dca32a0024914b13141fc842b88530cd00f2c20996c32d8a5b4439c0754⟩,
⟨942,0x1b4ed63e7401f00ba058028013208703881a00c2031,77,0x85902de3f0066e8641196a1c885cf10091e9831205ab0b9710c0226c0938e8d2c5023a08f995f81c2058105730e1c1db03a1830996ef0c96213c43d07382da20eb8a9402df2a5c5538a9d95c42b8634b476e8d3f197e397003280102dba0124533914b29dc35a06bb898a1848313c18b8d9c2db65b9465407540fe41f2842b8668273c410872583cb08260478b6196c5⟩,
⟨942,0xd63e7401f00ba058028013208703881a00c2031,50,0x55b8ba115942f7460e96ee2b8a5604adc15b6172e2ee07040bc71cb62b90b6987181a7c2cc06978d2b075c392c1e58754082632fc72e16d72db25b740248a672d865b148a5939e208453a4a77098a023c309062783171b385b6cb728ca8⟩,
⟨1555,0x369db21d6469b432017006482c0140091047022010e0710340184082030,12,0x19ae2db05d40b56172e20bc40e0f4a1c102f1c53396d3⟩,
⟨1601,0x19d013386442800db06082641220870400104070030,12,0xb6416bc2fb8e810bc2580cb0995f82bec5b144749328⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨447,0x369db21d36e7404941700b005001c00db058028013209104381c40d006102c0104070030,26,0xdf860e1cee39d032c86131c102f1c32093280d24527400980102dc0299c9cf14672da6394857216d92dba5b946540049⟩,
⟨1611,0x1ac7d36e7404941910bc83841740b0054028013209104381c40d40680308104070030,41,0x3141038014c0e305c204e41a6809885af10c6201c26e16412c0657e8afc05410026004053396c522964e78729153b2b8654a0ae215442b725718ab015c822ae2b90b6c96dd2dca32a0024868f⟩,
⟨1611,0xda76b1f4db9d012505e41b60ba058028013209104381c40d006102c0104070030,23,0x5bf4309864b2dde455c0df8cbf29dc394857216d92dba5b9465400491a7e5b6cadc95c62b42571cab015c8⟩,
⟨2170,0x24a10285802800e004001bc0d406102c0140082038018008001e005,14,0x31205f70f9e06d416f839511d2188c32c949d00260194a838388⟩,
⟨3709,0x6d3b643ac8d4d85c01c20c905c02c01520a004c821c10007103781a00a0030,14,0x4138cd716ac2ea09f40b971f283c04b2a0edb1dae4a547291157⟩,
⟨1611,0x1b4ed63e9b73a024a06d82e81600a004c821c0f20710340184082030,46,0x38208071dd6580cb1f88631cfa455c43d081c010202d01f5042b0796192cab015a12a2056e4aa215c82b8e5718ae18edd1a7e0040b6b8a672d865b148a5939e2db626286120c4f2da6394857216d92dba5b946540049⟩,
⟨1611,0xd63e9b73a00f805d02c014009904381c40d0061,57,0x16b226f83b5ca42871829004e908ab8dc1027452749c08d86183207144748bdd14b025e460e890e2ddc5714aa1953b2b7056d8ade083e1a56192c5720cbf00260040b6b96d92dba0124533914b273c4108a7494ee1ad035dc4c5011e1848313c18b8d9c2db65b9465403ae⟩,
⟨2111,0x6d3b643a6cce809282800f8070036c1600a004c824410e07103401840b0030,28,0xb6417dc2d785e81d023cd47101295107e1ce031a86230d24392c65f8e5c0020299cb6196c5273c26286ce0ca8023c23a4994149d⟩,
⟨2111,0x369db21d3667404942050b8058028011007c03801b60b0050026410e07103401840b0030,16,0x10f4207004083ea08560f2c41f801014ce5b0cb62898a1b3832a008f0d3e⟩,
⟨2147,0x34d99d012505002000ea05d02dc1600a004c824410e08002080e0060028,15,0x16c84fd05af0bd01ca4b1f8e811d04387476a8e202d8a4e787258738⟩,
⟨4032,0x1b4ed90e8f832214009b04001820b605802a4140099048821c10007902080dc060020,17,0x10930f8631203e788a40c4827e88f98e372c82589cafd15f82296262872596ce⟩,
⟨2147,0xda76c87537a6cce809282e014009b03841b20ba058028013209104381e40e20680308104060028,25,0x7fd10381fc05cf0e6e172e3d307468fc01342186c4740863197232cc65f96dd2dca32a0533939e1314392c3478738⟩,
⟨2147,0xda76c87537a6cce809282e014009b03c81c20ba058028013209104381e40e20680308104060028,28,0x16ac5be07a50b9e1bec2e5c4d08e8d0c3658a0afc08e82c083a1870e081e10c61ce065f96dd2dca32a053396c522964e78725868f⟩,
⟨2947,0x1bd6dd4ed3b643a9bd3667404941700a004981c20db06c82e81600a004c824410e071034018408203801b00c0052027,38,0x300880b0fcc370436896fe19f05904b188f312bf457d85c18e0e28182e5c5ab0b9e16be17a040e0e821d7e0718474001300205b74b728ca822964e7865f0e4b0ddc32cc65c8cb8⟩,
⟨4032,0x6d3b643a6c0a002000f2071034016008203701800a4040005,2,0x31a861b⟩,
⟨2147,0x1bd6dd4ed3b643a9bd3667404941700a004d825012607903841b60ba058028013209104381e40e20680308160082030,24,0x1c1c57e45cb9604173c207840e0b83038c3f0034d013110c6004c00816dd2dca32a0533914b273c2628725868f⟩,
⟨1679,0xdeb6ea769db21d3667404941700a004d825012607903841b60ba058028013209104381e40e20680308160082030,36,0x166840ac5cf0b5f255c207073701c61e7e399c7468fc00d3404c4afc87382c085bbc40f10bd22ae2b98431868f1c9632fc00980102dba5b94654004914ce452c9cf098a⟩,
⟨2147,0x10006082f816e0b00548280132087,6,0x8f9963f1c3a3b548a58e51⟩,
⟨2947,0xda76c874d814008702000e206f036810407e037018004401e006,7,0x335c5d407d8036a1ee01bb0388⟩,
⟨791,0x6b1f3a00f805d02c014009904381c40d0061,59,0x32e44318e1c11d02e0c4fd06240fcc39441c40738105e207004080b407d410ac1e5868f107e5580ad095102b725510a83954e2a765720ae395c62b86572476e8d2b1a7c192c1d70c24189e0c5c4c50d9c1ad053a4a770d772db632fc00980102dca32a0533811e2d865b149cf1042⟩,
⟨942,0x69b334424a07903801920ba05802a414009904382000e4061028013c08203b01700a0040010,28,0xa8854b85eb959d0b92196421e06060ac0313c1d685af08ee454c7408e1418703b587100e1c265023a4a4e8cbf273c39481e596c3⟩,
⟨942,0x1b4ed6366884940ba05802801320870388184082031,30,0x9488ed71cb2455c1d70b9e1732382072d94f41af832fc72e0a672296394857300490ea81fc8334139e10962194b6896d32db00f2c20996c3⟩,
⟨1611,0x1baadbee9b33a024a07503801740b0054828013208804382000f206801e00ec07003101700a0040010,24,0x22257106b50560183a35981d685af18703624a758e811ec222207100ebf2650228ca4e8010273c0f2cb6196c5⟩,
⟨1611,0x67401f00ba058028013208703881a00c2031,40,0x10c058a073396042bf037f074310bd22ae192c5848d2b2dcc0eb81e58865109619a042988460fe41d502098cbf1950299c08f16c32d8a452c9cf10422da234f8b698e5215cc5b6018b8049⟩,
⟨1679,0x1b20d6367404940f207002e81600a004c824410e0710308104060028,35,0x568432c955f0c0c2e782d905f7173217782d786921c1030e0765113b1cb61c7838e0738197e397053396c522964e78b698e5215cc5b60024932811e423a4a4e923e⟩,
⟨2144,0x1ac6ce8099c4080db06082e81600a004c824411008704001c40d005002080c0052020,17,0x7e50db8268434d082f1064190430d95412b6c556cb6996d811e423a40988010⟩,
⟨2947,0xd6368f8320170058028012208804382000e2068028013c074030,6,0x3f287fd105e20c8b6996d8⟩,
⟨3580,0x1ac6ce8099c2800db06483041740b0050026412208704001c40d005002080c0052020,21,0x6240fcc1b90368069a2a8656e05c18b991c102684320861b2da65b60729132811e423a40988010⟩,
⟨2144,0x1ac6ce8099c1b60c906082e81600a004c824410e08003901c40d005002080c0052020,27,0x33a822287e61986015c37206d00dc420bc34e02720d3456e4aa1955e2aba37f04300d3e2da65b60729132811e423a40988010⟩,
⟨1601,0x358d9d012503801b60ba058028013209104381c80e20680308104060029,27,0x4e8aa186ee2aba072c3208f2b1c1039c05cc8b9e17a8218034900130020299c9cf0e5215cc5b6002488f211d23afc994149d⟩,
⟨2144,0x6b184ce1900a002e81600a0048822010e08003881a00a004f02080c0052020,17,0x6240fcc1b90368069a2a8656e05c189a10c365b4cb6c132811e423a40988010⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4411,0x1b4ed906b1b3a024a07002e81600a004c824410e0710340184082030,47,0x33a822287e61986015c37206d00dc420bc34e02720d3456e4aa1955e2aba556c4300b9e1bdc2e64b0196042c02382077596f622ac1904098868f0020299c8a5939e1a7c5b4c7290ae62db001246be14f4265023c8474949d⟩,
⟨2111,0x369db21d3667404940f807003641920b0050026412208703881a00c2030,31,0x16ec7e005af0e703a0476b160222a6454841f95602b425440adc95c82b8e5718ae1891b18700040533811e2d8a4e78a7a08e9265052746ce0ca8⟩,
⟨4411,0x1b4ece803e01c00ba058028013209104381c40d0061,36,0x173c21805cc955d1c105c046f716f92bf204c4b0196042c021ce077596ef107e367089d8cbf002032a0533811e1a7c5b4c7290ae62db00c5c024864b29e84ca0a4e9042⟩,
⟨5871,0x17907002000e2068030816006002000e8050022005,5,0x3022a5018d8ae20070⟩,
⟨5872,0x3755b4ed9085e01f00800340160082037,2,0x48b0d9c⟩,
⟨5873,0x1a6cce8092843a14005d028013809604382000e204101b80c0040011,14,0x7de8e720bd01fc02fb87f513f426841f0861b1cb823c82d796c5⟩,
⟨5874,0x369d9d007c03801740b0054828013208703881a00c2058,58,0x5d081b507100e0032c808110640c5418115a12a2056e4a9415072abe5578aae155b2de25bc0b77962500e038d02d790f108ee4a447ae0e141dac388065f8013002032a0533939e2da6394857316d8062e012432594f411d23afc994149d208410ac1f503cb22765b0cb62811e⟩,
⟨5874,0x1b4ece803e01c00ba058028013208703881a00c2058,31,0x21e841900812b705574a8895a12a865514aa080b80e705bc80080a671a7c5b4cb6c03170c9623c8474949d208410ac1f503cb22765b0cb62811e⟩,
⟨4411,0xda767401f00e005d02c014009904381c40d0061,39,0x1ea403883881064087404095b82a22550caa280b600aa02e039c0e1c18705bc81f5042b079644ec994149d197e0040533811e2d865b149cf10422da6394857316d8062e012432594f4⟩,
⟨1677,0xce809281c20d805d02c01400990438184082021,5,0x3cb0d1a0fa8b6196c5⟩,
⟨5874,0x8c01e40ea07083601920b00548280122087,3,0x4a4472c8e5c⟩,
⟨5885,0x1b4ed90eb181c20c105d02c0140099048821c10007903881a00c2036,40,0x2de21645ac0cdd20564f289570f8e1eaa5bf85cf0e6e1cee39d05cc8e601cce3820b2095f92c625814b0216011dda3afc474001022965b4c72916541d1642f48ab8ae62db00124b710ca8⟩,
⟨5895,0xda76c8758d9d012505001c20ba058028013209104381e40e20680308140082030,34,0x5c18b992b6c38205eb97082bf226846078bf72c08186c7e0081e0020452c7290d7c0d1a1da839c16f21d1642f48ab94f415cc012465f96d32db05bf49cf0a67⟩,
⟨5897,0x1b4ed90e9b028208003c81c40d004101b80c0052005,17,0x6e0089c1f985358ced00ae1b4066b82720d341d0cae295432aba5570098876a⟩,
⟨4032,0x1b4ed90e7401f00ba058028013209104381c40d0061,27,0x2ef8b838fc02e125bf46ce00101950299c9cf064b0d1a410808f07382de43a2c85e9157227653d05730049197e5b4cb6c0317⟩,
⟨5885,0x34d80f207503841920c105d02c0140099048821c082036,41,0x11fe1520473445c145b28ae52fc9e013bf295440ac9e512ae1f1c3d54b7f0e6d1cdc39dc73a0e601cce3820b2095f92c625814b0216011dda3afc474114b1ca45920b2a167c2d043a2c85e9157⟩,
⟨2947,0x1ac6ce805001c20c905d02e01600a004c824410e08003881a00a004101b80c0052020,21,0x3670ffa1b403fa95bb0fe02e0c73703981732399c70415f91342581030d881e2da65b607291157⟩,
⟨5886,0x1b4cd6367401c20c905d02e01600a004c824410e08003881a00a004101b80c0052020,24,0x11361ea422707d819d41f9866c80570da020bc34e02720d3456e4aa1955e2aba55705c196d32db004c4008076a⟩,
⟨5895,0xd6303c81c20b8058028013209104381c40c2051,17,0x16f6171e3cac7070e7017322d605cf0b5f1ca4599874590bd22ae2b98b6c0049⟩,
⟨4032,0xda767401f00ba058028013209104381c40d0061,41,0x16f62e102f9c5ef892f2ddc2c24ae28d2a2aba5bf85c197072dfa5b7c7e0076a0e705bc874590bd197e32a0533914b273c34f8b698e520c9635f0a7a068d22ae2b98b6c0317009244ec821011e⟩,
⟨5886,0xd6303c81d40e106c03041740b0050026411008704001c40d005001b00c0040011,12,0x163802a402a81310e70387075f88e800260040b6996d8⟩,
⟨5895,0x358d9d007903841920ba05c02c01520a004c821c10006102080dc060011,18,0xa9716fb2ab63d8440f16052c522e6471b0f012ca84a4476b8cbf2da65b607291157⟩,
⟨4032,0x6d3b3a00f805d02c014009904381c40d0061,43,0x6d41c403762df620c804080a92b705574a8895072a5c550caa2954101701ce0b8396fe08560f2c7e0068d22ae44eca7a0cbf00260040533811e2d865b148a5939e20845b4c7290ae62db00c5c024864b⟩,
⟨3566,0x19d012503801920ba05802801320910438184082021,11,0x37b8b0196042c023a042d785bb2d8a4e78994149d⟩,
⟨4411,0x1ac6ce809281c00ba05802a4140099048821c0e206102c0104070030,28,0x2b42557c32c85b2173c18182fb8b990bd0382074885af2bf03a0476a8e20197e299cb62939e1ca423a4994149d1bdc2b98b6c0049⟩,
⟨3580,0x1b22d6367404ce0d606a03241820ba058028013209104382000f207303881a00b005002080c0052020,9,0xdfc2ac031004948d6f1ad4312460008e9⟩,
⟨1598,0x6df758d9d012503801b20ba058028013209104381e40e20680308140082030,39,0x1b4030a063e0c3620bc34d15602b725510ae415c62b9224546b30dfc2dca299c9cf0d2c1a7c32fcb750ca82dd223a4a4e8dee22a24540573004902621ce089d8c3813145b4cb6c0010⟩,
⟨1598,0x36fbac6ce809281c00d905d02c0140099048821c0f20710340184082030,36,0xb5e0190740813a2c061bb8afc01cb1e5638207380b99173c2f5031f0738227630e000980650020299cb62939e1a7c5b4c729098a11d23afc994149d1bdc2b98b6c0049⟩,
⟨1598,0xce803e01c00ba058028013209104381c40d0061,53,0xb581c0c195093395a117ae530ca5c955f2ab635984300b9e125e5bb84c28b992df2382039c16862ca457e471016032c085804775863e1bdc3570533939e1ca42b98024864b1a5634f8b6996d8062e32fc4c50b092dcc3f00654011e11d24ca0a4e9042⟩,
⟨2144,0x6eab6fbb500bc02000f20710340160082037,4,0x1acc24544c2898a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3580,0x3755b7d12503800f207103501a00c205802080c0022005,21,0x87a010220c8ab015a12a2056e4ae415c72b8c570c4300a671a5832fcb75098a11d2527421583ea⟩,
⟨1598,0x67401f00e005d02c014009904381c40d0061,35,0x5c0cadc15112a86551405c07381c403bac61c0dfc079618f8994149d00200478b6196c5273c41087290ae60092192c6958d3e2da65b6018b8cbf16125b987e00ca8⟩,
⟨3580,0x69b01f00f007503841920c105d02c0140099048821c082036,18,0x73b8e671eaa57e4933960411b2530ca5c8eed2dfa23a072916542d103a2c85e9157⟩,
⟨1595,0x1ac6ce803841920ba05c02c01520a004c824410e0800308104060020,14,0x95710931cdc39d0b140e672c0857e031d8e862d8a5b4cb6c1157⟩,
⟨5881,0x69b028208003c81c40d004101b80c0052005,19,0x1b8022787e614d633b402b86d019862614139069a0e865714aa1955d2ab634f84c50131⟩,
⟨1595,0x67401f00ba058028013209104381c40d0061,33,0xe08173257e45cf160417062078b7c87380c7637f06ae0cbf0020299c8a5939e2da639483258b092dcc3f00654068d22ae2b98b6c0317009218f8821011e⟩,
⟨2947,0x6b181d40e106c03041740b0050026411008704001c40d005001b00c0040011,13,0xb1c01520154098873811b23afcb7f08e800260040b6996d8⟩,
⟨3580,0x1ba9d36674033c1790a003841820a004c821c10007203881a00a004101b80c0040011,21,0x104e23b83af88f585e81b820dd81cc0e7c010220bc41915102b725718ae195c900ca004069f061b⟩,
⟨5885,0x1a6cd1f674044820406082c010e071034018408203701800a0040011,6,0x1cc00812dfe5434008042b⟩,
⟨5886,0x6ea74d9a3ece809284582050b805001c20d8058028013208703901c40d006102f017008203701800a0040011,24,0x23aa41583f806ff0bd00e201bb039801025c0073e0d4b105e20c803280101a7c10ac76c073822964e7830d8a67⟩,
⟨3580,0xdbee9b33a024a0f705001e60e106c02e81600a004c822010e07903881a00c204101b80c0050011,57,0x13df209c47cc82b01d023a64ab8911122a1d7c43582f410e906ec0e602d78081013a5444a9415ba2b6e5bf8b7e8c2c185421806fe0e371c6c58a0b0989a12c065814b0216010c362078009801014ce5b146960d3e197e5ba865416e9197c1a342158ed80e70452c9cf0d73⟩,
⟨3580,0x36fbac6ce809281c20ba058028013208703c81c40d006102080c0050011,80,0x11f439f06de8dc126fe4b905481056255c488891510d61c6c46c487496280b5e5814b0207e6013a5bd41cc0d460710352c6150bd7010220bc4190860125e5bb8a8815b92b8a5744a9415d72abc5574aae155b2ac237f0a7914ec29d4530ca5c8d732d645a50b838ed70e70019400816c5229634b069f16d32dd432a0b74898a197c2e0c215868d22ae394857316d800924e785338cbf⟩,
⟨791,0x33a00f805d02c014009904381c40d0061,42,0x3887b2045a08744d095b82a22186caa195452df2015405c0dfc170610ac1e5863b0d1a455c31f0b091a565b987e0064b1ca434f857316d32db00c5c9cf1042197e0040654004914ce0478b6196c5⟩,
⟨1595,0x1a6ecd105002500c105d02dc162099048821c0e20680308104070037,16,0xb7a16bc3720e810d3404c4b00872d1f8642cc85790ac197e3970008088c⟩,
⟨1595,0x6eab4db9d007c03801b20ba058826410e0710340184090041,38,0x43d083201020fa821583cb0c7620f8ab015a12a2056e4aa215c82b8e5718ae1890e265023a4a4e939e2910313c0aa8c3800205b5cb728a672d865b14446098a1b385b6cb6c16d3⟩,
⟨1598,0x19d012583c81d40d805d02c41520a004c8244110087,10,0xb018fdd13f60f2485390a8228c3970a440430⟩,
⟨1611,0xdd56b1f3a024b07c01c40d006102080c0052005,22,0xe2890e0d345714aa1953b2b7056d841f0ede0262004c0328a6729d253b84c50c2418a23670b6d96e5⟩,
⟨1611,0xd36e7404960f807002e814009904381c40d0061,42,0xadc955e107c16fc695859a1dba028431b042b079618f8418064b184819d46288a920aae32fc0080a672d865b144460e5215c85b64b6e94e929dc5b944c50d9c2db65b60b69863b062e04780248ca8⟩,
⟨2947,0xda76b23537a40cfe88a443a0c905b82c412c08804381c40de00f,14,0x7958b9703a02ea092b0cf80fda37c41c4039800260040b6d96d8⟩,
⟨3580,0x6d3b64216007f83c81c00d806482f816e0a004f826411c08704001840a0020,16,0xcba31946368b0728bc52b8827104d1be2394875f96022c0c584cb008eeb⟩,
⟨3806,0x6a6f4819fdce805c01c00d806482f816e0b1050026410e07103501a00c205b02080e806e011,41,0x7fd172e1fb4739906b1bf817a0b7e0dc12b4039f0a9715102a1a544c0408b83105e20c803280102dba299c4460e522db635a06bb8ebf2c025810775842b07d434aca7494ee2db05b946540cbf⟩,
⟨3806,0x3537a40cfee7402f014007c03801b00c905f02dc1620a004c821c0e206a034018406e011,43,0x37f02f40dc10bee187031c89d814e0251067c0df107300204a8895a12b7456f076f16f01dba00407290d681aee26286ce16db1d7e5804775842b1a5653a4a7716d82dca32a065f861b11180fa8533811e⟩,
⟨2947,0x1a6dce805001f00e005d028013208703881a00c2028,50,0x5c1808110645440adc95c61dbc268830d801014ce22307290a8a11d23afcb02042b07d40f2c7e196012d865b1439b8d2b0e302c20b018eeb2650527457216d92dba18ec08f0049062e4e783258e5c2dae53a4a7716d82da65b946540cbf⟩,
⟨2947,0xd36e7401f00e005d028013208703881a00c2028,77,0x65d18ca18289bd94bb036a29c85d4094419f052b86f883981a8c0e20040882f10643b74ad095102b725714a83955f2abc5574aad8b831a561c6000980102dae299c4460e5229d253b86b40d7713143670b6d96d82da64c4854488e91d7e5ab8b010b082c0610ac1f503cb1f8658047759328293a2b90b6c96dd2dca18ec0248ca8273c192c18b8cbf1cb85b0cb62811e⟩,
⟨3806,0x24a0b804401c007903881a00c204101800a4022005,2,0x41f1703⟩,
⟨1595,0x69b73a00f807002e814009904381c40d0061,34,0x76f15b82a22550caa280b817060f2c7e196011dd64ca0a4e939e0c9618ec6ce16db2db02b90b698cbf1cb80040b6c96dd2dca32a0024811e2d865b144460317⟩,
⟨1611,0xdd56b1f4d824b07c02000d006102d0104060020,6,0x70a8d9c29d253b8b6d96e5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2947,0x3755b210bc03681ac0d404001e40d406803081680b0041,17,0xcd71a5630546768d6617ac30745290a572ddc34b065f96ea1ade3100b72898a⟩,
⟨2947,0x6eab4d824b07c03681b20c904c82000d006102d0104060020,11,0x5580ae40632170626286ce115622a0454461c0d3e⟩,
⟨3605,0xd6369b02e012606c028013209104381c40d006102080d8060027,18,0xe80f2b1ce02e645cf160410383bac75f81c611d0004c0080e5215cc5b6002486ee⟩,
⟨3605,0xda66b1b4d824b06c02c4140099048821c0e20680308104074020,24,0xfb01ea41910cd90da01a7070a805304e41a68adc95432a765578aae955c2ab618c83b501310e580040533888c⟩,
⟨4032,0x6d334d99d012583c81b00c905d029014009904381c40d00610280104060028,22,0x40e15b90ffe557867d08050dfe3c484740f751c684a4470b0ee5228c1ce065f8a6722ee5220b5f0e52⟩,
⟨3605,0xd3667404960f805d028013208703c01c40d0061,33,0x155e2a8818c805c076a1f8010ac1e58e151a5448f8a790b091b3832fc00816c32d8a34f84e18b8315cc5b6032580490cea3144a44088c062e299c08f0ca8⟩,
⟨3605,0x69b33a024b07c02e814009904381c40d0061,22,0x6618c1519da30745270c0f17ae5bb84c295c52aba556c319098a1c2a19d46288a67023c223018b8d3e⟩,
⟨4032,0x19d006082dc1620990438184082021,16,0x2c023ef07408e6d079616bc2f403ea0b7617ac65f8e5c2d865b145450ebf⟩,
⟨4162,0x1a6c06082e8162091,4,0x134226f485c16d1⟩,
⟨1595,0x33a00f807002e814009904381c40d0061,31,0x1ea41c400711064089004095b82a22550caa280b600aa02e021583cb20843f0039c132824f252749cf0e150c760040533811e2d865b144460317⟩,
⟨3605,0x33a00e106482c41400990438184082021,18,0xb008fbc1cda3b3475f03cb0b5e17a01f505bb0bd632fc72e16c32d8a2a289cf0cbd⟩,
⟨4280,0x3645ac7d3767401b00c906082e81620a004c824410e08003c81a00c2041,20,0x2b8a55744998c24100e313c46e09fb1dd658047f00fc3216642bc65f8e5c1118452c72914ee⟩,
⟨5087,0x69b81820ba05b02c406c028,4,0x11b849a49368704⟩,
⟨5879,0xda76b2353619907903a81c20d806482dc12c08e044021c0e206f,8,0x175033e05cb8df12dee5b6cb6c1601⟩,
⟨5885,0x6ea769dac8d4de6884cc24a0cc85c02000f207503841b00c905f02e016e096044021c10007903881a00a004101b00c0040011,31,0x47142d78dbd013a36046150a70183a5714a9413212a1e5438a898d8911a4020445c0e7407305bdc6a3082f10640040b6d96d82c625804b571602⟩,
⟨5885,0xda76a6f3a00e106482e81620a004c821c0f20710340184082036,64,0x1d6a5178812103a289e40408f30cba21d241387de85e8295c0ddc6f896fa0730313c0408edd2a225714add15b82dfa5838af596132c0458047768ebf27be32fc72e00102dba32f8989114b15122a2872916db29dc35a06bb898a1c2a10acb8303cb21705b6053396e52dae32a0b61888c22ae4e7865e96c5⟩,
⟨5886,0x6d3b591a9bd3769033a0140070832415009904382000e206f036810407003701800b8050020,15,0x3b385cb85e8175017dc66b86240fb01f3c3f686f12db65b6030d8737⟩,
⟨5886,0x369dac8d4de9bb4819d00ce05c02800e106482a014009904382000e2068028010407003701800a0040011,18,0x5ab10cf21d2209c2d78cd707c21be83ff87f50f8a5bf841788322d8a5b6cb6c16cf⟩,
⟨5886,0xda76a6f3a014007083241740b1050026410e07903881a00c2041,59,0x370430e11eb0f9e413837885e806f20ddcb7d96fa0730313c0408edd2a225714a9715ba2b7056d8ade16fe16105838b0989a22c065808b00861b100e5bf465f8e5c00205b748a58a8a1ca435a06bb898a1c2a10acb8303cb21705b6053396e52dae32a0b61888c22ae4e7865e96c5⟩,
⟨5887,0x34dc0c105d02c40d6028,3,0x268838c89b6⟩,
⟨3605,0x34db9d007c02e814009904381c40d0061,65,0x11eb209c37042f40baa06ee5becb0996fa2c020e60b7a8c4f010220c876e95102b725714a97155e2aba556cab096fe2dfa34acb7f970608560f2c85c0e15131436706b414e929dc35dcb6d91571ca45b6057216d3197e0040b6b96d92dba5b94654004914ce5b0cb62888c197c452c545139e197a18ec18b811e⟩,
⟨791,0x19d007c02e814009904381c40d0061,50,0x6618ba819d435a80da844e0bf8228431207e605be0e200388076105e20c811200812b705574a8895072a865514aa1154100aa02e01f5042b0ed404c41e58738208449e469f0e15273c32f431d888c062e004c032801014ce0478b6196c5⟩,
⟨1595,0x69b73a024a05b82c014009904381e40e20680308104074031,25,0x86a183a055461c0f611b1238804440848197e5b5c533939e1d7e394857216d92dba5b940248d681aee5b60b698ca8⟩,
⟨447,0x69b73a024a07003641600a004c821c0f20710340184082030,37,0x87a106402041f5042b079606fc695883e2ac05684a8815b92b90571cae315c31266313c0aa8c38197e00400248a672d865b1447908e9293a5b6ca7494ee2db05b4cb728ca8⟩,
⟨1680,0xce802ec1400990438184082021,6,0x1e5869007d45b0cb629374⟩,
⟨3605,0x1b4ed90e9b82e00a804001c40d005002780e8060028,7,0x1f6066b86f117501ff44178832⟩,
⟨4280,0x1baad36e74043a19007c03801920b705802a0140096048822010e071034018408203a01b80c0050020,31,0x17a0b7e0e6d07305bcc76e96f02b425714a9715ba2b7056d870a8d2b0e3032fcb6b8a6711e453a4a770d9c2db65b605e38b971c105b74b7296d3⟩,
⟨5875,0x37adba9da76c8436c0be05c02dc16409604381c40de04f,5,0xebc19f037045d40baa⟩,
⟨5885,0xdd4ed3b64226712506d817c0b8059025810e07903881a00c20500278104060029,10,0xb8095c52b702070b79814f14ce4ca00988010⟩,
⟨4280,0x3755a6dce8092843a19007c03801920be05c02c81600a8050025812208804381c40d006102080e8060020,37,0x639130c307437206ed0d345580ae295432b7656e041f0d2b2dfa04c485c0b971c102f1c65f80102dba299c99408f211d25274a7494ee2dca35a06bb8d9c2db65b60b699631⟩,
⟨5886,0xdd4ed3b6439d007903801b00cf06482ec14009904381c80e206f03681a80c205b02080c002200e,24,0x1ce637f02f40dc12df8568073e152e2a205434a89808100ca004053389c00d2023a49979328293a4e789ba042b⟩,
⟨5891,0x6b23537a6e0cc83c81d40d80678324150096044021c0e206f03680e805000f,12,0x16ac4f9c3ea8f810de207341c4039800260040b008f2b⟩,
⟨5886,0x6a6f3a017007003601920bb054028013208703c81c40d006102080c0050011,36,0x2b8a3b74a8796fe01025c0c5cb8e15105e20c800816dd14ce270034808f211d23afc72916db1ad035dc7759328293a4dd02158d2b0e305b5ca7494ee2db05b946540cbf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5886,0x1a9bce804041f00e006c03241500a004c821c0e206803080c0050011,48,0x275a37046de861c1b062760538094419f037c41cc00812ac05444ae295bb2b7456e0ade16fe1a5634b438c0cbf00205b5c9cf0690023c23a475f8e5229d253b8b728d681aee3670b6d96d8195058047759328293a4dd018b842b⟩,
⟨447,0x69b73a00f807002c014009904381c40d0061,47,0x3b78adc15112a86551405c16fe079642e08f996412bf23880b0296042c023bac0df863b1b385b6c72916d815c85b4c65f80102db25b74b728ca800925b0cb6289c022964da4348011e1d7e4cbc9cf1319265052749ba0317⟩,
⟨1595,0xd9069b33a00e005d82c0140099048821c10007103080c0050020,34,0xad086592abe2e783030841173258c42ef12911c10589461c0eca1dac388072d871e0e381ce065f8e5c22964e78994149d26e8392ca79123e15cc5b60b6d8049⟩,
⟨1820,0x36999a213389283300a004c824410e08003881b40d406802080c0052020,21,0xcea088a336437206e20d381a6803205c20b5e11dc7408e1400ca4e7899408f211d2392c0988010⟩,
⟨1820,0x1b4cd6369b334426712505c01920b0050026412208704001c40d005002080e8052020,15,0x1f6066c87a917501ff45cc8e082bf2581038e082f106434f84258e4b⟩,
⟨4280,0x34d82670b882000d004101800a4048020,12,0xc481f9837206d00d345580aa195bb2b704ca047908e9⟩,
⟨5886,0x1b60cf066832417c0bc05d82c81600a0048822010e04e,7,0x45ac8cb1483170a5030afb0e08⟩,
⟨1820,0xce803e01c00b0050026412208703c01c40d0061,45,0xf6922a45bf8b0195f92bf057dc7040b9916b02e785af871c217004c431d8ae62db034a8a7916db1612367065f80101950012453396c522964da4348132f273c4c64994149d26e834f842581bf023c270018b8e4b⟩,
⟨3611,0x1f00f207503801900c105f02dc1600a90500264110087,5,0xf611c3638808a58ebf⟩,
⟨5886,0x1b21ce803e01c00c8058028013209104381c40d0061,49,0xb9e2df82e5c2f415a12a5c39c073683982b8e570cb811704189e309861c10b80c6a5be409887381c3634aca7494ee2db02b9865f80102dba5b94654004914ce1a40474932f265052749cf13741a7c212c0df811e13800c5c725871c⟩,
⟨5890,0x33a00ea064830417c0b705802a4140099048821c100079034010406e030,22,0xab005b20bee57202f08c1d0b5e454c61c0d8929d63a047b096151da43b587100ed52d8a23c875f8e4b⟩,
⟨1556,0x1bd6dd4ed3b643a6c12506d82e014008082f81700b7059025810e08003881a00a003a01b80c0052020,8,0x1d7833e06e087ff100418504178832⟩,
⟨2111,0x1b21d63e7401f00e0058028013209104381c40d0061,56,0x295452fc74f0e061cec2cd07a60b9e16be2f5030a0e082ca457e4b1896062c0858046fe8eeb029e20fc69594e929dc5b74b72914b1d7e4c6469f0e4b2dc432a0b7c90b80262004039c17022dfc1c70997932811d24e7865f884b138006fca4e93740d200c5c533811e⟩,
⟨5891,0x34d82670a001e40e204101d00a404e020,6,0x32407e60dc81b404749328⟩,
⟨1556,0x1bd6dd4ed3b643a6c12508143801b60b805001c00be05e02e01640b0050025810e08003901c40d005001d00c0052020,13,0x61423e8370473e082f10640194008139e11d24ca0a4e8d3e⟩,
⟨1556,0xd90e7401f00e0058028013209104381c40d0061,59,0x2e645cf0e080c2834acb2095f92c623598b0296042c021ac474090e9130a16bcae300642a885504aa3813a2e0620fc85c16f902621ce0b8116fe2dc432fc03280101950299cb6292c622964da434808f211d23afc997939e26324ca0a4e93741a7c212c0df811e13800c5c725871c⟩,
⟨1556,0x67401f00e0058028013209104381c40d0061,62,0x7a50b581cec19505cf0d89173226187040d862bf24344b1896042c0458045eb8e8121d25bb849785af2b8c568403215442a8a550409d170315cc5be4b6c063b247c35e8b6d86140e38392c03280100092299cb62914b26d21a4047908e9265e4e7898c9328293a4dd069f084b037e04784e00317⟩,
⟨1820,0xf807903a81c00c806082f816e0b00548280132087,2,0x70d8e51⟩,
⟨1820,0xd3609281f00e006402f81600a004c821c0e206803080c0040011,23,0x544476f1545217002e009887380e383670a7716db2db02b9865f80102dca32a00248a67023c4e78994149d⟩,
⟨2111,0xda66b181e80e806482e01600a904501c40da02d,7,0x4ee07ea0b5819be1f543ec0d46⟩,
⟨3611,0x1b4cd6369b02e00f407403241700b0054821c100071034014008203a01b808003a011,14,0xa88155e01020f841c407b80f5220fc41788321cb80040479084b⟩,
⟨1820,0x1a6ccd109281f00e005f02c01520a004c821c0e206803080e8040011,44,0xbee0f8404a95602b7256ec70d8d2a1612307448716ef189e4a442d7847722a630e06c494eb1eb838507b08ed21dac38807108cbf002032a0533914b273c23c84748ebf2650527469f042b1ca41c70425811e⟩,
⟨447,0x33a00f807002c014009904381c40d0061,32,0xf5201c41c4021d0100544441915452170015405c01310e701c7021583cb0c28212c0df801014ce5b0cb6289c00d2004789979328293a4e789ba0317⟩,
⟨1556,0x6eab69da6dce806601f00bb05b828013209104382000e206f03681a80d004802080dc060020,38,0x2f405f721fe18906e095601cf85720ae195c90b845bc02d7815518703a047b0806500205b144e0136911e43afc997939e26e84c647290ae42db25b74b7296db1ad035dcb6c16d3⟩,
⟨1556,0x6eab4db9d00b803e01d40bb05b82a0140099048821c100071034014009004101b80c0050020,34,0xaa94111f022e405c681cd2cc2580430a0f2b217839c05cb8d4b1c2a20bc41900130020270075f8e5215c85b64b6e96db1a561c60b6b94e929dc5b60b6996e5⟩,
⟨1820,0x6641e40ea06c034019e0c904b0244110087,7,0x7347c08f2b1ce0004c0081601⟩,
⟨1556,0x1a6dce803e01c00a004c824410e07103401840a0028,58,0x84605af1b7a173062e865d16ac2e8c32a0b970e385838b010eeb1870198448b0edd2b425714add15b82b78185053396c50d2023c8474811e1d7e4ca0a4e888c1ca42b90b6c96dd009235a06bb8d9c2db634ac38c10ac273c4dd018b81bf2dae53a4a7716d82da65b946540cbf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3611,0xdd56d3b4db9d00cc03e01760b7050026412208704001c40d004802080dc060020,34,0x87f85e81b8217dc30e06242ac05720ae485c22de016bc0aa8c381d023d84b62936911e43afc997939e26e84c647290ae42db25b74b7296db1ad035dcb6c16d3⟩,
⟨1556,0xd36e7401f00e0050026412208703881a00c2028,54,0xab005b22b9016bc2fb96f01e9017840aa8c382bf2584c38e16042c02386c7380b9716ac2e785af8bd40c2834ac38c10ac197e5b5c53396c5273c1a4047908e9023c3afc994149d26e80c5c44601bf1ca42b90b6c96dd00925b6ca7494ee2db05b4cb728ca8⟩,
⟨5886,0x1a6dcd106601f00e006082dc14009904381c40d006101b80c0040011,23,0x2438b778c4f0b5e11dc0aa8c381eb838507b0801014ce047875f96d82da6394857216d92dba5b946540049⟩,
⟨5890,0x6ea443a1a807903a81920be05c02dc1640a904b022010e08003c81a00a004101b80c0040011,23,0x18e44c30c1d120c557cae28dc12a22543ca898081073037c475b91011b1238d0881928f1e2200404791631⟩,
⟨5886,0xd36e6881f00e006082f816e0b205882b81580a004c824010e071034018406e020,31,0x41f4b81162e2c505810b0096fe08560f2c6ae0cbf14ce0478b61914b1d7e22307290ae42db25b7402494ee2dca35a06bb8d9c2db65b60b698ca8⟩,
⟨3611,0x69b73a019807c038014009904381c40d0061,40,0x2b8a56e0487083e189e34ac0aa8c381c363d8465f8a671d7e22307290ae42db25b7402494e929dc5b60b6996e519505bf80df9319265e4ca0474949d0d2004789cf1374258c4b8c18b96c5⟩,
⟨1820,0x3320f2075036019e0c904b0244110087,2,0x38e10bc⟩,
⟨5892,0x3753b7cd9169b44ce24a0cc85e017c0b204c824410e07903881a00c20500240104060029,39,0x72455b95672b0256d841f0b301a5e340069596fd17462e5c38e1154189e2f74b77092f197e004c0080a6722964e7847908e91d7e4ca07290ae42db25b74b6d94ee2db05b4cb189601⟩,
⟨5892,0x36f9b22d36899c49419905f02c813209104381e40e407103401840a004802080e8060029,34,0x3f40e7c2de634ac368082f106420f834e069a2b725510ad815c62b865724b820cbf00ca299c8a5939e11e423a475f93282db635a0b6c16d302620040b189601⟩,
⟨1556,0x34db9d007c038014009904381c40d0061,55,0x5720aa3090e0274313c37701551870074038e0f2b1ce02e5c5cf17042c08386c30a16fe1b3853a4a770d772db63948b6c0ae42da632fc00980102db25b74b728ca80092299cb6289c025c64b1834808f211d2047875f932f273c4c64994149d26e80c5c44601bf⟩,
⟨3611,0x1a6ccd1099c494198050026412208703881a00c204101d00c0052020,31,0x33a81910cc32ab8556c6b505bd088a014c37206d00dc41a70139069a00c817082d784771d0238500328a67273c4ca047908e91a7c392c0988010⟩,
⟨2672,0x1baad63e9b33a026712508741f00ea05f02c8162099048821c1000710340104074020,37,0xf1719f0440c4a20d8914e018e42fb85e81d0016bcae300642a8804e8b8186352df234ac6ce14e929dc5b6c03280102dca5b148a5939e11e423a475f9328111834f83961631⟩,
⟨1096,0x6ea74d99a213388742800db06082ec16209104501c40d006102080f8048020,20,0x1f8436f4224118113a6276023905af0c4816f465f8a6726d223c8474932f26324ca0446072c⟩,
⟨4034,0x6ea76981b60a082f81700b7059025810e07203881bc0da06a01d00dc060029,12,0x19f43af034e0dc12a8639f0aae955b2ac201940988010⟩,
⟨1096,0xdd4e9b33a026710e85001b60bb058824410e0710340184082020,13,0x5f70890178472e16c5273c4dd0474932802621cb00081613⟩,
⟨4034,0x1ba9da66b1b4d99d013386641e40c905d82c413209104381c80e20680308140082020,33,0x7d819b21ea45d407fd17321c708a984481f8420bc4190cbf1380452c4748ebf265e4e789ba1319265034f872590b802620040396088c14ce5818b189601⟩,
⟨4034,0xce803e01e40e0050026412208703c01c40d0061,51,0x19034d85af19f43d1c6f88e7017322d605cf0b5f1f8434a86bd0da01612367003288f211d23afc69f0e4b02620040afc960415cc5b6053816011c361cb044616c50c2806fc98c932f26504e78a4e869026e8270018b8a67023c32a065f8049⟩,
⟨5876,0x4ce205038818409e04101800bc04001f,2,0x1c096f4⟩,
⟨1096,0x67401f00f2070028013209104381c40d0061,55,0x5bd05cc87e60e3818908a985f7089017a06048e80130a24bc2d795c600c85510aa0813a2e065be47e10065002023c84748ebf1a7c392c856160615cc5b6053816011c361cb044616c50c2806fc98c932f26504e78a4e869026e8270018b8a67023c32a065f8049⟩,
⟨1096,0x33a00f8070028013209104381c40d0061,40,0xc804e82d786ee21d24410358946d2908517c22416011c3604c439610ac1c9601940080a672d8a2700963114b26d21a4047908e9023c3afc9979328293a4e789ba0317111806fc69f0614⟩,
⟨2672,0xda603a41920a9,3,0x52c0946928e⟩,
⟨4034,0x19d011406781b60bb05b828012c01e,10,0xa4185e522dc46202f41369265e4e789ba1319⟩,
⟨5876,0xe003881840b004101b80c004001f00e8050022005,16,0x700196404083022b425440a94155f2abc55701f085f714ce23c82158070⟩,
⟨5871,0x1a6ccd109283300f8070028013208804381c40d006101d00c0040011,39,0x2c244bb8d2a198c33643ec0ba80f5206d41c40081105e20c8a8515102b720254b7a16ef0b5e11dc61c0f5c1c283d8465f8013002032a0533939e11e423a408f0ebf2650527469f042b⟩,
⟨5886,0x36402300d403c81d40b7054822010e048,6,0x9488ae61c685b6091f16db⟩,
⟨5891,0x4940e003c81d80e206a03401840b00410180080022005,17,0x87a010220c8ab015a12a2056e4ae415c72b8c570c60e8a6711e423a4a4e842b⟩,
⟨5895,0x3753b4ed90ebdb58fa6cce808842f014007b82ec16e0b1054828013209004382000f207203881a00b205602a010406e020,36,0x1b8254b499e830417c616bc876107621a217a0038922c0bee1ee030e0cdd0c7236184ec047514d6261800809c022964da49cf137411e44c6444603cb2d865b146c48c38⟩,
⟨5875,0x3753b4ed90ebdb58fa6cce8088436c14005d82dc1620a9050026412008704001e40e407103401640ac054028010406e020,27,0x6d41c403762de6020441915102b72541cae315c32b925c1c009801011180f2cb6196c52206452c788932f273c4dd075f9319⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5871,0x33a00f807002a414009904381c40d0061,75,0x4dc86e0937f1a8c336c6c3082f106429ac4c315b92b8a29c8aaf155d2ab65584b798c0f17ee5c0c69594e91aee5b6057317021b385b88b7f0d8929d6440cb1416ae2c625818b0216022c025bbc7888e51197e0040b7016e51950012453389c022964da434808f211d2047875f932f273c4c64994149d11184c480df9374062e34f830a042b07961120b6196c5⟩,
⟨447,0x19d007c038014009904381c40d0061,46,0x61c087a09b802002d7955d2a225684419160300c8550caa29541217058b405c013120fa1ce0b77842b0796112069f0614111806fc47908e9293a15046ae00650020299cb6196c525c64b188a5939e26e81a4018b811e⟩,
⟨1096,0x34dd97607903a81c20c905c02801320870388104074031,7,0x5bc876b83cb1090104c4461157⟩,
⟨1556,0x3755ac7ce806601f00d805c028013208804382000d005a02c010406e030,4,0x2b8a55744870807⟩,
⟨5871,0x6d3b645ac707202000f2068030816807803a01c00d8048014,6,0x22a0ced2b88337476e96db⟩,
⟨5875,0x6eab58f9d00cc03e01c20c905d82d81600a004c824410e0800340184082030,43,0x1e8840087db1a565bbc09887040c284f2861205c21f1c3d5462785af1d8a11dc4fd84dc1ec242182a080102da45b5cb6289c022964e789ba0e5229d226286ce16db2ca85bc874590bd29dc5b948ab8cbf⟩,
⟨39,0xdbe6c874dc0ea07202d815008003c81c40d0050027812008804101d00c005002000f8060020005,23,0x11c801386240b6406c05b607d82ac053fc35315bb2b7056dc67681371c2a33742fb8d2b0e081c60009898a⟩,
⟨2162,0x1ba9da76b235379a20a0030417e0bb04882340f207103401840a004f02080c0052005,10,0x8148b560b5e21c82de936a13f45b6cb6c098a⟩,
⟨5890,0x2210c803901b80d8068032418a0c105d82c01480a004e8264122087,11,0x43448c593c91d8c3a50874914b26d25920b2a0e8b⟩,
⟨5895,0x1b4ed916b1f34422110e86402020e106483041760b0052028013209104382000f2068030810406c024,34,0x627944f2dde3d902e100da206a16bcb810f03197632f000809c0258c452c4c515eb1cc039c4a5f94aa27943e3865f94ee1eaa39dc73396541d16455c85e8e52⟩,
⟨5895,0x1a9bcd1088443a1c00c803841920c105d82c01480a004c824410e07903881a80d0061028010406c029,50,0x73e08312b721a986e0955e2ab8556cab0887226d447ccb838ced19ba34ac0328a6726d25b6ca748d681aee1120a7716d822962700b6196d7197e39805cb8e8d2dba5b946540ab627943e387aa8e771cce59507459157217a39480988010⟩,
⟨5895,0x1a9bcd1088443a1c00c803841920c105d82d81600a4050026412208703c81c40d0061028010406c029,7,0x1e8840087db2e0e5b48b6b8ca8⟩,
⟨2162,0x6d3b591a9bcd1030417e0bb04882340f207203881a80d0065030814009e04402080c0052005,17,0xe7c106256e43530dc12abc5570aad956110e44da803289c01ad05b600988ced⟩,
⟨5890,0x1ba9cd1088432010107083241820bb0580290140099048821c1000790340184082037018009004001f,26,0x18405b20b840368b77092f0b5e18a0b8113a4197600404c503551cc04f287c70f551cee399cb2a0e8b22ae42f472905f7⟩,
⟨2162,0x6df3591a9bcd103901820bf05d824411a07903901c40d4068030814009e04402080c0052005,6,0x4390cdd1a5632fcb6d96d8⟩,
⟨39,0xd36e7401f00b6058028013209104381c40d0061,73,0x15812b6c0dc441f0b301a5e21c88f997022e0e04c401392260c0c4f2855b05e81f1c3d547368e7707302e5c5e38e601cce3a34b2095f92c0a5810b0116012de615040080a67258c4da43480e5229d235a06bb8d9c2db611208a5939e26e8270018b96c32d8a0478b6b84302ca85bc874590bd29dc5b60b699157037e2b90b6c96dd2dca32a00248cbf⟩,
⟨39,0x69b73a00f8058028013209104381c40d0061,25,0xe741cce2348afc96312c085804776896226324cbc75f802722964e789ba0317197c06fc57216d92dba5b946540049⟩,
⟨1556,0x3755ac7ce809983300f806c02e0140099044021c100068030810406e030,6,0x30a0c242dea5b946ce16db⟩,
⟨2162,0x1b22d4d86641d40e106482f01760a004c824410e04e,21,0x1035171e44dc79e16fa1e5639c05cb96dd258c5b607291157217a5984b0095eb2c1c5808afc9604⟩,
⟨5875,0xdd56b1f3a026612508741f00d8058826412208703881a00c2050027812008203a01b80c0050020,50,0x1b807fd0702072437909440f9e261831206390bee17a074005af0b7430a85d196f01dba24bcab015c52a50559cac095bb2b7056dcadb0e1500260040b690a672d8a26286ce16db151434ac38c10ac273c5b5ca7494ee2dca32fc5db16bd⟩,
⟨5875,0x6eab58f9d0133092843a0f806c02c413209104381c40d0061027812008203a01b80c0050020,2,0x5cf16f3⟩,
⟨5875,0xd36e7401f00b6050026412208703881a00c2028,34,0xb7988722c0218503820a6726d21a4065f0e5222ae1120a7716d82da62b90b6c96dd2dca01240df914b13805b0cb62811e2dae32a065f90ac004e4e789ba0317⟩,
⟨1732,0x1b7cda76c8b58f94805d82000f207103401840b405001e00e006c0300148090028006,16,0x38c20c836215b92a8854ec66b95c62b8633c476e96ef1ab82700b7096db⟩,
⟨5871,0x1a4205d82d80d6036,3,0x1e8840087db⟩,
⟨5877,0xda76b1f34419807083241760b8050026412208703c81c40d006102080d8052020,38,0x29827206145510a940bc12b8c57103620edd189e1708a2785af1d8043b023b84dc1ec242182a0801314ce5b08729115729d2262822414ee2dca2700b6196d7195032fc0988010⟩,
⟨5882,0x10007403881a00ca0500268110060024,4,0xd4c56dc5b60827⟩,
⟨5895,0xce038419a0bc0500274128091,3,0x40408dc1029⟩,
⟨5882,0x10007903881a00ca05002680c0048005,3,0x5be80c68ced⟩,
⟨5896,0x6d3b5379d010e86701c20ce06082f01620a004e826412208703c81c40d00610278104060029,32,0x156e2c9c3738edd0d345714aa195812b7056d840e0ba819ae5be85ab17070c0c17a074010e9197e5b74b728ca814ce5b6cb6c098a151404c40080b9e⟩,
⟨1732,0x35379d007083241760b6058828013209104381e40e2068030810406c029,51,0x718419069a2b72550ca9d952a2a52549c2dd05cc0d88170806d05af2e102ed85cf160e10e45808b0096f51a565bbc00996d214ce5b08b5e93690d20455ca74898a089053b8b6c16e522962700b6196c52dae32a065f8a8a273c4dd00988010⟩,
⟨5877,0x41a079038819408203c01b809c048014,6,0x3700a6b089e57144c50ced⟩,
⟨5896,0xd4de74049421d0ce03841780b1050026412208703c81c40d4068030813c08203a01b80c0052020,32,0xfb020bc17095b82dea335c368069c0d3401902e100da0b5e5c206958cbf00ca299cb62939e2db653a4a7716d82dca32a04c5013100202e785db16bd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1732,0x69b73a00f805b028013209104381c40d0061,61,0xab7174607245ed16ee125e5714ab395812b7256e0adb083e166034bc6801708176c2e78b0708722c04580430a06c42de6004c0080a672d7a4da43480cbe1ca4455c6bb898a1b385b6c22414ee2db05b4c57216d92dba5b9402481bf22964e789ba09c0062e5b0cb62811e2dae32a065f8027⟩,
⟨39,0x34db9d007c028013209104381c40d0061,32,0x1f023c6446916312c023bb44b113191d7e1b105450027217a32fc08f114b273c4dd018b8cbe1ca4455c57216d92dba01240df94ee2db05b4cb728ca8⟩,
⟨1732,0x1b4ed4d86601c20c905c02a414009904381e40e20680308140082030,33,0x81c2b722ea05cb95c619ae3c0476e8cf12ca6313c7241629289e3dd48760ec01d863d607b08ecf197e5b745338e5222ae53b8b728ca813144a54b6d96d8⟩,
⟨2162,0x6d3b6422300d403c81d40c905c02c0152087,4,0x29543c4878f8f0d⟩,
⟨5875,0x1b4ed90e9082e00bb05b02000e2068028013c06c030,7,0x1f6066b87a217501ff44178832⟩,
⟨5875,0xd4de7401c20c905d82d8140099048021c0f20710340184082036,47,0x16bc83b00950bd00ddc04095112b7256e8b798872172e3c04b2916282c0c581036212951a565bbc38200102da45b7453393690d205b6ca74842b2e0c0f2c8ab844829dc5b60b72914b13805b0cb6b8ca8197e4e789ba16c5⟩,
⟨5897,0x10e83d81c20d70678324132087,3,0x3c0ca181157⟩,
⟨5898,0xda76c8b536199075038419209904382000f2071034014009c030,31,0x2e58a061432289e5c249db8b562df404dca5e94bf19ba52a89e50f8e1e024fa87958b9700205b7472911572db653b8b6c16062cc25804b291604⟩,
⟨5899,0x1baada76c873a02660cf05c41f00bb050026410e08003401840a004f02080dc060011,25,0x104922f6476c2d785e8013a0ddc1cc0c2a01025bc0b7d95112b8a54a0a9715ba2b7056dcadb00102d8a4e789ba0690⟩,
⟨5899,0x6d3b4db9d007c028013208703881a00c2037,53,0x13b716ac3e4072396fa026e3cbca590cd719f04a3c5d40e1510645c2cb85001008565c181e580271b385b6cb0996012ca4581030a044829dc2700b6196c52dae32fc8ab8e5215c85b64b6e96e500925b60b698cbe037e452c9cf1374062e299c08f0ca8⟩,
⟨5899,0x34db9d007c028013208703881a00c2037,60,0x17462adc5ee81c9172e5bb84978f012b8a559cac0928f2b7056d838c083e166034bc6800d2b2e165948b0216010c28004c0080a67197c3948a74898a08565c181e580271b385b6c8ab844829dc5b60b698ae42db25b74b728049037e452c4e016c32dae32a065f939e26e80c5cb62811e⟩,
⟨39,0x1a6dce803e014009904381c40d0061,44,0x23e632d883e8f811e223c6446916412c5c58c4b0296042c023bb498c932f1d7e5bccb8580271b3853b8b6d91571ca45b6057216d31ab832fcb6c96dd2dca32a0024811e25c64b188a59369273c4dd018b81bf⟩,
⟨1581,0x1ac7d3666881f00e106c83041760a004c824410e071034018406e020,23,0x18b4ab0072c0e70572031a96f018700040533884b138034aca7494ee2dca34f865f898a1b385b6c654011e⟩,
⟨5875,0x6d3b643a6c0b802000e2068028013c074030,7,0x1f6066b87a917501ff44178832⟩,
⟨1538,0x1a9bd3667404941b60d406703200e106c02f015c0ac050026412208703c81c40d006102080e8050020,51,0x15c45ab035d2df4180836110f119ba17a07ba07221cda39d073883982e0a2e8c6278edd2ddc5714a9715b82b6c5bcc5cf0b971d1a1cb039c00102dba299cb62914b273c5b4442596db1ad035dc69594e929dc5b60b728ca81a7c32fc4c50e4b⟩,
⟨5893,0x1a9bd36674049419007083601600a004c824410e07903881a00c204101d00dc052020,42,0x25889860d340d6c31c95c52a8654b82fb95b82b6c17a0b798e6d07302e5cb828e8d2dba35a06bb898a02625be45df0c2c17ee313c61206352db6299c69594e929dc34f865f884b00205b60b728ca8⟩,
⟨1466,0x369db21ce809281b00be04c824410e07903881a80d006102e016c08203701800a404001d,14,0x66b96f52a521a7034d05ba00c8170806d006514ce26280988010⟩,
⟨1581,0x6a6f3a00f8050026412208703881a00c2037,60,0xe86335cadc16fa2df02d5881485af0b743cf08618e70172e5c205451705184830a85df063502621808b1415f92c1c58c4b0216022c0218503168e4b00205b7453396c525c64b188a59369273c4dd03480cbe037e212c08f09c0062e3670b6d8d2b29d253b8b6c16e5195034f80138cbf⟩,
⟨5893,0x369db21d3605e4100071034014008203a01b8080022005,15,0x6d41c4037601025bcc41915602a2056e4a8395c82b8c570c009884b⟩,
⟨5888,0x1ba9d3667404941c00bc05c01c20d8058028013208703c81c40da06503081780b804101d00dc040011,9,0xaa2e001ea44a487d814d60040533884b⟩,
⟨5888,0x1a9bce805c01f00b0050026410e071034018409c037,77,0xdb526f650d065e0cba1b062e40a5a89861ce83c647bb0d0112881c889160cd719ba5c0059a8d461a965be0417883226d235a06bb8d2d185430b07730ee5189e3b744c516612c025ab8b0106141ca21ce0b830d9c109630e0b78170508560f2c31696c32d8a1a404e000102db634aca7494ee1a7c009c65f96d8197c06fc8a5939e26e80c5c533811e172e5b74b728ca8⟩,
⟨5896,0xd36674033c17105d828013208704001700a004101b80c0040011,20,0x209245ec8ed8ebe0bd00e602d7837601020274ab015112a5056ecadd15b700205b149cf1374⟩,
⟨5899,0x6ea74d81fc0bc05c02000e106682ec0f207103681940c204101b8080022005,15,0x50949b90dc10c4e544c05507b80f5225243ec0a6b109627004c50d46⟩,
⟨5900,0x4420f406682f01760b8052028013a099,5,0x118b21a24334874960e⟩,
⟨5899,0x6b1f4d99a211085c02000f807083341780bb05c02a414009904381c40d006102e00dc040011,46,0x9bf13721b8236f4a96830a0b5e5c300388d831b0c11d43d487e6130c34043ff89442458335c66e970b1ad035dc696898a1b385c1469594e929dc5b946540d3e197e5b6c00816ae106435184178a670856212c08f09c0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1581,0x35379d007c028013208703881a00c2037,48,0x15165c00b79970b16ac5be0b8416132c04580430a0e510e705c186150c382de05c1421583cb0c5a0040b6e8a672d865b148a59369273c4dd03480cbe037e212c08f09c0062e3670b6d8d2b29d253b8b6c16e5195034f80138cbf⟩,
⟨5888,0x6b1f4d80e106c830417c0a004c824410e08003c81c40d006102800e006c030,25,0x8630e581ce009d01c6106456e4aa2153b2b8c570c76e8c4f1972458000980101a5653a4a7716e5195034f865f88e8⟩,
⟨5888,0xd4de9b33a00e105d828013209104381e40e20680308140082036,59,0x50d06e08b90172e2cd46808d4b2de65be041915b82a86551c67c013a1e2e39d078c86ee0c04230cb1415f92c1c5984b1896042c0458047b0970000205b7453392e3258c452c9b4869010962700b6d8d681aee34aca7494ee2db05b946540d3e197e262875f932f11d04e789ba0e4b⟩,
⟨5900,0x34d810006082f816e0a004c824410e028,3,0x218c3960738⟩,
⟨1712,0x369db22d63e9b33440e106c83041760b7050026412208704001e40d006102e0104060020,24,0x61417082d7805300ae1ac013901310f3e5c30aa215282b8c571076e8c4f196e32e48b00010258c4da44c5132f⟩,
⟨1538,0x6a6f4d99d007082ec140099048821c0f20710340184082036,47,0x5720aa30c1d027436243770602118e230cb1415f92c1c58c4b0216022c023d843580bbe17825c00725801014ce5b1497192c622964da4348084b138034aca7494ee2db05b946540d3e197e262875f932f273c4dd098c88e8⟩,
⟨1712,0x6d3b645a9bd3603841b20be05d82e013208703c81c40d006102080d8040011,33,0x1664172858d0a0616ec07302e5c5ab0d4b0e700204b7996f8106402e0a8815b92a88571876e8c4f197032cc8b000102dba299c42589c02db65b604c5042b⟩,
⟨1538,0x1a9bce803e014009904381c40d0061,36,0x2c0a58d47b096ec1ca21ce0b8306b0079618089978ebf11d018b46958d9c29d253b8b6d96d8197e5b9465416c32d8a452c9cf13740d2006fc69f084b004e04784e00317⟩,
⟨1581,0x69b01e00e106483041760a004c821c0c2036,26,0x8f9907d196c42f47c08f1911b0230cb7616412c5c58c4b0296042c023bb49978ebf11d032fc97192c622964da47291157⟩,
⟨1712,0x69b04600f207503841b00c9050024410e028,3,0x5bc83960738⟩,
⟨4891,0x37539d0114888438014007083241760b0050026412208703c81c40d006102080dc060029,36,0x2792434498d8e9421d247cc2d797020b7a48982fb93ca0bd03d547c70e6d1cee399c53396c5258c452c9b4939e26e81a40729115711e442f4b2215f92ca41e7c0988010⟩,
⟨1466,0x6c8758f9d007c028013209104381c40d0061,82,0x6e09434166825248ff16f32df01b188e195b82a9c36f4aa195412a8e04e836807e613a6229032405f70bd05c1c74010e90b5e16e85451312263630906150bbe0c6a5be4358167f2c825838b0316032c0a5810b0116011a561850a7494ee197e0040b6e96e514ce5b148a593690d2034f842589c01ca4455c479011e12c418b4013939e26e80c5c6ae0cbe217a06fc573060200925b886ce0ca8⟩,
⟨1712,0x1a6cce803a81c20c905c02b0140099048821c10004802080dc060028,45,0x1b029fe0058aae955c0b64036855b06c20b5e17dc7c70f741d2817a01aa8e771ce858a0a2f8e981cc0399c94696040d605950b2415f81cb23a0c7458e860e581ce02a08e5c00260040b628e5222ae23c821810bd⟩,
⟨3712,0x369db21d6369b04fc1ce0e406402e00d80680324140091044021c0e2068030814008203a,14,0x81f0f8e1e78416c7958e7017322d606a596f32df020c8533884b⟩,
⟨1589,0x6d3b643ac6d3609f839c1c80c803841b00c9050024411008703c81c40d006102080e806e029,19,0x1f98b7a80570da0335c139069a0e86550cadc0e80177c18d4533884b11e442f40988010⟩,
⟨3712,0x34d808003c81cc0d004101b80c0052005,14,0x22907e600ae1b40139069a2a885720ae30985114a35a84790131⟩,
⟨1466,0x36439d007c028013209104381c40d0061,83,0xc7c66b0dc10f701a7030e03550b7a01902e10f3c271a16bc73b92d821d23d5478090d624ce4898a7614eb298652e46b30e801a5618d4545131226365904b4316522bf25accb4796612c0a5810b011601100e5be42dd0d9c2dc40194b6292e32d7a4da43480d2c1a7c5ba86540e5222ae23c885e879f02621ac03168d5c15cc180842589c0004e06fc8a5939e26e84b1818b8a67023c012465f8010⟩,
⟨1589,0x6d33641a6cce809283300e1064828013208704001c40d004101d00dc052020,26,0x3ec03220f52336402986d00d3809c834d00642ab816bc40f04e80a820194b62914b273c34f84258e5222ae23c80988010⟩,
⟨5888,0x34d817004001c40d0065028013c074030,5,0x7a90fb01ff44178832⟩,
⟨5890,0xd6309f83320ee06c03401920a0048822010e04e,16,0x2814504481f0f8e1e782e4082d8f2b1ce02e64b2a96612c0257e4b291604⟩,
⟨5894,0x6d3358da6c13f06642e00d80680324140091044021c1000710340140074030,6,0x66c8ba82e005c086a58832⟩,
⟨5900,0x3699a6c0b881c40d004101d00dc052005,15,0x1f6019107a919b2014c368069c04e41a68aa195b82b6e212c4790131⟩,
⟨1589,0x36999d007c028013209104381c40d0061,42,0xa5e926727943e387808f2b2e042e645cf17062e185a18b2916040c6a0040b5e86901ca4455c85e879f0d6018b46ae0ae60c04212c4e00027037e452c9cf1374258c0c5c533811e009232fcb6d85ba⟩,
⟨4028,0xd9069b33a027e0b805001b00d006483041620a004c824410e07903881a00c205002080e806e020,36,0xb5e3ef07368ebe062a17a049785f72b86549c1a5862419861ea43f30ba80ffa5c00b810d4b105e20c865f8e5c2d8a34f847916db1af45804403884b1ca4299c8a58a8a⟩,
⟨5877,0xd3605c410007903901c40d004101b80c0052005,14,0x3f316f500ae1b4066182720d341d0caa195b82b6c34f84790131⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1466,0x19d007c028013209104381c40d0061,55,0x52f493393ca1f1c3c04795970217322e787de16f526365904b4316522c0a5810b0108072df235945848d2a0c6a53c86bd16db0b741e7c35810bd197e00406540a67258c5af48a586901a7c212c08f09c01ca4455c3168ae60c04012401381bf273c4dd018b8d5c⟩,
⟨1556,0x6c8758f9d007c02a414009904381c40d0061,54,0x59a16f32df05c2cb841312185421c8b780f012ca458a0b099705252a5818b0216022c0234ac30a14e929dc32fc00816dd2dca32a0533914b26d21a4065f0d3e109604784e00e5222ae18b457306020092009c0df939e26e80c5c6ae042b079616e8b6196c5⟩,
⟨1589,0x34d99d00cc03601700a004c822010e08003c81a00c204101b80c0040011,17,0x309130a5bb849780700b8457142d784772aba13707ac081e0a820040b6288f2⟩,
⟨1712,0x11083f41e60f007083041780ac,2,0x9d212b6⟩,
⟨170,0x6ea74d817007e01e40e206d032818408203a01b8080022005,7,0x189c05507b80f521f6042588f2⟩,
⟨170,0x1ba9da869b04602210ff07202e00e106783241820bb054826410e07903881bc0da06102080dc040011,23,0x4e2ca1a13a526d436d43ee07a91a021ffc66b00aa0d6053b09488f011ab832fc00809c0258c4da48ab8d4b⟩,
⟨4028,0xda86c843500e806482e01600a904c821c0cc064,4,0x22863c486698f1f⟩,
⟨170,0x1baad90eb1b4d824a118088443a1c80d405c01c20c905d82a413208703c81c40d006102080dc040011,40,0x26e450946e08dbd262457247de098516b04a3c6b307dc0faa33583d48d2b17542ea03fe97002de62e640550d46105e20c8533914b273c212c4e00d2c1a7c32fcb7508f208565b88b5996ae⟩,
⟨2144,0x1baad90e9b33a02660cf05c41f00ea05d828013208704001c40d005002080dc040011,14,0x69588602de030a8ae297082b704dd042589c01a5834f8b750d9c⟩,
⟨170,0x36439d007c02a414009904381c40d0061,38,0x5506142c045818b1416522c082180b0996010c6a36708ab8e52109627008a5842b079616e8b6196c50c5a2b983010049273c4dd06ae0027197c06fc348031714ce04786540cbf⟩,
⟨170,0x1b21ce803e014009904381c40d0061,60,0xb2e4e940170dc12a2239f003215452a823a001698055017041f439c00aa105e20c843016412c5c584cb0296042c0218d46ce16e2197e01940080ca814ce4b8c963114b0d2032f869f084b138039488ab88f20c5a2b983010049004e06fc9cf1374062e357008f042b079616e8b6196c5⟩,
⟨1556,0x3755ac6d3667403300f807083241700a9052028013208704001a00c204101b80c0040011,23,0x594cb148f011eea2e6453803d01a5454b82fb8b092ab63b0c26205e80c6a20787b08ecd197e34f87291157⟩,
⟨1556,0x19d007c02a414009904381c40d0061,63,0x20c85d415ba19865444a86808106ee17a08270cf1196a52a87c08b991e2439d078c8ec315143c047ba8f762ca458a094796132c0c5810b008614197e00406540a6722961a4069f084b023c270072911570c5a2b983010049004e06fc9cf1374062e357021583cb0b745b0cb6296db1af453c891f00aa⟩,
⟨39,0xce803e014009904381c40d0061,31,0x3af82f400a9005c5444aa2805501701ce030a16db015410ac1e585ba22ae2b98301084b004e06fc348139e26e8270018b801000920478b6196c5⟩,
⟨170,0x3645a6ed36e74049619805802a4140099043812005c02c,6,0x3d594881ca42b90b6c96dd⟩,
⟨447,0x40a07603901980b405401f00e006e03201700a003e006,6,0x24401c109585538a9d8bd7⟩,
⟨170,0x1a6dce803801520a004c821c0f207103481980c806102080c405c02c,60,0x2b3a196433401bf180225fc3070c4f113c21a86c485de28cc055461c08881d023bac99408e910ae52749cf00aa1c1033441e58fbc1cb621b4209888c197e397000980102dae5b8053396c32d8a34707290ae42db25b7402496db1ad035dcb7394e929dc5b60b6996e519501e584c51146⟩,
⟨791,0x34db9d012583801520a004c821c0f20710358184082030,37,0x15600b7e56ec2cd041e014210ac1e5863e184822f43d6867526e83144a440a9222ee32fc00816d714ce5b0cb628e5215c85b64b6e804929dc5b60b6996e519501f6c400898a⟩,
⟨1466,0x69b73a024a07403801520a004c824410e08003881b80d806101800b8058028,36,0x2b421964add060e0d24178441d961522a2055461c0bc71c103b5476a0e5b0de432fc72e16d22dae5b807290ae42db25b7402494ee2db05b4cb728ca8228c4e78994149d⟩,
⟨1502,0x19a212503a01c00ba050026411008703881ac0c205802080c0050011,25,0x952de816bc23b8f5c0fd638804d116ff197e004037888012dae32a03ed89b6273c23a475f9328293a0fa8adc841e⟩,
⟨1502,0x1a6dcd109281d00e006c828013208703c81c40d606102080c0050011,55,0x6d45d085f717ae189060089d812fe36247b1132f26321778627865902aa30e00098a671ca42b90b6c96dd2dca01246bb96d82da626289cf08e91d7e3c44994149d0de22004b6b8ca80fb626d8a8395b62b8a56e0ad095602b760204a8895ba083c0fa82158010⟩,
⟨170,0xd36e7401c00a004c821c0f207103581a40c2041,49,0xe34220258a06f896042c022a287758ed40bbc0e6004095112b7410781f5042b079616e87888ebf265052749cf0317015432fc0080a672d865b1468e0e5215c85b64b6e96e5009233986800d2e1a5e1bc440096d719501f6c4db0796⟩,
⟨791,0x1a4207403841b00c906082a414009104380b8058028,3,0x1bc872c8e5c⟩,
⟨1466,0xd3703a01b00c906082e814009904381ac06c028,11,0x1f0c95e88e40fc83b504d116ff0de220043ed89b6⟩,
⟨1466,0xd3709981d00e1064830414009904381ac06c028,10,0x770132f2dde16e8b6906f110021f6c4db1157⟩,
⟨170,0xd36e7401f00a004c821c0e2061,65,0x5af20ec02542f40377172e5bfc5448f011f785948b141604100e16e804095602a2256e4add95ba083c0fa821583cb062e4e782241157197c32f405511460de21e586800ce610021f6c4db16e71b382838a7494ee2db63948b6c0ae42da632fc00816d22dae5b64b6e96e519500124533811e2d865b1468e0027⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨791,0x34d99d012583c81920a004c821c0f20730388184082028,33,0xa40b341f982e1044f00b4015c674842b07961cb0b768c3812fc5440ae2955e2aba18c8441867529102a4865f801014ce5b0cb6291460e7026286b508a5⟩,
⟨1096,0x34d99d0106058026c126070036c1820b7050026410e07a03b01c40d2066030816008203801b80c8062028,23,0x12a42f096150cb212202a481c107963b54334085310ae21b442587f208262230009801014ce5b0cb628738⟩,
⟨1466,0x6b1b4d99d012505001e40e8070028013209104381c40c205802080e0060028,17,0x1631108258947100f1e22761cb065f8a6715cc5b600248e510e704e78994149d⟩,
⟨1502,0x8941d00b70548280132087,6,0x8788e341d5a589cb018e51⟩,
⟨1096,0x6b1b4d99d0070036414009904381e40e60710348184082028,56,0x1cd847742f40c6d06ec0e6032c808107d410ac1e585ba08905684a8915602aa65500ae295c7125225f88a98c380020299cb6196c5131430006248d6a1ad635b0452939e11d23b88b0a85de2650527418b8cd619fc33886960d3e197e5ba86540ae62db0012439c0d1c⟩,
⟨791,0x1b21ce803e01c00a004c821c0e2061,78,0x6de81a42a504dec80a150e2a264adc81c808127904ed81cc0f901f2837c47978e47220248b091e8e34085658a01e596042c0249a48560fc015142a24989088c1dd63b50224160f2bd81778b59168e2ca83c447710ebf265052749cf03171acc33586958ce219fc34486ce16e21ab8004008f16c32d8a347069616ea15cc5b6050700491ca21ce071f0d3e004e32a065f80aa⟩,
⟨1096,0x1b20d6369b33a024b07402a414009904381c40c2041,47,0x16bc08a10e92a5043449e612c02ab84c4c5ac14aa1fb62014b011601276c3c60789125611d027ec7c496541eea5bf870b0ee52dda4558441867526e852205491177197e39700080a672d8a2b98b6c0049228c3944a79123e⟩,
⟨942,0xda76b1b4d99a212502801320870388184082031,4,0x13800eb8425888c⟩,
⟨1466,0x6c8358da6cce809281c00a004c824410e0710308104050020,13,0x63b0d1e1cb053383ae1a563598a790d7a195034f865f96c5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7c00f4674803c007600e801c8038006e00d801a8034006600c80188ee1006000bc017002d005800ac0150029005000980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280240047008c0114022004300840104020003f) else (if page<3 then 0x17202e005b80b6016a02d00598ede016402c405800af015c02b405600ab2e0602a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025431b0b0b14080250049809201220240047808e011a0230045808a0112022004396f4010c21e80428084010602080408080 else (if page<4 then 0x1f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c20182030005f80be017a02f005d80ba else 0x27204e009b8136026a04d00998132026204c0097812e025a5be8096012b025404a40940127024c0494092012302440484090011f023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106020a041008181020202040007f80fe01fa03f007d80fa))) else (if page<8 then (if page<6 then 0x2f005dc0bb017502e805cc0b9017102e005b80b6816c103605ac0b5016902d020680b3816602ca05900b1016102be05780ae815c02b605680ac815802ae05580aa015302a405440a8014f029c05340a6014b029405240a4080f028e05180a28144110a050c22601420282050009f813e027a04f009d813a else (if page<7 then 0x36a06d00d981b2036206c00d78b1c035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce016f033621640cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c10181030005fc0bf017d02f805ec0bd0179 else 0x3ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6)) else (if page<9 then 0x46a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f6 else (if page<10 then 0x4ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236 else 0x56a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b8276)))) else (if page<17 then (if page<14 then (if page<12 then 0x5e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c1730e7c05ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6 else (if page<13 then 0x66a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f5 else 0x6e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c05bf01af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336)) else (if page<15 then 0x76c0ed41da03b307640ec41d803af075a0eb01d583a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb0375 else (if page<16 then 0x7e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d05bc41f38b0a07cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e183c207820f001df83c4077c0ef41de03bb07740ee41dc03b7 else 0x86610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c2df6106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f5))) else (if page<20 then (if page<18 then 0x8ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a112c2250449088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434 else (if page<19 then 0x96c12d425a04b3096412c425804af095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b8476 else 0x9ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7)) else (if page<21 then 0xa6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f7 else (if page<22 then 0xaee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c0537 else 0xb6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc8578))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xbf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f30fc20bca17902f185e20bc217802ef85dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dc85b8 else 0x170618e831c86380c6e18d031986320c6218c0317862e0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06151c3616e830910b80c221840307860e0c1a1830305860a0c12182030386060c0a181030186010c0017fc2ff05fd0bf817ec2fd05f9) else (if page<26 then 0xcf219e033b86760cea19d033986720ce21a403468dee0ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f0dfc0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a193032506490c90191c32306450c88190c32106400c7e18f431e064b else (if page<27 then 0xd781aec35d06b90d701adc35b06b50d681acc35906b10d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a78b80869d0d381a6c34d06990d301a5c34b06950d281a4c34906910d1c1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a else 0xdfc1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b0c36106c10d801afc35f06bd))) else (if page<31 then (if page<29 then 0xe761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871b0e341c64b7f87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838293df0e081c0c4180e150e041c0438006ff else (if page<30 then 0xef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e9019043a387462dfa5c103a287440e861d083a087400e7e1cf839e873c else 0xf701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c88e3e0f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd0779)) else (if page<32 then 0xfec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f7441f87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f7628583dd07b9 else (if page<33 then 0x106639f44190831105e20b8416882c105620a8414970a1050209c41308251048208c41108211040207c40f081d0c261b1040e08191030205c40b08151028204cb79970010245be04088810101c2034406080b101420244040807100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f7 else 0x10f021dc43b087510e821cc438887010de21b8436886c10d60580434886810ce2198432886410c4218442f885e10ba0eb842e085b10b4216042b885610aa2150429885210a22140427884e109a213042508491090211c42308451088210c42108400dfa20f841e883c107620e841c8838106e20d841a8834)))) else (if page<40 then (if page<37 then (if page<35 then 0x116e22d850688b5116822cc45908b12dde22c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e18902234446088b111422244440887110c221044188821102220043f887e10fa21f043d8879 else (if page<36 then 0x11ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846296ec1188230c46108c1118022fc8a208be117822ec45c88b8 else 0x126c24d449a0933126424c4498092f125c24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091b1234246448c16f0122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f8)) else (if page<38 then 0x12e825cc4b9097112e025bc502896e12da25b04b5896a2ddc25a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937 else (if page<39 then 0x136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c289841dba260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb0975 else 0x13e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4))) else (if page<43 then (if page<41 then 0x146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285450a0a13142428445080a0f075428305058a0a141228205038a0614062808500811e140027fc4ff09fd13f827e84fc89f813ee27d84fa89f4 else (if page<42 then 0x14ee29d853a8a7414e629c85388a6f14dc29b45360a6b14d429a4534044814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38 else 0x156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a78)) else (if page<44 then 0x15e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c571015515c22b8056f88bd2dfc2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8 else (if page<45 then 0x16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7457d0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c01245860b06160a2c105818b0216022c0057f8afe15fa2bf057d8af915f02bdc57b0af5 else 0x16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417042e045c00b7f16fc2df45be0b7b else 0x17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc) else (if page<49 then 0x187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc else (if page<50 then 0x18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c49188e31186228c44188631086208c40187e30f861e8c3c else 0x197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a00550317194e32986528ca41946328865080271940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d))) else (if page<54 then (if page<52 then 0x19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd21f7833406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba else (if page<53 then 0x1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34305070d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb else 0x1af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a905bdc6a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a)) else (if page<55 then 0x1b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36785848d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d79 else (if page<56 then 0x1bf037dc6fb0df51be837cc6f90df11be037bc6f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db8 else 0x161a38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a471408ba13f65bd87138e261c4a38907118e221c42388070f8e1e1c3a387070d0e191c30385c70b0e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe863e1bf637e86fc871c)))) else (if page<63 then (if page<60 then (if page<58 then 0x1cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7a38f071d8e3a1c7238e071b8e36 else (if page<59 then 0x1d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d365bc874d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811cfe39f873d8e7a1cf239e083b0e77 else 0x1dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee20bbc3b8076f81631db83b6c76d0ed91db03b5c2a316ed1dac3b5476a0ed31da4218c7688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb8)) else (if page<61 then 0x1e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f2010e43c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f012e123c0077f8efe1dfa3bf077d8efa1df23be077b8ef6 else (if page<62 then 0x1ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f34 else 0x1f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f74))) else (if page<66 then (if page<64 then 0x1fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f605840fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f823efc7df0fbd1f763ee87dc8fb81f6e3ed87da8fb4 else (if page<65 then 0x206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff6 else 0x20ee41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c411482210432082410081f903e207a40f081d903a207240e081b9036)) else (if page<67 then 0x208442d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b2114422484410872e0e4218842908421064208840908020fe41f883e907c20f641e883c9078 else (if page<68 then 0x21ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485b90b6 else 0x226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f7))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then 0x22ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150160e453c8a7114d2298452c8a511492290451c8a31145228645088a09140227e44f889e913c227444e489c1137 else 0x236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232412b88c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc9178) else (if page<72 then 0x23ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7 else (if page<73 then 0x246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f7 else 0x24ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237))) else (if page<77 then (if page<75 then 0xd604ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b8a70252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c1277 else (if page<76 then 0x25e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b5 else 0x266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f5)) else (if page<78 then 0x26ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336 else (if page<79 then 0x276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb9376 else 0x27ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6)))) else (if page<86 then (if page<83 then (if page<81 then 0x286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f7 else (if page<82 then 0x28ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437 else 0x296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c1477)) else (if page<84 then 0x29ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7 else (if page<85 then 0x2a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f7 else 0x2aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c1537))) else (if page<89 then (if page<87 then 0x2b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc1577 else (if page<88 then 0x2bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b7 else 0x2c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f7)) else (if page<90 then 0x2cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c1637 else (if page<91 then 0x2d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c1677 else 0x16eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b7))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 53, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5877) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5868, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank26764) j)) : ∀ i<5877, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
