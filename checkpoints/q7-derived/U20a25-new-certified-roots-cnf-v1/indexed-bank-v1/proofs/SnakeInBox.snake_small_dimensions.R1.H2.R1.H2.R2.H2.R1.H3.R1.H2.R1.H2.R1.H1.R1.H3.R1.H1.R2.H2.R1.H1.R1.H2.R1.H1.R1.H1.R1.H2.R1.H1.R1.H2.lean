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
    let pair : Nat × Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010080302e9019d5b31e61f0918160a0709180c0230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907031b02bb019609021f20011e09033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,552) else (0x8042511070504030c09030425040c030309070133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a701de0207070a060401872f34bb0264071110080501cf140d0305018730fc01da01f11807090705018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a033383224f1329100421080201af143c031e03050700,504)) else (if page<3 then (0x32c542021c570729070401c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401da6030670809072011090401c1300707040336f22d08030418060201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c30419030402ea670305070207091711100b0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c06020199600f09070928070501e333cf18600f0907072307100b0401e333cf186f0907072a0709050a0c0204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a04251004036f1009170a0710010209030c0c01071c0d0709031f07024501a520606011050909080f090810110a100133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f0309050800,602) else (if page<4 then (0x1b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f0712040536e60907090f083007022f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907033192743b1804042f85028338019f0907090f0804359919780f0702100807191f0b0236da0c44030336da0c35030436e605300f1c0c050700,621) else (0x1b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e06020708090315031d0c080202850804032d080705080201c01f190703021f07015c2d34a93710201f010907180b04319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609180604019d2f8603bb100f09070612090410180266040a61600f0907090f070430b501b1100f091206071909035a5b02d131e6100f090707110f0a100d02318a018040200f050334e9447c0f2808030e07090a02328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040332a55940241b09180318090101fe0109050310040d0c2501160c01039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f30290714050600,607)))) else (if page<8 then (if page<6 then (0x32ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a320701038c0c090329050436f210020510038c1c09031904062d09012c01b4019d2f8702ea6708090718182c0c0101f730cf018010313706023192740c2f040401e301f72f8503bb100f1018080304892ed802ea40070306081710090f0c032d33a402840838410e010207180b04030c09031505042eea1b02bb11026d2f11080407080a0f04052f8501eb500180101f090807190a0232c62f08060201a0060433c6280f062208112b080132f003e70718180503029033cf0187070207071108032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b72802042c5b34d6090707110818090230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca0749070301da071f030403050202021b0604018730fc03cb0f09070907055b30fc02cd027c071f020f090430a403e10207070a0605338c03cb0f03082d35a1070809050701d60305021008071908035623018703045b34b8020634a83d01a2030501c01f0811040303860d01020712060711080a030187029032d57a3a05042c01b4019d31d9186708090707230b0401872f34bb02640708241607070b0231a93001873a07010624080130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321050700,651) else (if page<7 then (0x1c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e010702041420080501910f09181a0607051c09023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f06111108182201820901018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a18040849090136de080c030336da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f050301e302d130fe681f09070704019d2f8601eb20301720280810280b0203180f032f8502b30180400f083c050800,611) else (0x1c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350f030201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0132ac2a56402a15090810090a0201c0201807040201c020020401cf111e030301c038020401e0180601110501018037190c0616010609090402d75028060105040612100a011001d0100e010504060a060a00,430))) else (if page<9 then (0x1d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a0360019708090732060436d701086001900f091f1a0f0f080201b7308503f50d290408070c0c0a0201f730e7754b20030d050a090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12111e01090f070800,489) else (if page<10 then (0x348f01ad020601a7080623040501af300811040401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106050c080a00,584) else (0x36cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020201c02718180701090700019e162ef002a36818180a15690a0161480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f78040201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330a402a301be0230050402a301c0012f0807060232ff01b808030421060101c0300807031e0601329702a8040201972006022d33a95001a80711100f20090333ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b9231107051c080800,457))))) else (if page<17 then (if page<14 then (if page<12 then (0x180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d0103860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136de1110080719060336ef1008071108060336ef1008071207071f0801594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702058f31bd3b12030b110704379903041701020c070236fb1b0a170304080708012a060903020418060a09000180010132a91d4203021010020218010308084003012001031001b32d080709071101201e023e0d0120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e090400,423) else (if page<13 then (0x19d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020503028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f00206018070020601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a0702038c0c41030436da113c030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152405027c3b18111807083010151c03110d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401895b31cb01fc140b25015a200a0501c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd010104920b0200,513) else (0x20e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f180704423e601f060b0f0a080435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014002020d0400,422))) else (if page<15 then (0x3381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100e020f0400,382) else (if page<16 then (0x36f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a020330b801c03f03550503202002022001031010100301019c2f862d01dd01861a04060f070f300a07100f0230b61801a83f0a0806090f090102bd30a202b930093b0412071f03270c040180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f030204380601019c2fd0402402019c06081010030c1110070b0648301301500a26262a050104872f8603a9096127060103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e18100600,577) else (0x1be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070131b20185021026120e0a26090133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917110700,434)))) else (if page<20 then (if page<18 then (0x6001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605140700,472) else (if page<19 then (0x40010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a72150b00,462) else (0x2f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180041c170400,498))) else (if page<21 then (0x2f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1607190800,442) else (if page<22 then (0x42002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2040190500,402) else (0x1c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc0309182105024020201b0400,460)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x4001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c060235af019b200a0711060140010302100202080810030120200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fa8018a01c32004170a070230b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f862d4d4001920e060a180a040a100a0509100330c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030130fd727868081007050c48160911330e0120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac021d0300,503) else (0x2be30a102d31e0110301918070719110d020180403f030401c7041c18030e060232c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022f85028b01c0030532ac0107019d31910180403f05043191552b400f30060435aa202060200a060335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e060201ca2ebb1d01b201f807080a16090720070a070910015a5a019c2f8602ea4007080a16102019080e0132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff06082218181f0700,551)) else (if page<26 then (0x329c020457040232b20e0203328a084f0302404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f030332951b02062f8602e9091e0a10071208042f8602ea170f0a1007080a260a0320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040001f831c010010608061103030b01a90c0102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08022d33c1610d12080f0b071701060b07071f1111020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f0a0401f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e0729080132e90180630c10090809270901019e2f85028b5543283f070230a3028b5553180f30070231d702da063a191828172109010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a0801713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050231bc3702b7030732c4690282030e2a5030080301e35b30a102d378180707191110200c00,584) else (if page<27 then (0x1801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101105022d3298019901f007080504180903200c0136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c060202cd3e0503300a0e07022d31ba5a019501f807080927110a0334a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f8602ea054a04042f862d02ec1804052f8602da10181805072f862d4d4001a010180e0a1007080a26400f010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b20602033286045720210500,424) else (0x6f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c090101c0032d0807032607000180010150010135af7c15460401080102044002012020250300,351)))) else (if page<31 then (if page<29 then (0x100404290400018731fa100302019d329007090189050133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107171106033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c2007013291186818040132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c030232a93d3112040133ad0704057b050233b8010432d7350e720e050101e301f72f8503a32f08090720110a022d01b331fe01c8280f091801150a080c0132cf3010018304022e6f30a901c01f083a07032e319601c01f192906033397205906280500,480) else (if page<30 then (0x5b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a030333ae4f0203019d2f8603bb1f4005020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a0702019d32e0020432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f2119060201f62f8602ea05210a1007080a150109070e040230e001ef0830183806711305200c032f34b86b07211706035b2d31ba1d019401f806061c0f0e08090711010e1112025a01b530861d01b101db0c19080a0e07010907110807070a140201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b024001031002060301400404290400,519) else (0x34ab0104019d3390020432fa02080b040132857c040a04013592051a400402329118373709050601349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad70040201b430a302f210306b0602338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b377030334e57202032f34bd026b10050231d90187020334dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe010433df010535b20e79030434b9010634a90e7801070140070110010308023e030131d901870803030233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501822020290500,443))) else (if page<32 then (0x40010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f03015a2e31ae01e0100f09011604330c0c01338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131ba021e740402018633d20c1f1108071f1909030c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc03091820050130a303ad0261040230a301b301c020180711014c0f0a01019d3290040183040232857502050e2c0600,420) else (if page<33 then (0x28e31a16201a10e113f0a02080b0a01090e032d592d32ab018f18110807090712070f0207100301f00f020501f106080306050301f00f05030401ff030204040302bc32ee0838410f060532f37c010e070218070201f00f050517050235af7c0f09031520070135ad7e0f0918011f07012c0187328201af091830120707080918021e0f017131e66b0f0918060301f00f090315031d070101f00f06220402029030d102c920135d090718090233b301866a0e01051c071909011b01db762b4f0f0306210902070809010f0809070231ff01f00f0702180306170901019e31cf1623087f060201811e210303019c30b858682018071101073f0b022f8501db3001cf060a06032d595b31dd2001a719100f03060116090720100201b3328301b718110f0907120e08090c0501ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e061c4e220e12080233856a010e130e011108022f85028b0180401f20030e080102bf30861b02cd7e06090918160a022d01b531fc01f00f0918070431fc01f00f0903150115080202bf30a101bb0192060e29020f100f0901070f07020e0a070f15022d01b531fc01ff090711030c070a0201e55a30861b02eb06011305090807090f0901070f091810060a17012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08024330b701a2021c050430b858682018071101073f0a03018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818082f0800,658) else (0x1004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f070101b4019e31e6101a060a100502121629170e012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c330603019d2f8603bb030402e05b1f030332a9180a1504031030020231f201d429020c0c24070201885a01ca2ed803aa07121610200a0234ac0c2905051748070335aa1030030534a2172948211710070132bf3e090f090f0901182f0f0b010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b0701012e2d2d34a02020501917060a0c0133c43737030235b208061032301e20080201f831ce184f0403019d32e0020432ca010433c6373007040230861b018b01c3310b090810210e022f06090f0101800103400808030134a217092048380a063109002d2e31d902d10e340e285109012f861901f16040070e0b50090101f00f0302043806012f8601bb01d60a070907080a0e08090c0301ff0603073105015b33b301866a0708060433b301866a0906031e070201f00f03021c0502018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b03060531d001856b01020c06040192020b01091820300800,537))))) else (if page<40 then (if page<37 then (if page<35 then (0x182006010512010908070a0201c038072e02050209330707090711070331a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101c00f080a1701060e05500a0101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219080332ee08080511191107090f0a470a0d01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a0605012d33eb01800d02200e3b080401804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da01082fa002ba350a0e05052ee902e73f11070907125609012fa00188020e01c0171809071102550c01019c32904f030230a103a3020333ae18370302019d309101ff0603182f0702019d2f8602f04b0403019d2f8603902b1f050231de01f00708061a060231fa171010180502019c2f8602d10f3a1007110116400b0110023e310400,520) else (if page<36 then (0x2e35ab027c07050536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c040302e8338f7602070202030208070d01030137100004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060231d702e00310080720070431b601f803030f050401a33f070710050331b60108019d309b01f80303120d070302b803152a040501cb3807170404019d31f91a0c0905052e32d410111905061e21070704053f070304090712070201b718290601210f0702019b1c190703170502080a0a0201c03807280851360700,523) else (0x33a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f040301f8070f020707020f1209012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070201872d35a4060810061a08022d33a901ff03052f33ab018d720819060334a20f31480f05040199070701071206035c2d33a901807818060434a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e050534b96b020b01350104370900,565))) else (if page<38 then (0x1f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705032c5b32cf01f804065b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d060101990707080120060234860188056b07051c070301f807140d0f11060133ab01800e6a0f070210110f0a0134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06380a0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f08012d2f33cf081a025416092a0a0135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334ab08066a16050334b3066a070f1221370800,505) else (if page<39 then (0x220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050131a9018d01a6300a040c0f09011604330d0101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d07012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f021020380800,515) else (0x33ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010420203b0400,462)))) else (if page<43 then (if page<41 then (0x1c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f020501050c101d030e070302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a26190702010710090202ce040f0f1a18060301fd16290502110960080134a2070e221917060233cb080202030306082b031e07080202a4161019070a15070302a515101905020a100502590b012e338f0818040230f301f9261907050501991629050202180f080232ee152a18100851070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e1011480601019d31d8070810021e11090502120c0202e608080511190a0707090f0b03019c31d808060a07100818090a0501ca2ed702cb07090610120e1208070c045b33c7070f1019071a0502080a0c022f8502ce040d0229050c080702d30e0a0711070a070802d306080a1807070307070907110d0330a126018d01980102050816011f0a0709070f05075d3004018d151019070208100502080901471201019d2fd502023801c003041f021e020711263a100101ff030204083006013291552b0301580712161021060101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808303f0400,617) else (if page<42 then (0x19e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab01ff03020330070135b2047515040235af7c070e04022ff602cf7c0c092a0601463e7b122a0901060b10160711270e0101ff03050c240501021e0202041c0202081802025a5a019c2f8502e33f090712160a03101020030101fc03030618050235af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af018912140c050134a2110f20411f060333ab01800187020e050333d85101930418050233846e041f04032c5b32cf01f8071107071109022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a400400,523) else (0x18060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d240330233410600,370))) else (if page<44 then (0x8040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f05013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050101b5338310200a07090502120a0231f0018801b608330e21013f090132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c0701368b07280709190601124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400,389) else (if page<45 then (0x1f00c03091805012ff133039220190708101509011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd0273040335c04237030301e432f31f200a0709071101160b030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b97801070120060133c8160a08711f060110010308021e030110010308041c030107121610040201f708060a1805011010020231d101fb0735095706031808020233d4130186030334d001045b34ce1f030334e801045b34e60204348e010435b2010533cf0197070110050102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120040c490400,383) else (0xc040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f060130e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e4c0500,442))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x4040851040032ae290186320807180a070f061b0c0101f00f030204050201f00f06031805010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202a6010b029f100e06040705042810400b0101cf0e10110144060202bf080601073d3d070101f00e0105410206020f050119040633bc06110416100f0901390a0130b71b018301e0100f41010d2c0a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c0401804d0400,404) else (0x18219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d1018903035b31dd01e0100f0a060431d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c03010180010320080202020608510400,375)) else (if page<49 then (0x2e0150261190501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c0408030106550200,361) else (if page<50 then (0x1a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e5a0600,397) else (0x2008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030102bc33cf07280402368b0105019d31d858030502d131d8184007121607020201032d30eb0c074d340c1201800c1206021007020305071003020208090107010e1d02040c02020808100301048931e1043d0403028e33ac04402d150a070108650a1709050131d85807121609076108001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c18071227600b00,501)))) else (if page<54 then (if page<52 then (0x34e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a06313310090208010201f62f85038a180907080a1609030c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b008404305022f32f901c01f1108071012210a02318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c610400,400) else (if page<53 then (0x180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d101f80e081002200f310e0a0134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c020437090201e533930221070709071101160b022d35aa02032d35a8020334e57202032f34bd026b04030808080301100206030110040202020204030101e333cf0e790403038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d660400,397) else (0x34d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020035e1010101e134d50201358d01022d358b02022d35890180030102983f0402142404081e0901018901b532f3070810200a0709071101150e012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d40240040301862d328201a70809090f1221080601160e02020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07002d35b602013481010133d30101019d32e6020132d001012f34b001886b0400,424))) else (if page<55 then (0x338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090131cf1001f5031810101030090134a301021211051e1b01230a0131993401fc0102241d2102210a0134a30e08120f12070721100a0134ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff730200,473) else (if page<56 then (0x29f380705041808050909020f05050f08071b08080806080c02319601f008071805042f8501b301d728080207070211190e07030601110803051b06011106061a080612200601060b060302b61e122104045602eb0e01091006040e080703020e06040f0707050b030806080205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050150020e019f11102f0907110a0202d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f7c0800,494) else (0x30cf7501b608210f020807090301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e1007035b32af019f1f04052ed7019a01b807183a06040198019f07180406070708020707023808042f8501b301c0172105045b30fc02cb0738061b070401cf0108019801a60208019f1802201805045b32af01b707231706045b01f72f8502d20f3a06061001c0020701a6180228040601892d018801ca2ed702d2070810200a0b061001b0300804063e010701af290a030701b6082c0308038606011b07050706010708121707030707090709030703021a040803020c0e021e06065b33c70102040f10021c021a0b0502840e1122040602d7021e0218050211080201e11707050c050201e0190605330503019d30b801a0070830020f18090330e21b01833801a503100f29090430a201b101dc1d04040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d0605019d2eeb1b01bb0196310f0a100f0a03141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a08031612170307071007052f8502d908121e0908070612120c0307070907080401c4230d130a1005020809031001d010080a0706032e070a0301a7081209063305090101870a00,586))))) else (if page<63 then (if page<60 then (if page<58 then (0x1c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f050331c604080304290304080903200b020702b63707040507030503070a013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c080302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de021008030441080201b728080a04045001a807210f11010e08030106120f28050401910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807210101870900,460) else (if page<59 then (0x29e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f09100f05053801ab0d0b04191007030f05230305190f20030419010702be0809090f05061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f1704035b33ce0f1019070911080402d9082003050f06130f19050508060a20111006045b01f72f8502d20f41060502e12002062efd02cd2008040601b2019b1311190b060708052f8502df1f0c1103040705308a01c0200804030907080302ca3f070307100106080301d70a1a04040302ca460307110303070331e80e0209060f021d080401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b011c0103071101020409090a01380801870300,557) else (0x1c80718013905036001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a61803065b33c7070f0907022f080402c9010602bd31020502fe07180b070e06045b33ce0f101907090808042c5b30fd02d10f3a060531a2070f12280505101117030502bf0611020f081107055b33ce0f1022050601e920020602d00902082d34af020b0810020f1108060502fa010602ee0106100f12030632fa081002170a06063801073f030703060c1217070307070704121e0307020509070301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130f01870c00,453))) else (if page<61 then (0x18419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df03052d31f1018801b60821060501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba150901112706020c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0070909040402a7150a08063006025b319702bc0c0c02020f080401ff0a0e0a07052b0702019f180c1428050207080622081117070202d10806123005032d32fb01c038040432a101be2119040401cd01db0703050e10019f3b06010707080301f107030410050201f10707050b1201870700,486) else (if page<62 then (0x182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c0050531f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707031001b01028040501bf1001b03008070907110901321404030a041007011801a83f05040107070504090f0c01050304030e1f060301a201b20e310e050502d40e2a070509030d080301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72402041f1a030201091504080302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f07027c1001ae10190205030e0e02080c0231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d1003041f110c0309040f070301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a0703301d100304050402f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d401870300,582) else (0x380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c020100807050120020603014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b0316070401c103111020040807042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c01880700,436)))) else (if page<66 then (if page<64 then (0x1dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac0730030402ba29070908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0130ff2d029d070f12280710090202bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03012001031001030804020202023c030120202001890400,491) else (if page<65 then (0x1c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be4001060e018b0600,390) else (0x1e01f0302040806011c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c050108180201201002023c0410018d0400,366))) else (if page<67 then (0x33ab070920040101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103100103019d329709080402071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb0105111f1d0304030d070232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f0302040801900700,453) else (if page<68 then (0x4400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202432eac018b01ff11010f0708020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080120200202018731fa020330102001910400,350) else (0x18b0201c03d0502040602110a0202a1030901033806090c0902400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102ca0106051c01110a04060c060a0d01241d020109120109080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb28170321040301960800600101084001950300,434)))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then (0x3b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e410701349101031808020233d001045b33ce1f030302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c30070132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f0622190710070101c01f1907030d060102af281904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd04182024060201bb061f011e0401990700,382) else (0x80830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b0600,408)) else (if page<72 then (0x18b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc03121e040220010304100202020e30019d0400,425) else (if page<73 then (0x18010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f03020418070104111017030e06020703021c1703020c0802018b01c1023c090503018b01c33c0306081001a00800,381) else (0x2e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c01a50700,386)))) else (if page<77 then (if page<75 then (0x2a40a030f200510070133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e070134e301032d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090132ab01f807070812210702020e0201291001ec030d170409100406090c016f31e0400302083802026f329002033010020233ab0104019d32900709040230080801a90400,416) else (if page<76 then (0x1ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110010302083803011001030220020208182003013001023e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01014e0201fc0104142b0d08013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a1710101001ac0700,384) else (0x3e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f082001b00900,404))) else (if page<78 then (0x1401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc020121040201f903031e032006014e0201fc01040d2b0708012d31d74e020201f80304101119030201ba0e003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e070301990707080207070220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a070108380801b70400,485) else (if page<79 then (0x1e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e030201fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1901bc0700,412) else (0x33e8010402af11070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c02021801030808020218010308010304040401c50400,299))))) else (if page<86 then (if page<83 then (if page<81 then (0x10010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718011001c90600,330) else (if page<82 then (0x818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022001cf0400,324) else (0x601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e1040034f301011c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1001d90400,345))) else (if page<84 then (0x8020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034e301013381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040801e50400,307) else (if page<85 then (0x1e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f704000402060301040401f50300,289) else (0x1c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb02a10200,278)))) else (if page<89 then (if page<87 then (0x19302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c602cb0200,280) else (if page<88 then (0x18b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b0101019702f10200,278) else (0x7a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f03910200,257))) else (if page<90 then (0x5001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf0200,214) else (if page<91 then (0x2901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005303dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d03ff0200,242)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5877 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5877, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1562,0xce803e01c00a004c821c0e2061,60,0x10254641d195671f900fc88f305ec0bde022021b83d40c3421982e105b70902456c61e0f681d6a3bd4b07161e2c6258c8b170eeb15ce3bb0763933211e252989d40a701a6235b4a7d8d81195839940080a6f14185b30b670d2215e25b846888b121cb41cf03cc0d44194832b86628cad⟩,
⟨2150,0x65d81d00e106c03241520a004381c4082031,5,0x3d41cc410784488e65⟩,
⟨3244,0x1a6c07403841b00c9050024410e028,4,0xe603988732873c⟩,
⟨5877,0xda86c8758da6cce803a01c20c905802a414009904382000cc0640308104060011,17,0x15372ac8109c4080f6d173a583878616322cba23c066b8ee21dba453472d115f⟩,
⟨5878,0x19d00cc03841920b805b028013208804382000ec04101c00dc064030,10,0x24e15570bfc559026685ef10203db476a915f⟩,
⟨1008,0x1ba9d3666882800e106c026410e071030813c08203801b80c003e011,12,0xb6e0fc004083ea0c180e042ff001014de330c21b83f5⟩,
⟨1008,0x6ea758da6cce805001c20ce05d82e01620a004c824010e07903981c40d206102080e806e030,43,0x2cac55f8c300fba344823001d3064a04e0ac0158d2ae61efc04d03ea0b9203802db80741d023b182f783f000260040537915f15e25b84589043707ea0f50b6616ce1a06265860d8c4c15224ea06618b9d⟩,
⟨1008,0xd90e7401f00a004c821c0e2061,72,0x8b0016802b87ef044e0e1003a0081084e5464a9b95672aca55901f80b9d1e18596cb0696f611ca3ba84e5128224e449d854916f5115635c86b88d6d19b834c44cb0ce81a0634606d196eb002029bcb6d0d322de6453472d0cc42750330c433073c086e0fd41ea0cac22be186857896e11a222c483cc0d44195c33146568d2219485b30b670a0c⟩,
⟨1063,0x1ac6d3667401d00e106482c01520a4050026410e0800308104060011,17,0x15372ac8109c4080f6d173a583878616322cba23c07c10ee21dba453472d115f⟩,
⟨2506,0xdd4ec833a019807403841920be05e02ec1520a004c824010e080030810406e030,31,0x4de06e29175035a3bbcb1803092a623e0403810fb09025594ab50ecb0b6e3d904080f6d09e21528008114d1cb4330c8af83d42d985b38a7d9247⟩,
⟨2506,0x3753b20d6367402000e8070832417c0bc05d82a4140099048021c100061028010406e030,42,0x40862e070417f82f79057270a4f5865d8cba27aa52cc5ce8f8d1e463c7473e8f241d963c307c0965b2c625adcb0e160f2c1a582cb0509ca198a00408a68e5a22be0fd41ea16cc2d9c53ec92388fa⟩,
⟨1008,0x67401f00a004c821c0e2061,46,0x66f8d3019d0340c6b60da813942394775128224e449d85490a91263a109c92394fb1b020fc021b83d4195821989d4115f1988330c30d0af10e785b843cc0d111a885b686568d2219485b30b670cc5195c2c485378a0c⟩,
⟨1063,0x35edac8d36e6e840a19e0c805801c00db06b03241820b70580280138091044021c10007203881840b0020,14,0x2e805b717b617b45d286140cb4196c5cd8bcb1d403840b6e0c52⟩,
⟨1562,0x6f5b753b22d6385802020e006082000c205a02c014004001d,9,0xdc9182c4edc5f08dc50ba0175832d065b⟩,
⟨1063,0x1f00e006c82a414009904381c40c2031,84,0xd5833c809e8ce327842af87cd8f37173621d85d10bd80c342d6c08d05b507a8109c8fe096a1ed05920b0f165d2a6221947118e261dd63bb076389172b9e5734ae615d2266423c4335898f294c4ea062911590f682bb061e00102dd25b3cb690a6f1cb635bc6bf0d11132c368c94f0d3129e43508b7016e4083c1fec3e90a0c1cc82244a7b96e12db8399457796d507e05b88b7316ee195c2c48662914d⟩,
⟨1063,0xf807002a414009904381c40c2031,29,0x14a6139a4cc87708edd084e215444896d21418453494f0aef2dc45b985890d3129e453dcb770d422dc032b866296e42dc25b70b6a83f0⟩,
⟨2506,0x3e01c00d905802a4140099048821c0e2061,59,0x529899907b426981f80928962e1b92337467e8f18175c2eb04030d521d0039f4412883b1736209c5e58e101cb635bc6bf129e084e5748ae115cf131e3148576099614de28306d196e41a2234c4a790d422dc03990a7b96e12db8399457796d507e05b88b7316ee195c2c48662914d⟩,
⟨3236,0x19ba12585e41c00db04801c40d006102c0104060005,6,0x4c83d40cf0523c2af8a6f⟩,
⟨3245,0xdd4e9bb3a397712507002f20e005e02e01600a004e02000e204101c00c0040005,24,0x1b8a1f90192807702704edc6e487be23f8188c31591e60b9220442da96cf2da45748ae795692ba24ea047894a6⟩,
⟨134,0x1f00e006c82c01520a004c821c0e2061,61,0x86104a020421b83d4195a19dc7b416481c4638987758ec7266452989d40ca413940040b6796d21cb635bc6bf114d253c2bbcb7116e6084e30f0ae615c22a32573cad515d02ad257444c78c5215d82c484cb0a6f1418368cb720d111a6253c8a7b96e12db85b546a103f02dc03314b770cae⟩,
⟨2506,0x34dd9d106d82c4152091,4,0x27504de885a90b4⟩,
⟨3245,0x6f5b7539bacbb85001b60be05e02ec1640a004e025810007102080dc060020,7,0x372431191080b9220442da96cf⟩,
⟨3713,0xce036c1820be05e02ec1640a004e826412c088,5,0x10d7291446247b390f2⟩,
⟨134,0xf807003641520a004c821c0e2061,59,0xf5065680af0cee3a046c80f6e2c304c907758f1c1d8e4cc84788a9215224a04a5313a81948272804315692ba257484c78c5215d830f000816cf2da429bc72d8d6f1afc34444cb0da314184a7857796e22dcc2c4869894f229ee5bb86a116e0195c3314b7216e12db85b541f80427⟩,
⟨2123,0xf807002c01520a004c821c0e2061,40,0x109632909bd098f1850529862913321dc23b747320e6500205b485378d11132c368c506114d253c2bbcb7116e6162434c4a7914f72ddc3508b700cae198a5b90b7096dc2daa0fc02138086⟩,
⟨3245,0x1b4ed9169bb3a20d805882a4140099048821c1000790340184082030,18,0xab486272ba223184c79193232a314433c917f275042d485a16d22dc25b70b6a8996⟩,
⟨4738,0xdd567441c00c005b01e40e20680308104060020,21,0x665131e56a8ae715682acc189c475933214de34c4a7914f72dc25b70b6a96ee1a845b806628996⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨3245,0x24b07c03801520a004c821c0e2061,46,0x6fc10742966422091a92331c7a58c4b06960a2c6c3bd47758eec1d8e4a0833c8a9a1ac6396c94f0aef2dc45b985890cad109602182138d3129e453dc6d196e41a225b84b6e16d51a8433141f80a6f14185bb8b700cae⟩,
⟨134,0x7c03801520a004c821c0e2061,52,0x16b604c89e00bd81f383e8079d8ce3221448d43628e3d2c625834b05165d1dea3c707760ec726642a48a5313a8195a212c0430427253c00405378a0c1cb62bbcb7116e6162434446d196e41a6253c8a7b96e12db85b54b770d4207e05b806570cc5⟩,
⟨1063,0xda76c8b4dd9d107c03801b608003c81c40d006101c00c0052005,21,0xbcc107a46880e8117f0d3a5298ae1154d2a8823c4ae795cc0292263c62900132dc25b70b6a8137⟩,
⟨2123,0x12583e01d20e005b02c0140099048821c0e2061,64,0x1f3459749ea0e9219c64314099143416c836c85ad90a026d813942db94580bda3b207630ecd1eda36b02c70c510b8417c80a4928211d64cc82a516d21cb604dc8ae04270eb61ce804309961a6253c8a7b8da32dc83444b7096dc1a84331453796e000202bbcb6a83f02dc45b9858916ee195c157c54d0a0c⟩,
⟨3245,0xda76c8b58f9ba133092c3320da06482c0140091044021c1000790340184082021,12,0x2a5e57442b0098f0b1c16106d605a10b8417c84cb055f⟩,
⟨5877,0xda76c8b53626612586643200da06482e81600a0048822010e07903881a00c20500278104060024,21,0x8251758570866e95cf0264263c5ad858e1d2c36b000816e614de5b90b7089960abe45fcb08160a⟩,
⟨2249,0x133092c1f00e005b82c0140099048821c0e2061,50,0x8620f8d1e48507c4649196232a5bd44b5813722fe2f2c717114f2c745828a1a0b9b1c003bd47638e5b22b8109c3ad873a010c265869894f229ee368cb720d112dc235085378a0c2dc0004057796e216243314b7316ee195c5b70b6a83f0⟩,
⟨2249,0x92c1f00e005b82c0140099048821c0e2061,53,0x83d2b822eb03a38cdd02642d6c74b0c51029223c44648b9b2c202f2c700160a1c5c3bd4763914f2da4396c09b915c084e1d6c39d0086132c34c4a7914f71b465b9068896e12db835086628a6f14185b800080aef2daa0fc0b7116e616245bb8657117f⟩,
⟨2123,0x4960f807002c0140099048821c0e2061,58,0xb2e8e921d664314a1a0db221404db027285b728b017b47640ec61eda163865685c20be40524425928211d64cc8464854a2da4396c8ae04270eb61ce804309961a6253c8a7b8da32dc83444b7096dc1a84331453796e000202bbcb6a83f02dc45b9858916ee195c157c54d0a0c⟩,
⟨2249,0x6eab3a20f8070030013609003881840b40410148080036005,26,0x2b205c90be018b4ab483d42ba2025c4c796d214de344469894f229ee5bb86a116e0198a26586d196e42dc25b70b6a875b⟩,
⟨2123,0x24b07c03801600a004c821c0e2061,30,0xad5154e0cbe02f821b83d40b18162c62988c90cf0212c54d117f0abe0040b690a6f14183444b7096dc2daa3508662873a010c5b8065703f0⟩,
⟨3245,0x69bb3a224a0ce06681b40bc05d0280132091047821c03c01c,9,0x10320b6616dc8c585ed256e39d873b96d2⟩,
⟨2087,0x1b4ed6469b443a19006482dc1600a004b024411c08804381e40e2068030810406e029,10,0x3a395c119fa209c6fc0a6f2dc85b84b6e075b⟩,
⟨1866,0x6df3645a6d13389283320bb04c824410e07903901c40d00610280120082029,7,0x1d28992133913981d6c9d41332⟩,
⟨5877,0xd37674449419c0cd03681780ba050026412208f0438184082021,3,0x32b42e105f2⟩,
⟨5879,0x8301c0080030816c0a004101b808003e00e,3,0xda8a9c95a8⟩,
⟨1697,0x6d3b64226710682000f20710340104052024,3,0x1a84ae7075b⟩,
⟨2087,0xf807002c0140099048821c0e2061,61,0xcad0b885bdcb7a87be0fce4adc3a50e770746209c7060bcb1afc38b88a913a81cb605244788ec72c205828afa16172c163bd4999115c084e1d6c4cb0aef2dc45b9858915660d425298425813700201ce80430d3129e453dcb770da31a223508b700cae198a5b90b7096dc2daa0fc05378a0c⟩,
⟨3019,0x8003c81a00ce05601f00dc0600290120078030006,7,0x710a8e84972a94253436a869e⟩,
⟨3245,0x3753b4ed646a6f37424a10e87001c00c905c02c0140096048022010e07903881a00c205b02080a4042018,41,0xbae104a37245d113b71736371473e0a681bf0337467e8bcb23f847988dd05ed0cee19c82f900132d9e4ea00ac08f126643054aed96cc07a802e0a8c15c10d42529809b96e42dc229bc3ad8010⟩,
⟨3790,0xcdd65dc49419a0b005001c00da06c02e813208704001840b605002080c004001f,10,0x6340ece0cbe20448c586100c2e4ea047894a6⟩,
⟨1632,0x3e01c00b0050027c13208e04381c40c2050,60,0x124e37246380cfd0cc0415c6fc01582c3856a0af106a1026e32b4413960a1dea3b1c999014911e25298718115c084e1d6c4cb0a6f002045489d4073a010c34c4a7914f71b465b906888d42198a35bc6bf16e11cb62bbcb710b122db85b541f80a0c2dcc5bb8b6916e0195c15288f3084b⟩,
⟨3790,0x1f00e005d02c014009904381c40c2050,68,0x100c2e6c3fb0e7c1cf619802f68ece104a5b50b0815a82d980f5005c15182b8226b83110cad104e582877a8ec726640524718115c084e26588a913a81ade35f872d8aef2dc42c48b7316d20a941d6cab306a1026e004039d00861a6253c8a7b96ee1b4634446a10cc52dc85b84b6e16d507e023c4a53084b14de2830b700cae⟩,
⟨3790,0xf807002e81600a004c821c0e2061,66,0x87910d625c420448c58e7e1cf8075c7c68f3717362d6c5d10b6417b03b3800996d21cb64ea04788ec72c205828b0b960b1dea4cc88ae0427132c2bbcb7116e6162455981ea00b82a30570435094a6026e34c4a7914f72ddc368cb720a6f0eb61ce8043084b1a225b84b6e16d51a840fc0b700cae198a28300080827⟩,
⟨5877,0x21c06f027004001e006,2,0xdf0393⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1632,0xf807002c014009904381c40c2050,67,0x39f033005ed2dee5bd45cd874b104a004cb1d15122d980f5005c15182b821a8409b8cad104e582877a8ec7029223c4718115c084e1d6c4cb0a6f0020454839d00861a6253c8a7b8da32dc834446a10cc51ade35f8b708e5b15de5b8858916dc2daa0fc050616e62ddc5b48b700cae0a944ce49d413241d9c4cc8a53084b⟩,
⟨1632,0x7c03801600a004c821c0e2061,58,0xa5994c8278444307cd0f8d1de83cdc5cd8b5b17442d905ec066026484ce4767165b2c74583cb06960a1dea3b1c9991152294c4ea04258e5b22b8109c3ad873a010c265869894f229ee368cb720d112dc25b706a10cc514de2830b70001015de5b541f816e22dcc2c48b770cae⟩,
⟨1867,0x5e40e2068030814008203801b00a4048006,9,0x1d0104a1a74ae1154d2a88573cae6075b⟩,
⟨2087,0x4960f80700280132087038818406c021,68,0x2b142afcadf8ad6107a3e685d613c219ba338c86201321b642d002c705890b18263c3a58ba2173650d0b2e8e001c3a3bd4763914f11d623c40098e5b026e4570213875b0e7402184cb0d3129e453dc6d196e41a225b84b6e0d42198a29bc0080aef2daa0fc0b7116e616245bb82af917f0cf016842e105f214185b48b700cae⟩,
⟨2123,0xda76b23536266125833010007a03c81c40d005001b80c0052005,12,0x107a57045d6074719ba2e780990db216b65b90b708137⟩,
⟨3245,0x3645ac7cdd03681b00cd0648280132097048821c03c01c,9,0x11bf1cdc16dca2c05ed1d9039e876310c4⟩,
⟨2123,0x1b4ed916a6f37426612583a81b40d8064828013209104382000f407903881a00a003701800a403c01c,20,0x107a57045d6074719ba04c85a00b9b286838007b68cad10965b9872d96e429ee5b8409b8010⟩,
⟨2087,0x4960f8070028013208703881840a0021,55,0x1f803d40cdd100c2eb05cd882510763800ae095661dea3b1c35093321096396c09b915c084e26585378aef2dc45b985890a9a0be4170833c16d20b1c0524413875b14181ce80430da32dc8344469894f229ee5b84b6e16d51a840fc066296ee2dc032b8008055f⟩,
⟨2087,0x24b07c038014009904381c40c2021,41,0xf6d1c0032b45cd8b5b17442d9041386780b8417c8b690e5b22b8109c3ad873a010c265869894f229ee368cb720d112dc25b706a10cc514de2830b70001015de5b541f816e22dcc2c48b770cae⟩,
⟨2123,0x369da6ece8830016e08003c81c40d004101b80a4048020,9,0x6a12acc25ac31396e42dc25b70b6a875b⟩,
⟨3245,0x6d3b645ac707001e40e206803081400820360148090040006,16,0x3a0209434e95c22a985510ad495a82b4c19944c7874b14de26583ad88f1⟩,
⟨2087,0x12583e01c00a004c821c0e2061,49,0x8c90b1c38005a00b9b173c2e885b20cad11e2212c77a8ec72504209c54d117f0abe004c72d813722b8109c3ad873a010c265869894f229ee368cb720d112dc25b706a10cc514de2830b70001015de5b541f816e22dcc2c48b770cae⟩,
⟨1866,0x6df3645a6d13389283320b104c824410e07903901c40d00610280120082029,6,0x7e6074a198a39949d4160a⟩,
⟨2123,0xf8070028013208703881840a0021,75,0x406882211c221e4421433b8b5b1b8a41d04190a681bf0337467e8bcb0ce417c82a50d6300265b3cb690e5b1ade056054893a81d8e576cae086a1026e30540a488f12c14585cb0596372c1a1d2877a933222b8109c3ad89961a6229bc0080aef2dc45b98a5308270cc01ce80430da32dc834446a116e0198a53c8a7b8d7e2dc25b70b6a83f014182c48b770cae⟩,
⟨344,0xf8070028013208703881840a004e,67,0x341867e8dc91bf047b073e0ed40bda5bdcb7a8b9b00265b4872d8d6f02b02a489d4014911e23b1ca89160a104a5b301ea074a1dea4cc88ae0427132c2bbcb7116e60cc035f858900b82a30570435094a6026e34c4a7914f72ddc368cb720a6f0eb61ce804308271a225b84b6e16d51a840fc0b700cae198a2830008084b⟩,
⟨344,0x7c038014009904381c40c2050,38,0x3f007b019ba20185d601580c44212c412883b0eb623c4ab315c10d425298413813700201ce80430d3129e453dcb770da31a223508b700cae198a5b90b7096dc2daa0fc05378a0c⟩,
⟨134,0x3e01c00a004c821c0e2061,82,0x2bd03670bfc17c883f0c700bda204478713451cf80e8ca5996cc28b0075c9e103d41ee03e347cd0e001e6e2e6c5ad8ba216c82f600ac165b0170583cb06960a2a725460ae095661dea3b1c0a486a1266423c45489152294c4ea0413866022b8109c3ad81370e74021800980102da429bc72d8aef2dc45b985890d111a6253c8a7b96ee1a845b8066289961b465b90b7096dc2daa0fc06570a0c⟩,
⟨184,0x3e014009904381c40c2031,56,0xb6a43c808d0f6416b654c4b0713f12b9a58c87d0098f1e56597462908661cc63b84773129e0e7419ac3ad88911cca0040b6796d214de396c6888d3129e453dc6a116e0198a26586d196e42dc25b70506115f15de5b541f816e22dcc5bb86570b1222a44ea06618086⟩,
⟨329,0x1b4ed9089981d40e1064830416e0a9050026410e041,6,0x5490e261dd44a7872d8ef7⟩,
⟨344,0xf8050026410e07103081600a0036,46,0xaa795c4028020f43760bac19ba33c86108a5a0e9604dc39d014910683bdc4758013002029bc57796e22dcc2c486888d3129e453dcb770d422dc033144cb0da32dc85b84b6e16d507e032b85060cc42750330c04300b8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1632,0xf8050026410e0710308140050021,44,0xfc00eec66e8806175820d041f08260e745b6c57796e22dcc2c486d191522750330c1fa883b104a5708ae7892002b01a2c04316e41a6253c8a7b96ee14de3444b7096dc2daa35081f816e0195c331450600b8⟩,
⟨1632,0x7c028013208703881840a0021,44,0x11421ec022e07e019e4337402b869f028e09f009b866010765708aa695d12b9e24800ac06700d1600405378d111a6253c8a7b96ee1a845b8066289961b465b90b7096dc2daa0fc06570a0c2750330c04300b8⟩,
⟨1866,0x369da42ce885c01820b103881a00c20500278104060028,12,0xfc01bdc66e88061758209441d8a6f2dc85b84b6e16d5⟩,
⟨2087,0x6d3b591a9b0e406a01c20d806482e0152097044021c10007903881a00a0030,14,0x990ce316b648d436293f11f023e807658ecd00204a78b7216e1⟩,
⟨2110,0x6d3b591a9b0cc83c81d40e806c032411008704001e40e20680330140060024,14,0x9e08b5b1f3839400990f3b2976337467e80102dc85b84b2d960d⟩,
⟨2123,0xda76c843501780a004d822c0e805c02d815208804001e40d006702c81580820370180080030006,13,0x49403881bc02ff0f810c7a22b091a899219c625346730996⟩,
⟨329,0x7c028013208703881840a0028,58,0x9e883e19ba212c49c09202ad25738a8e95572b885704adf874a1e5658c447588342c1e58340a48826253c1ce82a5001300205b6c5378a0c1cb634446d196e41a6253c8a7b96e12db83508b700cc51988457c57796d507e05b88b7316ee195c2c488a913a81986021805c0660⟩,
⟨2086,0x369dac8d3767443321780b803c81c20d8064825811008703c81c40d006102b014009e04101b00c0048020,30,0x3159569140c26d0ae588c00f6022d0a6407e014e820f866e8cfd1a9c20185d70bac104a20ec6628a6f2dc85b84b6e16d5132c23acb1d160a⟩,
⟨2110,0x14e0a3049819c06602f01580a004f02400d804e006,5,0x37b0720074c0e701d0⟩,
⟨344,0x7c028013208703881840a0036,74,0xa2c0f6b285839cc5ad8dc507462cb06c50d8d06f62afc4c906e90dd820f80e806f00d3a5530ab8158a2a885704adf95c5104c2ee862908341850304c6180ef71d8e1d2c0ac08eb002629bc72d8d6f1afc34446998d3129e453dc6a116e0198a26586d196e42dc25b70506115f15de5b541f816e22dcc5bb86570b122d8c330c04300b80cc004dc0a48010⟩,
⟨1867,0x6d3b4dd9d10bc83e0100071034014008203701800a4040005,17,0x7b00fc03374311083b0d3e051cab495c22a9a5744ae796e42dc25b70b6a8137⟩,
⟨2086,0x6bdb58e19806c02e0140099044021c0ac054,5,0xbe721ea3b207b20f6d⟩,
⟨2123,0xda769bb3a217003c81c40d0061028013c08203701800a4040005,24,0x506553002b956608a2188845089b40f601ef83f00cf219ba20185d60825107629bcb7216e12db85b544cb0137⟩,
⟨329,0x3e014009904381c40c2050,56,0xf601f803550cf200ba188866e814704f855a43a3954c2b885704ae0084b106820984b989380e96056009b81490cc00040b748a6f1cb6344469894f229ee3508b700cc5132c368cb7216e12db828308af8aef2daa0fc0b7116e62ddc32b858911522750330c04300b8⟩,
⟨344,0x6d3b6420e1068032418c0b80548280132087,11,0x3b2c7c08f6d1dae58ccb07965d1f404a7872d915f⟩,
⟨1632,0x3755b4ece883e0100071034016008203701800a4040005,21,0x7e0026233c83d80cdd0c441a7c0a395692a9a5744ae789202dc026586d196e42dc25b70b6a8137⟩,
⟨134,0x1f00a004c821c0e2061,64,0x240e50eca150a9828b0237078594c829664f507cd16882cb658e87c6960f2c185834b050f701de83bdc76388eb0cc01ce80ac0f3717362d6c3438bc217442d905ec0149017045489d4115f198602186988d1129e453dcb720e5b2dc22bbcb6e0d422daa0fc05378a0c198a0040b7016e22dcc5bb86570b12⟩,
⟨184,0x6c881f20ea06d03201600a004c821c090028,8,0x1dc81cf0b708aef15e25b88b731153⟩,
⟨329,0x6c8b4dd9d007c83c81d40e0050026410e0710240100062028,51,0x501c9b014b328d63cd078712e512d44ba899908f11c2646649b80a2f276a28407080e0c146857d01ea160c2c16582820c96b52d5e5a74b428e2e1c6438c07700ed022c0396c05c08721122358c8a9917f29225b30b6716d8135c273c9bf0a49⟩,
⟨344,0x6c8b3a00f907503201400990438120080028,10,0x3860a4001702bbcb7116e62922273c9bf0a49⟩,
⟨1008,0x6c8b58fa6ece8099844821d0e006403180f907503241400990438100050010,22,0x9b813b51c26285450803c2148c5b5c39d8e8f07a8454cb6616ce1cb65ad4767916026fc45fca488a49⟩,
⟨1867,0xd916b1f3a024b07c83a81820a90500264110087,4,0x1dd238b0a48937e⟩,
⟨2086,0x4600f907903a81d20c9,3,0x52cca039409⟩,
⟨2100,0xd646a6c4cc24b0e403e81d00d8064822010e04e,5,0x13f01c96507c5cd8b9e⟩,
⟨2123,0x369da9bce8092c1920c1050026410e08003881a00c205001b00c0050011,43,0xe082d10081013c5468a988dc52b865700ae2870410684dc09da93b6266a1c1c3a580102dc05b98b770cae22a6273c72d965d2d6a2098767916026fc45fca4894fd010c3314b720d6f2dc2360c47883fd⟩,
⟨2123,0x6d3b5379d0050026410e08003881a00c205002000d8060028,42,0x95e92e72466234c71e8e2c1e383b1c39d88ef2dae291842583f011e25b807180e2e22a65828b0615f42c1658c4b068e341cb62098767916026fc45fca488a4902b02c48b770cae29fa021866296e1⟩,
⟨1008,0x6c8b58fa6ece8089043a1c00c806301f20f007503a01c00c9060828013208702000dc050010,29,0x146b1e683c3871012e5233225a89750a2f142038309990eb307840fc01ea11532d985b3872d965d2d0a5a74767916026fc45fca488a49⟩,
⟨2572,0xfc06642000f907903a81d00d806482e0110087,4,0x1ca051a49af1361⟩,
⟨2676,0x1b4ed90e9b82e00a804001c40d005002680e8060028,7,0x20203798cdd0fba20c841e883b⟩,
⟨3019,0x369dac8d4de9b83900fc07403601920a8044021c10007103401840b405002700e8060028,21,0xa9e16602db45b995842afa3714ae015bf2b8a29d055f0b5b1f383e7c79b8b9b2dc835bcb708d83⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1796,0x6d3b5379d0070030414009904382000e20680308140080028,54,0x1c105a201020278a8d15311b8a570cae015c50e082f2c1fe93b507e01d2c6b180102dcc273c62a0e301c5c5974b05160c2be8582c50608262d5e38d0767937e22fe524452491601cb605608a9884b029253f40430b122ddc5b806570cc52dc835bcb708d83⟩,
⟨3019,0x369db21d1f05c0100071034014009a030,7,0x20203dc8cdd0fba20c841e883b⟩,
⟨3245,0x369db22d4de8fb3a026612587201d00d8064822010e08003881a00c205002700dc060011,42,0x48402f0071a2f844d385a2066402045b40b6d0b9a2cc0a8d03362b08574cabe95e02b865700adf8bcb00e42af86d90b5b1f383e7c79b883417362e7803280102dcc360c4e78c541a8a5b90b7083fd⟩,
⟨3406,0x369db21d1f05c0100071034014009e030,7,0x1f803dc8cdd100c2eb041e883b⟩,
⟨3694,0x6d3b643a3ece808c03500ea07403601920b8050026410e08003881a00a004f01800a0040011,19,0x52cc91a8f3b1f0237e438005ef07080e081d180812a34570c6a7001029fa396c39d96d7⟩,
⟨1796,0x369da9bce8038014009904382000e20680308140080028,50,0x91990731c7a07749990e4b1e6e32b45cd8e6e07fa0f507160e8f0e765b5c52307042dc8212cb708d6300260040b7311532d980524b700e352d9c5974b18960d1c68396c4130ecf22c04df88bf94911492056058916ee195c53f40430cc5⟩,
⟨2123,0x1a6c10e86a01e40ea06482e81700880438100074028,4,0x1c7e1c3039e0a40⟩,
⟨3245,0x6c8b58e23010e83e41e40ea06d036019e0c905b822010e04f,12,0x28b03e889a214b31e6851447258bba1e6e5974b578826⟩,
⟨3647,0xe403a01b00cd064831811004d,3,0x2dec7ce0fa0⟩,
⟨3245,0x1b22d4de9b849623007d03e41e40ea06d03241500a004c821c06c028,25,0xb7f1f3a3dac9e0946b28b03cec79c0e3f283e2d78a1a0cad1d8e20d038388f12dcc5974b050e3422c0396c41316e1⟩,
⟨3694,0x1ba913f85c01fc08003881b00a004f026811006000c,5,0x15891b920cdc5d70847⟩,
⟨3790,0x1ba9da76c874dc0fe07e02a00e206d034813c09a03a01b80c0050011,10,0x1ff87ff0dd436f46e286f319ba2dcc3ee8ce7⟩,
⟨3790,0x369dac8d4de9b83900fe07e03a01b00cf06482a011008704001c40d206102d014009e03a01b80c0050011,22,0x19c8b6d2b0855f46e295c02b7e57147370ece00e42af85ad8f9c1f3e2ee879b80102dc835bcb708d83⟩,
⟨3790,0xda76b23537a6e133092c3f01f60e403f81f80fa07c83a01b40d806482e015008804382000e206903081680a003a01b80c0050011,13,0x1360265c51ac79d8f381c7e507c5af14341d9c20d04b58cc5⟩,
⟨3809,0x6c8b58e1f80e403e41ca0da064831816e088,3,0x51607d11344⟩,
⟨3817,0x6c8b58e23010e83e41e40ea06d036019e0c905b8258110087,10,0x83e0df81e6852cc7708e4b1e6e5974b578826⟩,
⟨3818,0x7403900f007403801b00ce0648318120088,4,0x278042347ce0fa0⟩,
⟨1008,0x1b4ece803801820a004c821c1000710308140080028,71,0x3af48c0108d20ae3e744b513c526c052cca19146b28b03a0079d8f381dd43ba476393321d9c10f01f80cad26e04ed49db074b1ac65b9862a01492dc038c0717165d2ce85a14b5496b52c185870b0815f42c16283041316af2dc21c10b6e084b2c625834b050e341d9e45808bf94911cb6056058916ee195c4df84e78a4929fa454c0430cc5⟩,
⟨3790,0x1a3e0cc83a01620a904c822010e036,10,0x95e92e72466234c71e8f1c1d8e23bcb18960d⟩,
⟨2957,0x369db2110e86c035017007f03e41ee0e807003681b00d1067832818c0c005882a4140099044021c100071036014009c030,13,0xdf9171a41cc9198f8128e83c746a90cfd108e20dc6b19153⟩,
⟨5879,0x6d3b643a3e0fb07b839c1a807f03dc1d00cf06503181700b6054822010e07103681a409c04d,14,0x5c90e7d28e44b987c0932e101848d4a5d87b919c61f746738d63⟩,
⟨5879,0xda76c8747c21d0fc07d83dc1ce0d806a02020fd07c83a01c00da06c034419e0cc06503181800b605882a4140099044021c10007103481680a004e026811006000c,12,0x6642cc0ac2157d2b8056fc5c696f726c05410a801153⟩,
⟨5880,0x1b4ed916a6f47c26612586c02020f907403801b40cf06483001740b1054828013208704001c40d205a028013806000c,38,0xa2c14691e1c3880a521502274a5bdc41a0d632cde5a74b5496af2d8a5828b18960d2dc85b844b58ece1c6853f47258b5b2dcc504c7cf9663157c3e7079b965d1d9e45fc72d9160⟩,
⟨5881,0x369db21cfe08843ec19a07f03e41ee0f406f03681b00c606002e816c0b205882a414009b04c823811008703881b40d204d,13,0x118021e437e886d132e259648d4a5d87cb19c61f746739153⟩,
⟨5882,0xdd4ed3b6439fc13f88843f01f60cd04041fa0e806f03681b00c606002e816c0b205882a414009b04c823811008704001c40d206102d014009e04d02200e806000c,19,0x36f04d40c6917522eb8ae995e01b9256fcae28e6e2df236409b015042a0037208a98086⟩,
⟨5880,0x369da9bd1f09984961b0070036819e0c906002e81620a9050026410e08003881a40c205a02800e8060011,49,0x145828d23c387101502274a5be85d78bb717745be00390abe16b63e707cf8e4b1e6e358c00816e62ddc32b8b2e96a92d8a582cb080a0c2d5e454cb720d6f2dc2360cb6b931e12d63b384130cc52c1438d0767916022fe021872d94fd⟩,
⟨5882,0x8c03500f207503a01920c705c02a4110087,5,0x12351f0252cc7920f3b⟩,
⟨329,0xda767401c00a004c821c1000710308140080028,47,0x3ba476393322df03ba8b7d03d41c583a3c39d96d7148c0fc038216e12db8212c41316312c1a5828b3a165d1c6838d476791601cb605600a496cc26fc31504e794912d9c358c66296e02ddc32b85891153010c45fc52494fd⟩,
⟨1008,0x369db210b802000e2068028013c09a030,4,0x19ba2eb0419083d⟩,
⟨1796,0x375217107e03300e206102d013408800c,9,0x33916da2dccac2157d1b8a5700adf95c5⟩,
⟨5880,0x1b4ed2167442e00c105882000e20680280134060028,11,0x202037b8cdd0fba20c841e883b2dc85b84b6e16d5⟩,
⟨5883,0x6d3b591a42ce889984961c80b803f81f80fa07403601980c906082c411008704001c40a004401b80c0050011,23,0xffc3ff86ea1b7a371437b8cdd16e61f746738e6e283e20d0b720d6f2dc2360c03900102df02d6cb6e16d5⟩,
⟨2246,0xda703801b40a004c821c1000710308140080028,63,0x3ba476393322df61c100390b5b157c4fc07750f9c1f400f50b7d16722cb64ed49db08c6216a583cb06960a110c38c48cb1193232a31449be8ee41c6c3bc07788a191ac6331400816db2da4454c8bf8a4929fa291472d129d0e745b808b00aef2dc45b98b770cae162402186b796e12db85b540a48d83⟩,
⟨329,0x6d381c00a004c821c1000710308140080028,41,0x1360265c530ca5d8e51276c3cacb5796a91faa398c7718e220e7a4de8a381464118c5b908b016e1253a396857796dc0e742914b6a8149198a3994b7016e22dcc5bb86570b1222a6021852494fd⟩,
⟨2246,0xd9167402000f907903a81400990438120080028,13,0xa0c104c5abc71a0e1d22c0396c0ac137e2922454c8bf8a49⟩,
⟨329,0x369c0e0050026410e0710308140080028,28,0x1faa3b8c39e8e3122c05b8494e8e5a15de5b7039d0a452daa23186e78149198a3994b7016e22dcc5bb86570b1222a6021852494fd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2246,0x369d9d0133040419e0c8050026412208804382000e20680308140080029,64,0xdd033741378ba903280174aa615e01b921c10ae095bf2b8a2e785e5835f283e2d6c5030f471eac28bc73c8e0c1d26331409b801018a85b1c44407a72dc835bc6c18e3029fa138c2a5160a2be8582c7191370276a4ed85200aef2dc45b98b5a8e1d22fe4df88b516e115e22c48b770cae292229248a98086⟩,
⟨2246,0x1b4ece809982020cf064028013208804382000e20680308140080029,30,0x4200dc51b92547001e805507fa0f5046313b5276c004004316cc2d9c29009bf088815de5b88b7316ee195c1e9c5248d6f2dc22bc45890d83⟩,
⟨2585,0x69b33a024b04802000e20680308140052005,15,0x2d03b4154c0370546001e805507fa0f5000981372d985b3844407a7⟩,
⟨3242,0x22410e867032017e07f03c81c00da064030417e0bc05d0280136099048823c11008704001fc0e2061,19,0x32a88c00e781cec5b98b3a0e1d22d4454cb0816401d260218b708af116245bb86570cc5⟩,
⟨2246,0x6d3b3a00cf064028013208804382000e20680308140080029,40,0x230040c88f092be26643d1c4630e792c2028548bf8a2f1c18138c2a515f42c1658287190e3029fa45a88a98e9314320040a4880862dc22bc45200aef2dc45b98589137e14925bb86570cc5⟩,
⟨2246,0x369d9d00700320140099044021c10007103401840a0040,54,0x9f60f561eb032a8af00dc92b7e571440e8b9b118c28bc5080e0c1d2628646b18cc50020273c44407a702925b906b78d831c6053f4271854a2c145830b3a0e1d22fe454cafa16172c1638c88b516e115e20218a488a4015de5b88b7316ee195c2c489bf0a49⟩,
⟨2581,0x1b4ed9081c40d2029,3,0x33743c80794⟩,
⟨2246,0xda767401c00c8050026411008703881840a0040,41,0xe1f271637146e4951c007a01541fe83d4142c32ac6548dcf118c358c662801022fe5b30b670a4026fc222057796e22dcc1e9c6b78d8322d45bb865700862922292450a96e42dc22bc45890149⟩,
⟨2246,0x6d3b3a00e0064028013208703881840a0040,48,0x1476231c99f934e11de1da005a138b2a9837146e495182a3800f46558ca91b9e0ff450c83d41ca80b604630a151ade5b9044416c714805b845778af12dc45b98b770cae1624454c0430d830f4e04dc0a4801026fc2924b6616ce⟩,
⟨2582,0xce808743801900c603f81f40f907503a01c00c906082801320870388100062029,31,0x51ac79a0f0e1c404b948cc896a25d428bc99908f11c18384c75983d4081422446b196cc2d9c5974b42969d1c3a396c8bf937e22c052445249153⟩,
⟨3242,0x1ba9d646a6f3a024b0e403f01d00d8067832417009904382000e20680308140060029,24,0x16e6371441d951c0e0808b8039005507fa2d6c55f03d41f3e3e707430f37002045fca488c5426fc5b30b670e5b⟩,
⟨3615,0x3645ac7ce808743801900c603f81f40f907803a81d00e006703241820a004c824410e040,24,0x28d63cd07870e2025ca46644b512ea145e4cc84788e0c1c263a4cb42969d1c3a396c8bf937e22c052445249153⟩,
⟨3242,0x369dac7d4de7401c00c1050026410e07103401840a0040,62,0xad515c30cbe20f46340bac22ae2e94a358cfd2966303ca2c0f3b1e700ff477503d41c3e2e6c6550d632dcc5b30b670c4418a85bb8657165d2ce8373c50b1370276a5ad49db0a0c2d5e57d0b05960a1c5e209870e917f26fc38b87180e5b22a653f4a488a4922c023180a48086198a5b906b78d83⟩,
⟨3242,0x1b4ed63e7401c00c1050026410e07103401840a0040,37,0xe1f1d662864b6e0caa1ac60040b770cae029238c0717165d2c1457d0b058dcf26e04ed49db0a0c104c5abc71794fd198a5ad470e8e5b22fe4df88b008c6292229248a98086⟩,
⟨3615,0x674043a1c00c806301fc0fa07c83c01d40e807003241820a004c824410e040,27,0x51ac79a0f0e1c404b948cc896a25d428bc99908f11c18384c7e60eb31cca5974b42969d1c3a396c8bf937e22c052445249153⟩,
⟨3242,0xda767401c00c1050026410e07103401840a0040,34,0xb6e16e1143232a800801491b9e387c9b813b52d6a4ed850616af2be8582cb050e2f104c38748bf937e1c5c38c072d915329fa52445249160118c02186628d63⟩,
⟨3242,0x6d3b3a00e0060828013208703881840a0040,47,0x546c667003d1a885b70b7096e4142a1e403ca0caa00aa0ff41ea0e1f142c4dc09da93b61ac600406c181492d985b387180e2e2d6a582850608262d5e3314afa160b1c5e38748bf937e22a6524452494fd1cb645804630086⟩,
⟨4798,0xda76c873a012806c0324140099048821c0fe07101f80dc060029,14,0x6fc8e761e761bc02f78cfd0d3a17fc34f8768026e004072d8a15⟩,
⟨4798,0xdeb6d3b58fa3ece808c02fc17a09403f81c00da0648300140099048821c0e206102d013c074029,41,0x13c528b052cc9a3134b11de4af8785149b135027a86348d9026c02ea45d715001b9037249d28d632ddc5b146e78a0c104c5abc71791601cb653f48a98086198a221cb700cae0f4e5b906b78d83⟩,
⟨5883,0x3320f907a83c81d40e806c0324110087,3,0x3940a619469⟩,
⟨4798,0x6d3b537a3ece808c01c00da0648300140099048821c0e206102d0140074029,34,0x95f154c2ba65780ae095bf2b8a35385cd8eb32dcc5bb8b2e8dcf110e5b8065707a7142a5b90b70950226c05bec50608262d5e38bc8b00e5b29fa454c0430cc5⟩,
⟨5884,0x1b4ed90e8f8100071034014009a0300100044010005,5,0x151b2b88089c5e58072⟩,
⟨5885,0xe403a01b00cf0668324110087,2,0x9f80e4b⟩,
⟨2246,0x369d9d0070028013208703881840a0040,57,0xf6b285251607668f381dd45bf45ad96fc00aa0ff41ea12be274a54089b016fb142a5b90b7096dc110e29184d18caa1b9e28304130e2f2d8a5abcb3a165d1c3a458072d88c62d984df862a09cf29225b386b18cc500205b80b7316ee195c454c043117f149253f43d38149⟩,
⟨3242,0x1b4ed9083e41d20c9,3,0x52dca039409⟩,
⟨4798,0x1b22d37674438019007d03e41ee0ea06d03241740a004c824410e040,18,0x4b50a2f266423c47060e0b1d26454c5248a452c1457d0b058e362dc25b70b6a8e5b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5886,0x369dac8d3767444961c807e03e81d00d8067832416c08804382000e206102d0140060029,24,0x4f8014caa607042b820fc03b4083411d64cc809b80101ade360c50a96e42dc22d6cb7e96dc2daa2af87ce0f37⟩,
⟨5887,0x1b22d6388c043a0f907903a81b40cf06482dc132087,4,0x1dd23b1c72d9160⟩,
⟨5886,0x369db22d37674449623010e87201f80fa07c836819e0c904c824010e08003881840a0029,29,0x154c016857041ea03f018a61da041a16fe11d64cc8b7f8b5b2dfa3314b6916e629fa04dc0080e5b22c0285465516e42dc25b70b6a8761⟩,
⟨4798,0xda703801b40ba050026410e08003881840a0040,73,0xb2b157e16345d4957d2b1457806e48b7f2b7e5714846883d1f3a2eb08ab93c519fa52cca2c0f3b1e702b587750b9b2dfc1d8495f13701ac6157c5248d6f1b0628540a48e301c5c583cb58160a2cb659c8b0693b6276a4d8452296e01b204d80b7d94fd198a32a8b72115322c05ab8b070e362dc25b700430e5b15de5b5446316e22dcc2c48b770cae⟩,
⟨5886,0x1b22d6389984961c807d03a01b40d80648244110087,10,0xa2c13c11e703cd471f90c416bc507ca1a0eb3⟩,
⟨4798,0x6d381c00da050026410e08003881840a0040,63,0x1b34aa786d50d3c2b305d60c0f19fa4d189a5933211e25bf85cd8eb31888421444311f9232c314496892ee257c36409b016ae2cb658dcb7d960e2c1a38c071b0d63198a5b488a9917f149253f43d3813700202914b700e5b22c028540a48caa2dc85b84b6e0aef2daa2318b7116e62ddc32b85890086⟩,
⟨5888,0xf907903a81d00d806783241820ba0500244110087,9,0xfcc1eb03e84b2c10c51cf23acc79b8e65⟩,
⟨5889,0x13f092c39019807d03e41d00c90500264122087,9,0x10c41f40507c76693321eda3be072d9160⟩,
⟨5890,0xd3767443320f907903a81d00db06c03241700a0048822010e040,30,0x99713b612d428bc4788e0c1c1652ec9b013612c945ab8b0115f41f985a9072816fb2c1c5834b05960a1cca2914a32147026f446888bf8a49⟩,
⟨5889,0x1a6ece883e41e40ea074036c1920a004c824410e040,23,0x3d587e61604283e5960b2e8e7a26645c047b68ef82e0450d0b800e6522a6291472d916026f446888bf8a49⟩,
⟨5890,0xda76b234dd9d112587201f40e806c032416c08804382000e205002680c0052011,15,0x553cae200b407e01da041a08eb266404dc0080a152dc85b84b6e16d5⟩,
⟨1796,0x6d3b3a224b0e403e81a80cf060828013208704001c40c205a02800c0052011,45,0x83b16e61c106e293b503724d7867b16ae1ca0583877a970200e42af85ad8f9c2dfa3314009915329fa04dc6a116e01cb645806b78d83142a32a8b7216e12db8021802a80101e6e2bbcb6a96e22dcc5bb86570b12⟩,
⟨632,0x369da6ece887241f20ea06b03241820a004c821c10007102800c0052011,37,0x83b2b8233b4aa6027819c602d068614bb0ed04cb8a8108eb1dfc4d8077c16ae2d483f4cb07965c2cb059747328dab22a604dc6a11160142a32a8b7216e12db85b5402a8010⟩,
⟨5890,0xda76b234dd9d113f092c3900fa07403601920b6044021c10007102800c0052011,3,0x2d78b811332⟩,
⟨632,0x369c0e0050026410e08003881840a0040,79,0x176c1c106d30daa0dec4f506c92abc5628af015bf175220f46e48bac15ac06e466e95021b203ba89af0cf626c05ab8b390e502df65838b068ef52e042e6ca1a070404f001541ea17010eae4688a4789cd28e03148a3212be1ac6331400996d222a645fc52494fd026e00406a10a452dc0396c8b00d6f1b0628540a48caa2dc85b84b6e0aef2daa2318b7116e62ddc32b85890086⟩,
⟨1796,0x3645ac708003e41e40ea07403681920ba050026c132087,7,0x5abc5060e1d1c6c454c72d9160⟩,
⟨4798,0xcdd092c2520db02801100600240088030010005,8,0x442158ca8d002c2a9c552c2af917f⟩,
⟨4798,0x3591a9bcdd092c3900e806d836019e0c9044021c0d006102800c0052011,27,0x15801f38221044c20d0a96151811e2005c3b4047b01684af80390abe16b63e70b7e855f026e31484e691a222fe01540080f37⟩,
⟨5890,0xe484001f20e806c0280132087,6,0x77d16ae2c1e5970b2e9153⟩,
⟨5891,0xcc04001f20f0074038019c0c90500264120087,10,0xb390eea2d5a3b3477d0f6d22a6396cb811160⟩,
⟨329,0x1b4e070028013208703881840a0040,41,0x16ae14185838b8192be2e040f503ab9701291e27343820e311b9e09e06550a152dc8458072d96e115de5b7052296d5118c05246b18cc52da45b80b7116e62ddc32b85891153010c45fc52494fd⟩,
⟨632,0xd9103e41d40d006402801320870260120080010,20,0x1c28138c7498e5407a829008b516cc26fc5244b6716d516b65b845778af10a945b88b730a49⟩,
⟨2246,0x6c8b3a024b07c83c81d40d006482801320870270130090010,20,0x28b02e749e08ad81e703acc79a8fa0104c59741ea0ecf2d984df8a4896ce2dcc45fc72d9160⟩,
⟨329,0xda7038014009904381c40c2040,34,0x8d10e3616bc583c999165d1de83e806550f372dc82e6cb7096dc2daa23188b00e5b04f02e785d10b64086e2f600a494fd198a5b98b770cae162402188bf8a49⟩,
⟨632,0x1baada783a8190048,10,0x69894f229ee3510b708aef15e25b88b7316ee⟩,
⟨3633,0x33a00e9064828013208703881840a0040,38,0x70984e3217e4cc85200a1915d25b706e796e10e684d8ca7b14f528ec51a0413129d1a44152866280102dc02c488a98e5b18883150b770cae2d5e3b3c9bf149122fe29248b00086⟩,
⟨1867,0x6b1f3a00f2070028013208703881840a0040,68,0xb440e380420c69013c27d4a8d15312bc037146e495c32b8056fcae2884707fa28581ea071c1c3e4ed43a58db0148c34dc69a8d341a8634c46b794f21afc358c00816e02ddc5b30b6716b51c6038b8b0515f42c16373c6c8150226a05bec5060e2f1c625abc767937e292245fc52491601cb609e00a48b12195c454c0430cc5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1867,0x33a00f2070028013208703881840a0040,71,0x184c32d85a209bc0278ad495982a623714a8c95182a2e547001e805507fa0f5070f8c1b18084dc06b696f20f4e4ed43b28d3110962900b638d442db85b843a595021b9e4d40b1895f414185becb06960b2c1438bc7170e300a94358c0080dab22a6396c4e796cc2d9c5abcb5a8ecf26fc52448bf8a4922c00218718827802922c486570cc5⟩,
⟨1867,0x19d0070028013208703881840a0040,17,0xe2029e853cc3a58e3122fe396c8b0027802922c486570cc5010c52449bf0a49⟩,
⟨1867,0xce8038014009904381c40c2040,23,0x2ba499916e1179853d8a7a88c617442d9021b8bd80e96311062a14912ddc0218524827802922c486570cc5⟩,
⟨329,0x38014009904381c40c2040,13,0x14f229ee5b8469896dc1a845b543a58149198a5b80b770cae⟩,
⟨1867,0x6d3b643a6c12588741f20e903881840a004101d00c0040005,26,0x3f886de0dd60bc040e882510761a74ae1154c2b72559cab315640c701dc409b873c25603488662806514de35106c194fd⟩,
⟨2123,0x1b4ed90e9b0496071030814008203a01800a4040005,22,0x3f886de0dd60bc040e882510761a74ae1154c2b72559cab315640c7028543b8813700ca29bc6a20d83⟩,
⟨2582,0x37adb22d63e9b040a1f80b803e41d00da06c02e00e407103401840a004101d00c001e00a,13,0xdc52a081f909ae07b11b920e4c1780825107629bc6a20d6f⟩,
⟨3615,0x6ea73a024b0a083f81f607b03b01c40d2061028013409404402080f8018005,11,0x181868905a2066404685ba8a6f0cf654c4ac21565⟩,
⟨3633,0x69b041207f03881bc0d204101d00c004800c,3,0xcb04058d12⟩,
⟨3731,0x674049610107f03ec1c00c8050026411008703881840a004e,79,0x1f340df87c519ce18184238e311c3e3640710090e2a0037206d80dc9274a358c0098d6f2d6a5b14a8815b42aca014c02d005d007a2858042151907a81cc0b6616ce2b84559cab516af1c3a45fc9bf116a1b06454c0328b3018a855f4ab2080e1d9c1cf03a5960a2d8e02e0425867b139e5b9013c0010198a38d8b708af1010c52444448a9a15de5b88b7316ee195c2c485378149⟩,
⟨5889,0x674049621110481f40e206a03080c0048020008803c018005,8,0x7000bb02d1032b013c01944e79531⟩,
⟨3731,0xce8092c2020e0064028013208804381c40c2050,70,0x4d40e9313ee27a8718890e1b92541062a15e02ba62858ae115642d5e38748a980651b203880a800dc52e020168029803d01085464ab3956507a81cc0b6616ce1a8855a84070ece0e785b1c05c084b14de35bc6c1917f26fc45a83a5960a1c6c52444448a9a0cf6273cb7216e115e209e06628aef2dc45b98b770cae162405240430010⟩,
⟨1867,0x67404960e0064028013208804381c40c2050,55,0x4d8474995001b8a5c0402d0053007a0210a8c95672aca55a84070ece0e965abcb050e1d1c6c454c5378d441ade360c8bf937e2d8e45a839e03d40e6002e0a4880861096222454d067b139e5b90b708af104f0331457796e22dcc5bb86570b1202920040b6616ce⟩,
⟨1867,0x33a024b070032014009904381c40c2050,21,0xe5a0e961cf042588890cf6273c54d001002922bbcb7116e62ddc09e06570cc52dc85b845788b12⟩,
⟨2177,0x69b33a024a07c83a8140099044021c0e2031,2,0x4408891⟩,
⟨3731,0x67401d20e006d03201740a004c824411008703881840a003a,42,0x7ab0e7916b62e6c5e5881d0c301a4885f89ad1ac629bc0a496e427505298440874b1c5c45a88a996722c1a348809b873c2560582871b16e115e20218a7e8278198a2bbcb7116e62ddc32b85890010⟩,
⟨3731,0x33a00e907003681900a004c824411008703881840a003a,56,0x2696443067e86f00d3e050003205b71ea839e45ad8b9b1034207430c1324267219d8749806514de5b386a216e4275023e847881491d8e4cc8a5308810e9638b88b511532c74348809b873c2560582871b16e115e20218a7e8278198a2bbcb7116e62ddc32b85890010⟩,
⟨1682,0x19d007483801b40c8050026412208804381c40c2050,53,0xcef08a2337402b869f05065530ab3083b0c44186034909c9120622a44da09cc1d26358c53796da2dc84ea047d08f1294c0524440874b1c5c45a88a996722c1a348809b873c2560582871b16e115e20218a7e8278198a2bbcb7116e62ddc32b85890010⟩,
⟨1682,0xce803a41c00da064028013208804381c40c2050,45,0x1bf07260200016951a2a202074412954e2a94186005f005501780fd41ea0692026e1cf09580d220026004053781492d985b38a7e82782dc85298440874b15de5b88b730cc52c1438d8b708af116240218b770cae⟩,
⟨3731,0x369dac8d4de9b0320170058028012208804381c40d00610280104074030,9,0xf561cf22d6c5cd881a103a29bcb7216e1⟩,
⟨1508,0xce803801b40c8050026412208804381c40c2050,58,0x630065f2b54371430995682ad4179031109cc1d2618603498d6314de5b386b78d8311e23b1c4408aef2dc45b98717116a2c1459c8b068a98276c4ed47721153026e004050a80b8152645443491332294c583c71b14fd02924ea03a580862ddc5b90b708af104f02c486570cc5⟩,
⟨184,0x67401c00da064028013208804381c40c2050,48,0x5e0209441d954a1b92186005f02dd01780fd41ea05e4142a04dc05c13b615264544349160f1c6c01940080a6f02925b30b670d4429fa5b906b796e115e2360c13c13a826645298440874b15de5b88b7316ee195c2c480430cc5⟩,
⟨1508,0xda76c8b58fa6c12503e41d40a004c824410e028,5,0xee80e5c1cf0b6d13a8⟩,
⟨1682,0x19a213389281b60c8050026412208804381c40c205002080e8060020,44,0x22e64c90a46119f1f982a485cc0e932192505473c96022cd42d6c5cd8e182c1a582840d081d0c3639949d413321aa4209430c0137002029bc50a85e415de5b88b7300862ddc5b90b708af104f02c486570cc5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1682,0x67401c00c8050026412208804381c40c2050,41,0xcef08a2337402b869f05065530ab30622120622a44da06921076186050a81370bc81a540080a6f2d9c09e0b7216e115e223e847894a6029222043a58aef2dc45b98b770cae1624021866280b8⟩,
⟨1683,0x19d012503801b60c8054828013208804381c40c2011,49,0x5ec2c62022071e8c3c246a2a2807014b30b6e4d2c7408f6e26485860b0f0fe115242a447760eeb1e383ba095a8e6500205b38a7e82782dc85b8457893a811e23b1c99914a611022bbcb7116e62ddc32b85890086198a51c01fa8149⟩,
⟨3812,0x369db21d3605c022010e04001c40d005001d00c005c020008803c010005,4,0x37e00b440e8013⟩,
⟨184,0x33a00e0064028013208804381c40c2050,40,0x1783b901c980802a345440aa7154a104a02f802a8618142a04dc39e069307ea0f5034900b8110200400430a6f02925b30b670aef2dc45b98b770278195c3314b7216e115e22c48a53074b⟩,
⟨184,0x19d0070032014009904381c40c2050,43,0xe4c0df8080005a5468a88154e2a94207441280bc017c186050a813707ea1cf043683d41cb4395016c00b8294c1d2c009801014de0524b6616ce04f03314b6d0aef2dc45b98b770cae2dc85b845788b12⟩,
⟨1682,0x369dac7d3667404960cf066828013208703881840a2041,77,0x4a30386303c5df86ec0d3c31c079e0ad602800c5466e905703ae5530a98951d0fc00c8c92f92e71d8c5598ab295640f964af42e480e00b80460031c104406be16dcb08161c142a1dc409b8f481ea83d58b05073c2dae31107170e3622d4222474796c70cf64df862a1491153445fc2a50cc500260040b770cae22a6021853794fd2dc82f6072a0e7907a810dcb6616ce⟩,
⟨1683,0x6d3b58f9d0125036819e0cd05b828013209104381c40d406102080dc060029,37,0x134b221c33f4378069f028001902db869415244c74b57163a1ea83d58b07160a1c5c38d88b500652ddc32b88a9808614de5b38a7e8e541cf24ea009b80100ee22854b720ec7⟩,
⟨1684,0x369db21cd109283320f9075033c19a0b805b828012c091047022811008003881a808203701800a4040005,22,0x9a5910c19fa1bc034f814000c84c902db8fcc15243d507ab16022c745834b050065275004dc3b88a15⟩,
⟨184,0xce803801900a004c821c0e2061,62,0x18e0e9900a654c4aff82832aca3d580320622139227302db84810c363da070e06940d2a1a4c7638a150ee204dc99908f111021790a5313a80d2439e472a0b9b16b60f505d10b64086e02e0b720d442db45b8413c0aef15e23314732806500205b88b7316ee195c2c488a9808614de0524b6616ce⟩,
⟨1563,0x3645a6ece803a81b40c005d028013609904381c4090031,2,0x4390891⟩,
⟨1682,0x6ea73a024b0b883f81c00ce03b01c40c20500278104020006,23,0x2cac1be05cd0378168832f88020c102ea44f50bae2b5455f4a88158a2bc03724ae195bf2b8a29bc62a067b⟩,
⟨1683,0xd916b1c4600f907b83d01d40dc06d032416e099,7,0x455ca59945826964d188b014f7⟩,
⟨1684,0x6ea73a024b07f01d80e2061027810406e030,8,0x121c27a8af00dc92ac855a84070a6f⟩,
⟨1867,0x1b22d4de9b849623007e83e41ee0ea06d03241500a004c821c06c028,14,0xa4d8693195a1c1c50616af22a65bec4130e3622c0396ca7b96e1⟩,
⟨1682,0xda76a6f3a024b070028013209104381c40c2050,61,0x62d2ad40bbc6e48806175c20946d80a150ee25bf83a588f10d281a485cd8e8f1d0c10f0009806500205b985378c540cf65974b5a861b16245b80b720d6f1afc36409d295021c405bec54d01491ac65b14506082629ee38d8b7096ee195c396cb578ecf26fc52448bf91600170454c0430cc5⟩,
⟨3245,0x369db21d2006a02e00e805c02a411008703881a00c2050026810406c030,9,0x7ea1f02202091a8cdd19c620c84128a6f⟩,
⟨3816,0x6ea73a024b0b883f81000610268104060005,12,0xc10168831f011a2ad254c46e495c42b80571454d067b⟩,
⟨2676,0xdd4ed3b643a6ece8092c3500fe07402e011008703881a00c20500268104060028,19,0x2038ab20cad14e80ba44040cdd0fba20c8412883b1dd001940080a6f135c273c9bf0d45⟩,
⟨3245,0xd4de7404960e0067028013209004381c40c2028,42,0x3a596fa0d283ba85cd96e62cba59d030d8b122dc035bc6bf16312c1a36409d295021c405bec54d01491ac65b14506082629ee38d8b7096ee195c396cb578ecf26fc52448bf91600170454c0430cc5⟩,
⟨3950,0x6d3b6439fc11086a03340fe07c83d01d00da06483181800ba05b02c81620a9050026c13208703881b40d204d,15,0x5be473e94721f024cb891a94bb19c6339c8a996a91d9e388072d9160⟩,
⟨3694,0x6ea769db2110e86c035017007f03e41ee0e807003681a20cf06503241800b1054828013208704001c40d8050026811006000c,6,0x7370bba171a396c8b00f37⟩,
⟨3628,0xda76b1f3a024b070033c1520a004c821c0e2069030814009a00c,71,0x2e489730e7d1e3651c87c0932e0d2848d4a5d88ec19c63db86738e6e1c58358c4d709cf2cde5a74b5496e41c6a5b38b0596102c6258346c80e4b28265bf4b31931e2dfe582855f0f9c1e6e597477415021c405bec506082629ee38d872d96af1d9e458005c1153010c35bc6bf061b26fc524454d117f16245bb8b700cae198a29bc0a48010⟩,
⟨1867,0xda76a6f3a024b070028013208703881840a0028,69,0xe1f166024386d9157d1b9220d05cf15642ad41a50407074b1c5829d00390abe26642d6c7ce16ff2dfa3cdc65680102dcc29bc62a165d0c362c48b7016e41ade35f8b0516312c1a36409d295021c405bec54d01491ac65b14506082629ee38d8b7096ee195c396cb578ecf26fc52448bf91600170454c0430cc507a81a48b6616ce⟩,
⟨1682,0x6d3b5379d0125838014009904381c40c2050,54,0x2d10608007018f8ab3151a2a205530aa7154a1b9202f816e8055142a1dc43a583d40d2401940080a6f2d985b3833d861b1534052458916e02dc835bc6bf15021c405bec506082629ee38d8b7096ee195c396cb578ecf26fc52448bf91600170454c0430cc5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1682,0x35379d0125838014009904381c40c2050,50,0x5cd8ba92dfa31a45ad95e01b923ba0adf95c5108e34dc69a8d341a621a48a810d901c405bec506082629e438d86b794f71afc5b8400816e622a629bc72d965d2d5e3b3c8b000b8010c186c9bf1491153405248bf8b122ddc5b806570cc5⟩,
⟨1867,0xda76b1f3a024b070028013208703881840a0028,87,0x6fc3e686060f8a339c4870e31171a38b06e48694142c35bcb72001300ca273c6c18e352c1436406e413a52a043880b7d96c514185abc77516741ac655a8a0993c01f383e80b7d16312c1a5974b3195102ac856d0ab295c201080f50b6616ce00a6016801e95192ace203876708262d8e38d07678e5b14de1cc0770073c29fa458005c1153010c5b70349061b26fc524454d117f16245bb8b700cae198a19ec0a48010⟩,
⟨1684,0x6d3b3a024b070028013208703881840a0028,78,0x34a16f72dd620685380b5d0e9607741d18053010800f4a8c95c22826559c9e00abe07a820387750f9c1f401cc076716fa1dc01cf0009801014de5b304e78c540cf65974b31966f2ce85a74b54861b16245bb8b700cae2d8e5b703490e352d9c58286c816312c1a4e94a810e202df62a680a48d632d8a28304130e3429fa396cb578ecf26fc52448bf91600170454c0430cc5⟩,
⟨1867,0xd3608142e007203881a00c20500278104074030,6,0x5d60cc9104a20705378d44⟩,
⟨1684,0x369d9d0125838014009904381c40c2050,47,0x33243c807940e962e7474303d401585464ae1154c2ace5598ab216e40c70212c3b88694104c53f46c1801022a629bcb6616ce139e19ec76791600170021830d937e29222a680a4917f16245bb8b700cae198a3510b6e0692⟩,
⟨2076,0x6eab6fbac7,3,0x53c8a7b96ee⟩,
⟨2123,0x33a024b070028013208703881840a0028,62,0x5305a209bc0468acc153116ba5598ab293c0101c0f507ce0fa01836301076707302df43bc471a0d6d1c524a8c538129d0e7815280080dab22a629bcb6616ce1cb619ec6220c542cba5abc76791600170021830d937e29222a680a4917f16245bb8b7016c7103834c434a0d442db81a486628cae⟩,
⟨2672,0x1a6c11804a01f20ea074836019204801c00c0052005,6,0x3780ae5028020986910dab⟩,
⟨2676,0x69b04122050b804a00e2068030814009e04101d00c0052005,11,0x11603f788ab1ae2015c403074b0506209409b8771⟩,
⟨1563,0x19d0125838014009904381c40c2050,70,0x6e48ba92a04196c9a804de2df6306c6020a0c1c6833243d087900f2829d05ce8e8614e00f5005615aa2a325708acc154c2ad0559cab315652ac855a831c077110962070b790d310d2834c86a216dc0d24186cb578ecf0cf64df84e79491153445fc2a50cc500205bccb7016ee195c2c486d5915314de0524b6616ce1cb6458005c0086⟩,
⟨1682,0x3645ac711808a444221d0fc04041f20f707703941b40c905f02f01740b7058026410e037,10,0x82f0e801fb23b844b08e651cb6596ca7b8965⟩,
⟨1684,0x35379d0070028013208703881840a0031,73,0x5fa2bc03724ad315ac0cbe31802fe06140bce1a4867e94331a625c004e6071c07a819ac43088530eb610786b196e02dd25b9853796cc2d9c23c4763960b2c1a5870b4c160a2dc835bc6bf081c15302a5c9db13b51c4c2a4c5060149275052cca3c134626c05bec72d882629ee5b84b770cae2c1e33148a996ae2c1c3bd48b000b8010c4cc8a53061b⟩,
⟨1682,0x1ba9d916a6f3a00f907803981c00da064830416e0a004c821c100061028010406e030,48,0x2ad218c8ad595ac0cbe18502ff06760bde1a4873a8e8018d050cca190ee10d263ba4b7488fa1d8e582cb0e16812d305828b2d960d15262a6054b93b6141852cc9a313602df6396c41314f72dc2583c66291532d5c583877a9160⟩,
⟨1652,0x1ba9ce809281fc0fc070036c1740b00500264122087038819c0c2030,19,0x277c31585fc0bfa17f82f3867414de23e847881492c38582877a9332294c458005c0086⟩,
⟨2123,0xdd4e7404520fc067832414c096044021c0c205002080dc060011,12,0xbfc18b82f780811cf80e8c0ed0f370026004047d03f5⟩,
⟨1652,0x6a6f3a00e005d0280132087038819c0c2050,66,0x2dd05fd0bfc17bc7e405b721e443687ec905f1d0050cc775084b07a819d073296cc2d9c23e8763960b2d305828b2d96722c1a2a4c54c0a97276c4ed450614b312ca25a09b011530d241a50a3c16fb1cb65ab8b07082629ee583c77a8cc522c035bc6bf16e1266423c4a5313a80c3602e05378149010c5bb86570d63⟩,
⟨2672,0x37520fe04001d80e206b028010406e030,9,0x90e13ea57806e495bf2b8a211c69a8d34⟩,
⟨1533,0x37520fe038819c0c204101b80c003e01d,5,0x5ba0bfa17f853788fa⟩,
⟨1652,0x1a9bce8038014009904381c40c2050,57,0x148c1e2045d48c805ef0bfa16dc740867419fa34c453806920d2825a06c8136028f04ed854b8a982df62830413081c1ade53dc6bf16e42dc2358c66296ee195c454c53781492d9c396c9d408f11d8e5830b07961c2c14585cb0596ae2c1c3bd499914a60c36458005c0086⟩,
⟨1682,0x4940f907903c01d40e006d032417c0bc0580280132087,57,0xf47211a40f475e855c0b2c45cc7f28e7520be50c8a198f371d003e747d11157248648e4a29148712c23994763960b2c385840b4096982d605828b01165b2ce458349db13b514184ea0a599478268c25944b413602df6396c413160f22a65ab8b070ef522c023c499914a6⟩,
⟨1684,0x3755ac707f03a81cc08003881a80c805001b80c0052024,15,0x20f467095c11b925530aa515500d3e285467e8d31103835bc6bf16e4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1870,0x6d3b3a00e005d028013209104381c40c2050,61,0x5b721e4171086d1564248e33242ff0a150f28179c3a716ce11f4582cb0e160a12d04d803490a971530358c34a0137002033d8a59873c1c4c2a4ca3c16fb276c28304130ae91624583cb57160e1dea4cc88b011532750220472d80b8010c3510b6e067411e2529830d8a6f029232b86628d83⟩,
⟨2672,0x3755b4ed90eb1b4d99d012508a41f80e0064829812c08804381c40c205002080c0052011,13,0x81d173a186005e084b142a5bac53788f1294c04dc00803f5⟩,
⟨1010,0x369d9d007002e814009904381c40c2050,58,0x87903f221b40a049238a7000aa0fd41ea074e2d985b38763960a2c16583454b93b512ca25a09b00694026e004067b14b30e78389854994782df64ed8506082615d22c48b0796ae2c1c3bd4999116022a64ea04408e5b017002186a216dc0ce823c4a53061b14de05246570cc5⟩,
⟨1010,0x1b4ece8038014009904381c40c2050,70,0xd685e71b7a17f86b6061c0b8834c0a98156419fe332434f80640b9216dc740867607e4360c0328a6f2d9c23e8763961c2c14585cb058d4411024ed89da896826c023c467b14b328f05bec09b873c1c4c5b700080692152e2a605498a0c104c583c72d96ae2c1c3bd48b0115302924ea0574867426645298589061b017002186628d63⟩,
⟨876,0xdd4e9b028010107c830416e080038817809e04101b80c004001f,14,0x1b6038c100c36f4af3153d0fde277c319062b11f44ed89da85fe⟩,
⟨1870,0x6ea758da6cce808a42020f9064830416e0a604b022010e07603881840a004101b80c0052011,17,0x15692bca18c84f5090e1b922e74134884b00aa0fd453788fa276c4ed409b8010⟩,
⟨876,0xce8038014009904381c40c2050,66,0x5d70dc90c0c55a81b6060c0bfc2e742f386951c000f503a716f21a620fc834a0692026e33d839e09651b2052cc713136028f04ed854b8a9815265bec50608261102351057496dc0ce85ab8b0e160f2c1c5834b050ef51d8e4cc847894a62750186c6b18cc5002032b8589115314de0524b6616ce1cb6458005c0086⟩,
⟨1010,0x19d0125832414009904381c40c2051,19,0x2ba499916e1179853d8a7a8c44118c3150a488cc52ddc32b8589008617b010dc5b20ba2⟩,
⟨1563,0x1ac80cc83e41e40ea06c03241820b805002581220880438138098041,12,0x1c1c2ce45498e0014182098b0796022cb65834b57160e⟩,
⟨184,0x67401c00a004c821c0e2061,28,0x2dc22ba4a7b861b1dea3b1c99914a627500fc81ea0ba216c810dc1b611601cb602e0b6616ce198a5b98b770cae1624454c0430149⟩,
⟨876,0x34dd9d112583e41e40ea06c028013208804381c4082031,9,0xe1a0f842730443886b10aa1f488a98a9a⟩,
⟨1010,0x1ba90b883f80ec071030813c082037,7,0x27a848715e01b9256fcae28a6f⟩,
⟨1563,0x6ea769db22d3767444962300cc84041fc0fd07a03a01b40d806482d813209104381d80e20680308140082030,23,0x39409e113c116b60fc01f90f0a29365bf84759332198a29bc72d96e429ee5b845cd8eb32cba5b98b6e16d5⟩,
⟨1563,0x92c1c00da05d028013209104381c40c2050,60,0x11e21a50a0f8cf62852526ca5994520d264d2c9a3061b274a50d050a81372a043640759873a26a05b14b2e8e1a2df6582876787041c6c358c008115314de35bc6bf0caa1a6220706a116e422fe2a681b614f72dc25b708b00e5b15de5b54b7116e62ddc2c4805c0149010c5b806570cc5⟩,
⟨1652,0x69bb3a226612583c81d40db06482e81700a90500244110087,6,0x7058e64139439948d1117f⟩,
⟨1652,0x1b4ed3767444960f2075036c1920ba05c02d8140091044021c1000710280104060020,26,0x3f006d119ba20ec0a0069e142a04dc39d06742b845530ab395660c4e23e8475933200205b90b7096dc2daa2a684e696d2⟩,
⟨1563,0x4960e005d028013209104381c40c2050,71,0x4605d4811a2a6257806e48b5e2b8056fcae288f1107a1a505d615021b20337450a813726c04d78a5d8cf60e745ab85cd94341ca03868b7d960e1c003bd47638674234415f062914640c360040b69115314de35bc6bf0caa1a6220706a116e40abe45fc1b614f72dc25b708b00e5b15de5b54b7116e62ddc2c4805c0149010c5b806570cc5⟩,
⟨1563,0x24b070028013209104381c40c2050,61,0x6940e7433d888506c52966258476389651e684cc847892e52a042830b7f0eb326a05ab8b2d96982df6583cb07160d2c16582871b1196232a46509bd12ee0c36358c8a98a6f195434c440e0d422dc845fc1b614f72dc25b708b00e5b15de5b54b7116e62ddc2c4805c0149010c5b806570cc5⟩,
⟨1652,0xd6469bb3a224b0fd07201fc0e807003681b00c905d02d811008703b01c80e20610280104060020,46,0x3d033205ce0bc040586120c0c158008d0abe0b082d6c7ce0db02dfa3cdc5980834173627a8332890e2b545610a98957d2a5457806e495682aca5590ab5062711d64cc8032801014de35086b796e12db85b542af8a9a⟩,
⟨1682,0x4960e006d02e814009904381c40c2050,54,0x7ce908d27a450a4a2906931dd24d187638674274a54086c813502d8a5ad4b3a165d2df6582876787041c6c358c8a98d7e195434c440e0d422dc845fc54d036c29ee5b84b6e11601cb62bbcb6a96e22dcc5bb858900b8010c331433c061b2da45b806570149⟩,
⟨1796,0x19807f03e41e40ea074036c1920b60548280132087,19,0x4cb89b014bb2d5a5a9072896312c5c3e0487d11011d963d907b691531cb64580a321470⟩,
⟨1796,0x7f03e41e40ea074036c1920b60548280132087,15,0x4cb89b014bb2d5c5a9072816fb2c1c582838211531cb64580a321470⟩,
⟨1870,0x19807f83e41d00d806a02a414009c04c8238110087,16,0x2a044d8073a16ad2c6258b87c090fa21fa440487d8ecb1d9a3d907b69153⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1796,0x69bb3a224b07c83c81d40e806d832416c0a004c821c10005002080c0040011,31,0x54089b012a22d5c3940b7d960e0e9c1c101d1873a010202b0a8c954c2ace5598ab2062711f423ac00811531a84396c8b00a9a28c847284e696d2⟩,
⟨1870,0x6a01d00e505b82a4110087,2,0x91a8e3d⟩,
⟨1796,0x24b070036c14009904381c40c2050,60,0x67e089c0400b9b03704af834a0055142a04dc39d074e2a044d809af14bb19ec5ab8b2d96311ca05becb07160d1dea1c101ea148f139a5190009801022a629bc6550d3110383508b72036c29ee5b84b6e11601cb62bbcb6a96e22dcc5bb858900b8010c331433c061b2da45b806570149⟩,
⟨876,0x125838014009904381c40c2050,56,0xb4200e02f815662a345440aa6154e2a9402d002a8a150ee204dc39d0ee007a84220b1b937d25a24bb8b0686921c6c1c1033c061b1ac60040b69115314de5b90698881c1a842a681b614f72dc25b708b00e5b15de5b54b7116e62ddc2c4805c0149010c5b806570cc5⟩,
⟨876,0x92c1c00a004c821c0e2061,33,0x11a21c6c2f30b0793322cba3bd07258b9b17442f601b6117f1cb645806550d3110383508b700cc515de5b88b7316ee195c2c48b7216e12db85b5405c0086⟩,
⟨184,0x1c00a004c821c0e2061,51,0x2e6c77a0ba217b01a503ad81370e742a2867b1346276c52cc9b00a0c28f05ab8b7d960f2c1c3bd499908f1294c4ea01b60caa1a622070a7b96e422c0396cb708aef2db83508b6a80b814de052466280102dc05b88b7316ee195c2c488a98086⟩,
⟨329,0x1ba90b883f010004101f00e0060020,6,0x31589df2ad23714ae215c5⟩,
⟨876,0x6d03201740a004c824411008703881840a0037,56,0x19da371466e956a1758188841d8825103a05249b68a06173619d48fe0e161c303f307328a6f2dc835bc6c188812daa2bbcb7116e611f429247180e2e1a444d68a7e827822d84eb49d40cc322a602e066296b02c145adcb0596ae2c1c38d8b708af116240218b770cae⟩,
⟨1563,0x1b4ed90e9b00e2068030814008203701800a4022005,18,0x1c98ee4104a188804015c12acc5468a88154c2a9c552805a005507ea29bc47d0137⟩,
⟨1682,0x6eab58e23007f03c81d40e604001c40d405001b80c0052024,3,0x33d834a14b3⟩,
⟨1684,0x369db22d4de9b04601f807c83a41ce0e106d030413208704001c40a004101d00dc060020,25,0x81d02922e6c2ff14390bde445c78a8ec828b04d588aa94c827d25b988a9916c275a5b54b720d6f2dc2360c47d0d22⟩,
⟨876,0x1b40c8050026411008703881840a0037,58,0x87291c421ea16dca29006426b21a7c9ea14c30d2433f4a5986940cec27301b603d40c3604dcb570d220e78583cb07160a26b43bb471b00650020454c8b60a6f275a4ea06a214fd04f05b90b708af12d985b3844096d515de5b88b7316ee195c2c480430cc511f4292466180b8⟩,
⟨1684,0x6601d20c8050026411008703881840a0037,53,0x7b106241f80369005319ba20ec0a002830d3c1708ae1154c2a6217bc2db84812ace5598ab28ec609ca3d904080f6d0a94454c8b60a6f2d9c2204b6a88fa1492330c05c0d22026e1cf095a8278198a0218b7216e115e22bbcb7116e62ddc32b85890010⟩,
⟨1796,0x3a41900ba050026411008703881840a0037,62,0x6e28ced2ad433743110bac1d2620ec412814926da28185cd867523f838587e60e6522a645b053793ad275035bc6c188fa1c300f5030d873c256a348844080862dc85b845788278198a292466180b800205b30b6716d515de5b88b7316ee195c2c48b58160a2d6e582cb01160d2d5c5928b070694⟩,
⟨1684,0x1d20c8050026411008703881840a0037,63,0xc9c3570d8d0fc04d903d894c80da401740298cdd19fa0500141869e00c817242db91400cec273038216ae2c2e3860b07160b0d280f5030d81370e784ad469100650020454c8b60a6f275a4ea013c0d442dc85b8457896cc2d9c2204b6a8aef2dc45b98b770cae1624021866288fa1492330c05c036c⟩,
⟨1796,0x3300c8050026411008703881840a0037,61,0x7b106241f80369005319ba20ec0a002830d3c285409b873c1f021708b1995c22a9854c42f785b72d5e43e824095672acc55947658ec609ca3bf87b208101eda1528008115322d829bc9d693a804f05b90b708af12d9c2204b6a8aef2dc45b98b770cae1624021866288fa1492330c05c0694⟩,
⟨1010,0xda76b2353621d0e006402000fe07082f01740b805b028012208804381d80e2068030814006e030,20,0x16b60fc07ab03f21cf02e6c8fe0e161f98331473293a814de292466196e41ade5b846c19640⟩,
⟨876,0xc805b028013208804381c40c2050,76,0x64e1ab83f007b100ba014c36902830d8c01902e485b7228019d84e603f207a8186c50a873c1f0204f493494cd1b20338ca59938e1b1a51e49af124026c25928b5716312c04585cb07960e2c1a582cb0507040d280db047d08f000ca00408a9916c14de29249d693a81a8853f413c16e42dc22bc4b6616ce1102330c05c16d515de5b88b7316ee195c2c480430cc5⟩,
⟨1010,0x3a41900ba050026412208804381c40c2050,61,0xdc9175c55a841285ba0b6e05242f78e8226da4cfc5030b9b1d1219d48fe0e161f983860732915314de4eb49d40d6f1b065b3844096d52d605828b5b960b2c045834b57164a2c1c3db4763836c22d834883b8873c256a09e066280862dc85b845788aef2dc45b98b770cae1624292466180b8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1653,0x1d20c8050026411008703881840a0011,47,0x40688dd10f2238216dc5ad807000e40d7c11381b800aa0fd400993a814de2924b67088119865b544b58cc42c2e582c7b68ec706d845b005c0d22026e1cf095a8278198a0218b7216e115e22bbcb7116e62ddc32b85890010⟩,
⟨1010,0xe9064028013208804381c40c2050,54,0x4128d062b823724aa6155019fa05009a70f220de0233c465132426720fc81ea06750ee21cf095a8d220020454c52493a82dc835bcb708af11b0609e0b6616ce1102330cb6a8aef2dc45b98b770cae162433144b58cc42c7458287b68ec706d845b005c0086⟩,
⟨876,0x64028013208804381c40c2050,23,0x4d2ca59947926bc0fc8b57160f2c1c3db4763836c22a645b09d693a8198602e004314fd04f02c486570cc5⟩,
⟨876,0x32014009904381c40c2050,49,0xfce203446e887911c10b6e2d6c038007206be089c0dc061b142a04dc1fa886d0e780f5072d0e5405b00db0b6616ce2dc85b54b6d16e104f02bbc5788cc51cca004c00816e22dcc5bb86570b1222a645b004313a814de292466180b8⟩,
⟨1010,0x37540f907503a4192028,10,0x6988caa10385b90b7096dc0e381cf094e96e0⟩,
⟨1563,0x36459d012504001f20ea07403601920a004c821c0e2031,14,0x77d0a0c29ee3a54b7083d42db85b3044096ce22a6396c20f0a49⟩,
⟨1563,0xdd509282000f907503601920a004c821c0e2031,15,0x3bf8b578e421cc61ce830d83f20eb6224473296e02ddc454c5248e5b⟩,
⟨1653,0x3755ac707c83a81d20c9,10,0x66c8d0519d834c4b780caa10385b90a049407⟩,
⟨1654,0x369da6cce804001f20ea07483841920a004c821c1000710280104060029,43,0x1ec43f00cc70da4228441d869e092c5bd8ae1154c2aae17f86c815672acc559026685ef11e04d544148f6d1daa3be0b558fd32c1e52bc41314fd1b0639948a9916c1cb63488a049407026e00403b88d44⟩,
⟨1684,0x3755b7dd3603c81cc0e4,3,0x36046b694b6⟩,
⟨1796,0x34d810007c83cc1b00a004c822010e048,4,0x1d962b947b60dab⟩,
⟨1654,0xdd504001f20ea07483841920a004c821c1000710280120082030,14,0x69886760d285b543820d442db85b8433a83f2280e50248b60e5b⟩,
⟨1986,0x3591a9bce806601f20e8070832414009904381840a0030,32,0x2a62545c08d008116b60e089f883d41f4017c82db8e951d9a17bc2728efe1eda3b542a5001022a6292472d8b9b1e185c089d693a8198645b0b6616ce⟩,
⟨2064,0x6642000f907903a81d00d806482e0110087,3,0x5ab8506160e⟩,
⟨2123,0xda76c84100071032014009e04d01b80c0052024,6,0xaa795c40d3e0fc066e8a15⟩,
⟨1986,0x6a6c14009904381c40c2050,54,0x6988d42109604dc67b073a27922d6c7c093f12c9a58cc7ce0fa02d565abc7658ecd11d61f0877f0f6d1dae3be040814641c662070a7b96e417365b8400816e02dcc5bb88a98e5b1e185c0833b061b22d80db09d693a814de292466180b8010c2c486570cc5⟩,
⟨876,0x14009904381c40c2050,53,0xb3902340f649f883d42a6254dc7d005fe1d2a5594ab20ecd099a17bc47805c21dfc20a47b68ed51df016dc27296cc10205b3838216d52db81f0878617020cec186c72d836c0a94331400816e62ddc32b8589115322d829bc52493ad2750330c05c0086⟩,
⟨1563,0x6c8b58e19808003e41c20d00678334140099047022010e04e,11,0x5a24b36920717203b34a15141528763db471b116c⟩,
⟨1508,0x375424a07c83a81c20d0064028013208704001c40b804e0260120040010,58,0x3f00cdd064a1a783d888ca0dba1bc031581402ad05530a9a15332a640c542e480e006be16dc85f89c915243d207aa0e942c0458e8b06960a0c3628543b88137110239e42f20e5407a85b30b6716e42daa5b685ad8b9b2dc209e05778af100205b88b7316ee22a629249d693a8⟩,
⟨1563,0x6ea82000f907503a41c20d006482801320870270130090010,26,0xa2b0b931d9039e47b68efc07a859acb0796cc296452bc41316ce0e085b5479b96dc16ba2e74b708675280e50248b60e5b⟩,
⟨134,0xa004c821c0e2061,33,0xe501ed83db49e093c215b03b347ce8fa02e04186c72d85e40d0e2f145d10b64086e2f601b613ad14de4ea0524916c198602e00430b122dcc5bb86570cc5⟩,
⟨184,0x34dd9d1112070035019807503681740b705802a414009b04c8244110040,8,0x24b03e00971123f145e3d788a68a45⟩,
⟨876,0x34dd9d10e006a033019606c82e816c0b00548298140099048822010c040,12,0x225e37a48ef0f62145e4adc87d123f21383e008a68a45⟩,
⟨184,0x34dc24b07c03c01d40e906c8320140099048822010c040,40,0x23743d3086e107221e64b20a5f0ded27de48ac933836c264402e06ec8dd82c1458b8b23162c1bb458186eb914d291e4a10522926f2d1837ac4d7137d139c5b48b6716cc2d963770801117f⟩,
⟨876,0x248044014009,3,0x2b01ec⟩,
⟨1508,0x6f5f4dd949125824010007103401840a0049,18,0x3d80233046c0db020d869807a645fc17c055f2d9c5b30a8e09ce2d965b34b6796d2⟩,
⟨1563,0x375624b07c03a41c00d9064028013208804001c40c2050,45,0x105720ce44683fb05ed18e0200c2bc0a0611d620f432d863e0c4e215433d0a9a017017906b18cc51a4430f02af961d1bae5b50b6716cc2ad456b0ae296f415c034e44d7137d139c5b48b658ddc200445fc0430caf⟩,
⟨1563,0x1bab12583e01d20e006c832014009904401c40c2050,26,0x5171284148a29bc6e7861b135c523c4e7137d2da432bc6628dd8229a49bcb460deb1ac65b38b6616cb1bb840088bf8086⟩,
⟨1654,0x1a6ecbb884413608003881a00a004901d0080036011,10,0x3d80233046a5464ae1041b2d9c5b301b602f8⟩,
⟨184,0x24b07c03a41c00d9064028013208803881840a0040,56,0x225e303c7b40c170b6a308430d065b2b9e56a433b0a2e0bc81a601e992840170291466296e12db8348861e055f1bb058288a6926f2d1837ac6b196ce2d985bac6540da31be62bb06f916cd2d9e26b89be89ce1888314cb6916e029205bb830d96cb1bb840088bf8086⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨184,0x12583e01d20e006c832014009904401c40c2050,49,0x5dc10060bc02f8063e0c4e20ec41e95692b845578ae895cf2b9829384cb08550cf42a6805c0aec139c314c6540d31292034e4b690da3103835f8b7716e00c365b38b6616cb1bb8400817c117f0abe33146f996e12db837c80430d22⟩,
⟨1563,0xd916740322160070028013208b04001840b0050,10,0x2df05ef09aa4000b0b961c2c0057fc2a516ce⟩,
⟨1796,0x1b22d37064014009904581c4082031,3,0x220c3dd87d2⟩,
⟨1986,0x37579d007c03801820a004c81c40d006102c0140082037,42,0x80990b507a80af814b071f10760b94382061b1a623688a7b8931188e2504570065a0cb634e4ae915c52b5832bcb7a0d63198a37ccb7096dc1be429bc47d03011fe43fcc34d0ddc2d965b30b670086⟩,
⟨2089,0xc803041520a004c824411c08c,2,0x80990b5⟩,
⟨2123,0xce809281f00e9070032014009903881840b0050,58,0x176023506aa0db00f983d4105249bc0009691024a20ec311084d0e08186cab495aa2a3255e4ae115702ba25740ae795cc15de2490b710d312dcc368c40e0d382ddc5b803e1069a1fe63fc86ee03012d965b30b670d63198a37ccb7096dc1be4021869113a814de292447894a6⟩,
⟨2177,0x33759770cc030416e0990440184082021,8,0x1ed044682da85ed0b8417c8b6796cc⟩,
⟨2246,0x35e9ac7cdd668c1b20b704c825c0c205f,5,0x60e181e17b4897911a⟩,
⟨2505,0xd63e6932ee24a0ec06602c00f807803801b20c8050026412c08804001a80c2050,7,0x173c2da90ff1ed03d888a913a8⟩,
⟨2672,0x1babce889281f00e006c832014009904401c40c2050,37,0x146418884fb4463112f1392311c32d065b11025b30b3a960a2d9637586ee09412d9e404469c96d22b5832bcb7a0d63198a5b84b6e0df2010c30f09d40a6f149223c499914a6⟩,
⟨184,0x3e01d20e006c832014009904401c40c2050,45,0x146418884fb4463112f188e272432d065b2b542204b6615d02cea5828b6589241bac3770b678d31202234e4b690da310385bb8b700a7010964cc84788a6f294c4ea052480b81878358c6628df32dc25b706f90086⟩,
⟨2123,0x69bb2ee24b0e002f01700a9050027012e040,10,0x5179120250246909be8a452da445fcb6716cc⟩,
⟨2676,0x1a6f05002640e2061,2,0x65796e0⟩,
⟨2834,0x1a6ece887003500e805d02e01400880388100074031,8,0x145e48fc7c80f820e741d5c4488a45⟩,
⟨2957,0x69bb3a21c00d403a01740b80500220080028,7,0x48fc5178f821f201cf439d0a45⟩,
⟨358,0x37afac7d3767444961c00d403e01d00ba05c028011007103501a00c205a028012408003a,14,0x137821400001af8152016605ca0b3c5c68b1206085540abe0b06⟩,
⟨3245,0x92c1f00e9064028013208803881840a0040,23,0x212c87910fd1ec83db493780b81ac6330cb0516462d1837ac8a90a452d9c5b30b658ddc200445fc0430a74⟩,
⟨358,0x6eac4960f8074028013208803881840a0040,26,0xb30ae02de85b84b6e0df21a72314c4e707a2171a4548522937d2da45918b170deb14e85b38b6616cb1bb840088bf8086⟩,
⟨337,0x4960f8064028013208803881840a0040,49,0x21400000a9014615792a9a054416795cf15de263cb710772185032a069896e61b462070b7701660f442e345890cad198a37ccb7096dc1be40c1069c962e2c8c37ac9be8c53139c5b488a90a452d9c5b30b658ddc200445fc0430a74⟩,
⟨358,0x11808903d00f907803a81d20da06c83201820ba0500264114040,7,0x49b07f094cc298428d08b49482⟩,
⟨3245,0x1ac7d3765dc4962300fc07a038019807803601900a004c82200f0040,16,0x28ae446c6cd11a4109643c887a90fd1ec83db4a4796d222a42914b6716cc⟩,
⟨3246,0xd91892c1d408003901c40d40580280124060029,2,0x14a02cf⟩,
⟨337,0x24b064028013208803881840a0040,48,0x15d632b86e79365171a2c48a7a14f31aea05988b5116922c8459861e0cad1b5605448a90a451ac63314b7096dc1be434e46ec0ddb2c1458b8b23168c2d5437ac9be89ce2d9c5b306228c53291e5b2c6ee100222fe0218b690a74⟩,
⟨358,0x375624b07c028013207103081600a0041,45,0x106720ae44683fb05ed18e0200c2bc0a0611d6179041e865b0c7c189c58c95c52b5855a857016f4198a37c869c855f198658746eb89ae26fa5b505378a9a0cf421544e716d214e85b38b6616cb1bb840088bf8086⟩,
⟨2957,0x24b07c036414009903881840a0041,48,0xbb8200c17805f00c7c189c41d883d2ad25708aaf15d12b9e573052709961a622bb06888da3103835f8b770166187833146f996e12db837c81820d3918a6523c5378a9a0cf421544e716d214e85b38b6616cb1bb840088bf8086⟩,
⟨358,0x1bab12583e014009903881840a0041,15,0x2c180b30ae02dc25b706f90d3918a65b2c6ee100222fe0218b690a74⟩,
⟨358,0x24b07c028013208803881840a0041,29,0xf76229e4a086888da302cc2e346628df32dc25b706f90d39198658286f58a9a0cf421544e716d214e85b38b6616cb1bb840088bf8086⟩,
⟨2957,0xd3688c03fc0f907003681b20c806002640e20610280104060020,25,0x13931b94354863809fc140c20f432d863e2b8a56b0ab516f42ddc3474a7a94f422d445a461e14d8198a5b84b6e0a6f⟩,
⟨337,0x125832014009904401c40c2050,41,0x16ee2de85160ab5111b0c4e469047590f221ea3dd87b20f6d171a454c0b308550cf42a6853781512d9c523c4e716cc2d805b2cb050ddb1bb437706f59002198645fcb7096dc1be40218b690a74⟩,
⟨2957,0x1babd90ebdb58fa6ecfee74049419e07c03c81bc0d606a02e816c0ae050026811c07a03881a80d006102d016009203e01e00ec07001d,31,0x11b060185d0155411d85f38cdd1276243024e0dca099a479482990590bde15a069885551b44228449688e6198a4ea05378a492aba5748af316f4⟩,
⟨2957,0x6eaf6459fdce8092844221d07c03781b80d606a03401900a004c81c40c205801f00f0076038,47,0x2d105ad834f088e0c7023c85550ad017bc7ff8b8d1b7445e4629145829ee5b98b748df32dc25b7052493a8200440288058ff3201a1a68a9b16f416322b8069c8a741be43314b0e05d909aa585c2a50ddc2d965b30b670086⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨2957,0x1babce809281f00e106c832014009904401c40c2031,46,0x447938b1b202398532098612a236905c696042c0057fc7a187ae0f961c7c1ea085d10c221443e907fb0eb610786b194d8198a34e453a13a814de2924805100b20123770b6596cc2d9c021861e0cb9197a32f88b19165⟩,
⟨3245,0xdeb822c0e206803081600a004902080c002200a,9,0x1fb00020a9011800ca06d81a68a8e157c⟩,
⟨3246,0x19d00cf05001bc0a004d023810004101e00dc060020,6,0x2f790590bfc281831588fa⟩,
⟨3247,0x1ac8d4d88841b80d4068032011604c,2,0x5a20b5b⟩,
⟨1986,0x6eaf3a024a07c038014009903881840b0050,12,0x11e21f08a530a4927502c645700d3914e837c80430cc5⟩,
⟨2957,0x6eaf3a00f806c832014009904401c40c2050,68,0xc2417bc6e50fff291c23986570dc60f9619602e48b730fba173426a8caf2c2e45e4b0e16002bfe3d0ca2c16e607a82944656883b107a2e348b29163197c32f465c87c216325748ae295ac2ad42b80b7a054a198a5b84b6e0df2060834e453a13a814de29240a890022014402c8048ff3201a1a686ee16cb2d985b380430c3c⟩,
⟨1487,0xd646a6c4941d80e607282c00f807803b01c00d9064023010006a03081740a001d,8,0x16962d6c9e894640b9a173cb708c68⟩,
⟨1487,0x67401f00e006c832014009904401c40c2050,79,0x7e0006836413ba1f5c2f784cd195c40007b1160c2c3843c8b0c16160b6e13542e780011a9859e8b349663024a18a841d884d0e0831c030d865a0cb655a4ad515792b8455c0ae895d02b9e573048f08f1294c15286b18a6f22a44ea08010ff21fe61a686ee16cb2d985b3861e0d7e1a2234c440e16e12db834e453a0cc5132c368c6f98a4902a22bbcb7116e62ddc2e346f90086⟩,
⟨3595,0x37adba9d91668849417c0b003781b80db06b03501a00c805002640f207103081600a0031,33,0xb8b17362ea46e4948e1b8a276032c05cd09aa36e8657961722f25800aff870410ba1528b6e0df214e84ea05378a492004403434d0ddc2d965b3004316e6⟩,
⟨3608,0x1baad63e5d829011007c024011607103401840b0050024810406000a,8,0x3f60a90118036c00020f500c1069a⟩,
⟨1487,0x33a00f806c832014009904401c40c2050,54,0x5c58b9b07e032bcb0015ff1e86386070595aa2a3255e4ae115da2ba0573cae695d2149c31488b4116522c632f865e8cb90b9e2bbcb710d312dcc34446d1881c2dd65bb85c68c3c198a37ccb7096dc1be40c1069c8a7414de29240a88ddc2d965b30b670086⟩,
⟨1979,0x3645a6e06d03601700b7050026411608804301c4082031,13,0xf751bc4580838f87040f761f483ad889129ee5b84b6e0df2⟩,
⟨2957,0x3645ac70cc03681b00b805b8280132088,5,0x145821ea44747b20f6d⟩,
⟨1979,0xdd5e7404940f8070036014009904401c40c2050,38,0x2dd05fe0bde135480016172c38582cb050b8d0f7631486d208fa160c2c3899908f10f8452982a516e12db837c85378a4922a44ea06ee16cb2d985b385700d3914e80218ab516f4⟩,
⟨1986,0x69bb3a00d8060828013208804301c4082031,17,0x88a2c6058a0b0216012bfe3788441871f07a81d6c20f08911bb85b2cb6616ce⟩,
⟨2186,0x1bd703401600a004902080c005200a,2,0x1728771⟩,
⟨2096,0x375797607083601900a004c82200e206803081600a0030,49,0x1063197833084180def1ee244746f692671f003dd087d10fd2c9458c0b3516522c503d907b696032c0257fc6f11013216a1c7c44503d4195a5b706f903042d8c29248a913a802a240287f90ff3201a3770b6596f415c034e453a0086⟩,
⟨3247,0xd7b6b1f3a021c08e03601700a004c822c11006102d81580a8041,15,0x17bc88d844b17ce172487a848109aa3d907b696162c141528b67069a⟩,
⟨3595,0xda76c87591a9b0c805c01c20a0048822c11008003881a00a0030,6,0x1f80b5b173643288660f43⟩,
⟨3610,0x1bd7d916b1f4dd9d00cf03601820a004c822c11008002d8104076030,19,0x16ec26a86032c2e17bcb058fff171a2390311054a22a45b38805100b20121a68ab50c52⟩,
⟨3615,0x6f5f4dc08b04001c40da0680248104074011,8,0xf5c0d5411b022906d80c1034d151c⟩,
⟨1979,0x37579d007c032014009904401c40c2050,61,0x111b0bde2f9c22590f5090217247b20f6d09aa5830b0b96012c00382c1ea0e1f1c3458706578d311b442c185870b0215fe20c0a7b96e62dd2294441d883d0f762c64ae915c52a6c2b80b7a054a198a37ccb7096dc1be434e453791520d343770b6596cc2d9c1f082e793a81492054453a0086⟩,
⟨1563,0x1baace809281f00e005002641100710308140092030,52,0x518083c156072e135c3d1c000862a0c36386009295692b545464abc95c22a9a55c0ae895d02b9e573048f08f1294c0c109d40a6f20163fc87f9869a1bb85b2cb6616ce2ddc3444698881c2dc25b706f90d3914e833144cb0a49161c368c6f98086⟩,
⟨303,0xdd506401f00e1060828013209104582200e20610280124082030,36,0x42a0a8c1560b9b000255e038f90cc025e5704adf88291e863d1c705830414de3fc87f9869a1afc3444b7316ee1a622070b7096dc1be434e453a0cc5161c368c6f98086⟩,
⟨2096,0x369db210bc02000f206f0340160092038,4,0x19ba341c4b80c21⟩,
⟨3608,0xdd56b1f2ec21107c024011607103401840b0050024810406000a,3,0x3860a8c9579⟩,
⟨3610,0x6eab3a021c07c03841b00c105002641100710308140092041,33,0xcaf182a263c4b995cf2a66386009795ff060829bc8a90ddc2d965b30b6707c21a225ba4b770d3110385b84b6e0df21a7229d06628996161c368c6f98086⟩,
⟨3608,0xdd56d3b643ac7cbb03e012008b03881a00c2050024810406000a,16,0x2af00a90ae0882d107a337441809702b9e0db070c03d414de26585870da3⟩,
⟨3625,0x3755b4ed90eb1f4dc2280cc05e01f00d805d02e015c0ac050026411008003401840b0041,9,0xf7518a423904c7892029ee5bb84cb0da3⟩,
⟨3628,0x6c8b58fa6ece8087433014006d03601740b805702b014009a04c823811008002080f0060020,10,0x657113011c851485c694f72c383db487a8f64⟩,
⟨3633,0x69bb3a019e0cb05001c20db05b028012e0860400104078030,15,0x47c46570de911c84008805100b20123fcc34d0ddc2d965b30b671470⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨303,0x19d007c032014009904401c40c2050,80,0x291c37149ca948b275e1f906e487ae0c10180c2f78fff1c6238b04018a061aa418ac41d883d2ad25708ae895cf2ba438a42e48f6d09aa5830b0b96022c0258000978e182d785814b0e0e1a0c362c3857796e2132c34c4b730d111b462070b7596ee0f761f082e7869a1fe64024805900a20043770b6596cc2d9c15286628df32dc25b706f903041a7229d00430a6f149245489d40151⟩,
⟨1487,0x3701ac0c105b028013a0990478228110086,11,0x37a483690d71ed046e8879160a2c2c3758b030dd7⟩,
⟨1563,0x69bb3a210006b030416c0b0054828013809904b824411e086,12,0x25c447f0849906e1bd245486eb164a1bb458186eb9011⟩,
⟨1979,0xd3767442000dc06b03041740b605802a4140099048823c110086,17,0xded24ce3e0083a8f9021f43da47b1061b0b9e4548b1616321bb458286eb1011⟩,
⟨3610,0x35eda9bd3767472ee11e06b02e816e09904b824411e08d03080f8076020,15,0x40c895b85b520d615a030a036206ca17b488d04cd2d9e5b48b6603a3⟩,
⟨3625,0x66eb2ee21c08e04001820b7058028013209604400ec04000c,12,0xbda0c488f085b509023da47b40f622d9e4548b0516cc⟩,
⟨3610,0xce8892823c11c08003e01b80d906b034014009904401c40c2031,52,0x21ae4e2c2da8a640ad016586d203622dd217b470d111a21d2133471487bb07460d7c7ac0f4b0e740f4c42a88860cd621843ad841e1122358c66296dc1be45b34b6796d214de29248a913a82c943768aff96161bac5b30b658ddc202229d00430c3c⟩,
⟨1487,0xd37674428010006f03701b60d606082d81520a004c824411e0880430200082030,15,0x44188c811e40c3620443dd85cf11d65b48b658ddc2c3a375c80890b5⟩,
⟨1563,0x2240e004001d40c105c02dc1600a004e824411a08a,4,0x1fd647f081911ba⟩,
⟨1979,0x45810006082e016e0b005782a4140088,7,0x48fc7c011fc24b04ba8b19164a⟩,
⟨3625,0x6eaf3a210006f03701b60d606803041520a004c82441100710378184082030,37,0x7b01c52202c7b887e71b9448cc7f5933f23f84b883dd88810b9e0d7c7ac0f4b216a3314b690a6f22a43760b658ddc2c6459286ed15ff2c1437588088a74010c54d8ab516f4⟩,
⟨2672,0x37560f806c832014009904401c40c2050,49,0x1fb00000a9011800ca06d80fd41e98e2922d0294439d083d1114386858c9165197c32f465f8cb92ba45714abe153d2a6c54705700a702de83314b7096dc1be40c1069c96cd2d9e5b489d40a6f149205446ee1011025e29d00430c3c⟩,
⟨184,0x3e01c00d9064028013208803881840a0031,18,0x7b980b8294c45489d416321bb458286eb1011010c224439d075b1492054453a012f⟩,
⟨184,0x1f00d9064028013208803881840a0031,34,0x70d15312a6e5734ae60a4e18a445a08b28cbd197e32e405c0a6f149205440978da31be63444698881c2dc25b7069c8a74198a2bbcb7116e62ddc29c06f90086⟩,
⟨2246,0x1baad90eb1f37597712507603300f807803801b20c8050026411008003501a00c2050,25,0x146427da31108978c47118c272432d065b2b5457404408920266423c4a5316cf14924ea0b660c3c2ddc34c440e0cc5⟩,
⟨2505,0x250071034012408203801b80c005200a,5,0x20f00000a301560160⟩,
⟨1487,0xd37674428012808003781b80db06b03401820b6050026412208804302000e20680248104070030,10,0x7ac05cf216a1ce84e488eb060857fc6eb1011⟩,
⟨1563,0x34dd9d10a004001d40d006082dc1520a004c82441100860400104070030,23,0x16e82f68a060b6a37a88fe061b25c43d2c3dd90b52d9e5b488a90dd82c943768aff8dd62d985b2c6ee1011⟩,
⟨3610,0xa404a00e206802c014009204101c00c005200a,6,0x10a02a400000a301560160⟩,
⟨1487,0x1a6ece8850025010007503781b80db06b03401820a9050026412208804302000e20680248104070030,2,0x30d85cf⟩,
⟨184,0xf806c832014009904401c40c2050,62,0xfd800005480138118036c07ea0f4c2e7873a1c3455a4a8c95792a9a5744ae78a4e18a445a08b28cbe197a32fc65c88c601702bbcb7109961a625b986888da310385bb85380c3c1ac633146f996e12db837c81820d392d9a5b3cb6913a814de29240a896cb1bb85828b3a8dd6202204bc53a0086⟩,
⟨1487,0x1a6ece884d816c03e01d80e004c016,3,0x228424988eb⟩,
⟨1487,0x37579d107c03c81c20d806082801320880388184082031,41,0x86514a42c1862911291ee23dd42e7955d15c05bd06b18cc52dc25b706f90d3914de3764b2504cd1eda43f4428886110aa1bc07c0073a0eb6224487d0f642c143758b190dda202229d00431152⟩,
⟨1487,0x67444940f806c032014009904401c40c2031,52,0x24c237b48fe0f7110b22c3857796e21a625b986d1881c2dd65bb82e794c227de5298933912a1f003dd039d08550eb622446b196e12db837c86980d39198a5ba86f98a492c5858c8b2516901bb43db487e90fa1ec858286eb101114e802188a913a8⟩,
⟨1563,0xcbb89281f00e005002701320970388184060014,34,0x49e0c2a089634446d196ee2b9c54c4b7a15662aca55a840885ed22344cc847894a6198a37ccb7096dc1be434e40430a6f2d9817242e105b52d9e5b4853a0a49⟩,
⟨1573,0x1babd9167444940ee07083501780a004e026412e071034018406e030,41,0x73d26f247f0a2c139523e8281888d8dca0c56272440886230c4a23e8b7096dc1be40c10537915227505928b600dda0b9217082da96cb1bb84044b6796d214922b8069c8a74010c5540ab516f4⟩,
⟨2137,0x6eac2020e106082000c2058028008003e01d,9,0x6580bac18486e30dca275c4ebcad616f4⟩,
⟨791,0xdd5e7444940f806c028013208803881840a0030,66,0x1aa87b0046a0db018b89cc07a61cf485a8f7110b21ce84450b0618a417b45c6911a11d618946a60a511aa420ec41e8b192ba45714a8e0ae02de83314b7096dc1be40c1069c96cd14de5ae8b19164a1bb45b3087e90fa21ea17082da96cf2da4292430d90f209023d908a913a81eda58286eb16cb1bb8404453a0086⟩,
⟨1573,0x1baada76c874dd9d112503e010007103401600a0037018008003a014,21,0x596061a0c401aa85fe0f7c1888315883b2ad25708a9895d12ba0573cae689200b9226586d18a49⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨184,0x7c032014009904401c40c2050,74,0xa4713951b8a522c9d787e41b921ec03040603100628186a9062b107620f4ab495c22ba2573cae90a4e18a417b45c6911a11d618945870aef2dc4265869896e61a22368c40e16eb2ddc0c5c30d85cf0b8417242da90f209023d907b680b82d985828b6016cb1bac37686ee1011025e33146f996e12db837c869c80862d9e5b4853a0a6f149245489d40151⟩,
⟨303,0x19d013383e41b20c105002641100710308140082031,51,0x19748e9881c152c53d4a468d31111e4ac095a948129043dcc80016302d785a04b0e16042c025800aff8de211061c7c1ea075b083c22446628df32dc25b706f90d3914e829bc8a90c3c22d845988b2133220043fcc34d0ddc2d965b30b670086⟩,
⟨791,0xdd5e5d849419005002640e206803081600a0030,17,0x8290e3e0f504450cad060829249d40ff21fe63770b6596f415c034e453a0086⟩,
⟨1487,0xdd5e7404ce1f808003e41d009904b8184082030,7,0x17d82f7934d223425804789332⟩,
⟨1629,0x6eaf34426712507e03300f9074028013209604401c4060020,15,0x188431185c90b6e44047b40f6222a44ea099908fa11e22924ab516f4⟩,
⟨2137,0x674032214006f028011608002080dc060018,11,0x172426a8cae2c2e5870b0015ff2d9c40087f9869a⟩,
⟨367,0x6eaf3a024a07c836414009904401c40c2050,49,0x1f40bd60004118036c2c3805bc1ea160a1052197438f85cf0efa348818b885918e05abc32d884d2b5855a8a8e064315c05bd02a503041a7229d05378c3c11e24cc88010ff21fe61a686ee16cb2d985b38043012f294c45b09d40a49⟩,
⟨791,0x1b22070022c10006102c014008203e01c00c003e01d,4,0x2ad256ac2dd05be⟩,
⟨1487,0xdd567404ce0fe07a03a01c00d905e02e01600a004c825c1100710308140082030,38,0xa5d86920e3e48b83628f7321b658c0b06161b2c30135418b85fe0bde44684ae90e90a94331469c8a7414de30f099908fa11e240246ee16cb2d985b38a7b96ee2dc25b706f90086⟩,
⟨1533,0x1ba9da767404ce19807f03d81d00e006082f81600a9050026412c0880388184082030,21,0x5ef0bfa400067e961c24ba58b82db8f651ee63da07b10df322a423c49990ddc2d965b30b670086⟩,
⟨1533,0x1ba9da767404ce0fe07b03c81d00e006082f81600a9050026412c0880388184082030,7,0x3e3cb18960f2c1a17f46629332⟩,
⟨1487,0xce809282020f906c828013208803881840a0049,52,0xc5655984ef890e2a9837146e489c905c81c7c2fe85cf276a4ed854b8a98290a5210a41131d060829bc8a90c3c11f423c434d0ddc2d965b30b67012f294c45b09d40a492dd637cca7b96ee1a62207058f16e12db837c869c8a74010c05bc6628d63⟩,
⟨1533,0x6eab6422300d404001f20f607903a81700a905302200e406a,5,0x12461f024ad86968dab⟩,
⟨1629,0xce809281f20d9050026412e08803881840a0049,63,0xd900fd862a05485598abd154c2a9c552800089c902be0ab038f85fd2c60586cb0c04d5062e17f82f7911a12c044a8266854a1be60c10537915218784cc847d08f10d343770b6596cc2d9c04bca53116c275029246bf14f71a62207062796e92ddc2c78b7096dc1be434e453a008602de33146b185cf⟩,
⟨1682,0x33a024a0cc05001f20d9054828013208803881840a0049,54,0x1ea0cad216a37247bf934e140c4ad8311862b109a0c105378c3c266423e8478869a1bb85b2cb66012f294c45b0b758b1e1ac6173c6968dab1afc37cc66294f72ddc05bcb7096dc1be434e453a0086220243f487d0f6222a417242db8f6827501974b670a49⟩,
⟨1487,0x19d012506601f20d9054828013208803881840a0049,54,0xb5b93852c3a37142f585d618d031c06a605be0cb4196c41d95aa2b8455a0ab3956a0d2416dc87e91011ed03d88537915218784cc8801069a1bb85b2cb6616ce025e52988b613a814925bb8b758df3163c5b84b6e0df21a7229d0043016f198a358c2e7865d⟩,
⟨1682,0x36459d00cc838014009904582000c2058028010406e030,12,0x62e17f82f784d52000585cb0e160b2c14152847d16ce⟩,
⟨303,0x19d006c832014009904401c40c2050,58,0x78aba0ba0173441d82a00cb45704abd15aa2ad85530aa7154b1392057c156071f0b6e173c7b406920cba2c7857796e2189e34c4b7316e910385bb80b7812f0d343770b6596cc2d9c358c66296e12db837c81820d3914e802189d40a6f187823e847894a622d802e05248151⟩,
⟨367,0x69bb3a394913388b03300f906c830414009904401c4082031,22,0x4b2109c23f84adc97107bb29043dcc39d03d3110c1d6c20f08912d9a5b3cb69115211e24cc8b19164a⟩,
⟨1487,0x37579bacbb88c03f81f80f404001f20dc06c83201820b7054826412e080030810406e030,14,0x95b137f269a54008dd05f6102217b488d0960198a5b30ab516f4⟩,
⟨1487,0x37579d108003e41b20c806082dc1520a004c82200e206102e810406e030,37,0x137c270c372839e8dc60c4637a82eb05c9102216d487e91011ed03d882e787a72d9e29bc8a90ddb2d5c5ae8b480dda11025b2c6ee160a1bac404404316d214e855a8b7a0c68⟩,
⟨1487,0x1bab06c832014009904401c40c2050,33,0x2e40efa1c7c2e7865a2b58190c57016f4060834e45378c3c11e22204b6593322da405bcb050dd61bb437708088086025e52988b600b8275029240a88a74⟩,
⟨1533,0x6eab64226711806a02000f907903a81700a904b82200e406a,5,0x5fd12c044a84789332⟩,
⟨1533,0xdd56c844ce24a11806a03300f907903a81520a004c82200e406a,15,0x25947c092b621f444047b105fd263a3dcc6969152275036ac4789332⟩,
⟨303,0x6c832014009904401c40c2050,64,0x1e2ac855d0ab610760a8032d15c12af456a8ab6154c2a9c552c4e4815f05581c7c2fe8b1e15de5b886278d3129ee5b98b74881c1afc5bb82e7816f11025828b1916cb1bb637586ed0ddc202204bc47d133211e252988b60c3c1ac633146f996e12db837c8b6903041a7229d004313a814de29240a880b8⟩,
⟨367,0x11804001f20f2075036016e0a9,6,0xa3c934b255852cc95116af⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1487,0x6eaf3a024a07c83801b00a004c81c40c2030,30,0x4e4877d0e3e05bc9b196af109a55a8aa8064315c05bd066283041a7229d0537915227504cc847d08f1294c292434d0ddc2d965b30b670086⟩,
⟨1533,0x99c3300f907403601700b00548280132088,10,0xb5693602c6244044b00f741ec83db44789332⟩,
⟨1533,0x13383e41e40ea07403601700b00548280132088,6,0x7c796312c1e58342fe9332⟩,
⟨1533,0x3755b2113389281f20f207503601520a004c82200e406a,15,0x3e0487d112a1ec83db4b19960f02de4c742fe8d2d22a44ea06d59332⟩,
⟨1629,0x19d0070032014009904401c40c2050,63,0x36bca460dba27284ea89cb933f269c4ed86e482f01aa45b04b5a96af107620f4315084d2b825598aa6154a2aa0272438f85fd163c2bbcb7114f72dcc35f8b7596ee0b9e1a688058ddc2d965b303e116ce1ac633146f996e12db837c81820d3914e802189d40a6f017004bc99908fa11e252985248151⟩,
⟨1629,0x70032014009904401c40c2050,61,0x65f0bac56a83098dc5292655a0ab50f750b88366838f8f80276c4c742ff05b526c817b49d510f221f4440488d096022543d907b688812d985828b4816322d5c5b2c6ec8dd61bb43770808865d11f44cc847894a61ac65b84b6e0df2010c5b3cb690a7414de29248a913a802a236ac05c012f⟩,
⟨2179,0xdd5e9bb3a00e106082a414009904582000e204902080dc06001d,27,0xd08114836c07a820a442c91f40bde1f2c6e505fe1222188c31585c90a940c10b6616ce20123fc87f9869a11f45470ab516f4⟩,
⟨2182,0xcd103601700a004c822c11001c,7,0x3d90b0610f22c3016dc26a854a⟩,
⟨2179,0x1babce803841820a905002640e206102080dc06001d,10,0x4418ae01a7229d05378ddc2d965b30b670086⟩,
⟨2246,0x6c8b4dd9d010e86783301960a003841b00b805b02801320880430200082030,18,0x7188e2c2dc25b706f910022014402c8048ff30d3417244430ddc2d965b30b670f6d⟩,
⟨2672,0x1ba9da76c8b4dd9d00cc04001f20e807083601900b805b02a414009904402181000710340140082030,40,0x168650b06e28b5b19da3530ab5083210765708ab388c6277e338ca5d8ded1f025994b26962d2c1258ccb1096ab2d545abc9b090f521f444047b20df32db837c88050ddc2d965b30b6716e6⟩,
⟨2672,0x33a00c805b02a414009904401c40c2050,53,0x126929663e04a3c92a224805ab8b18960f2c1c58345380b1e15de5b886988d2d29ee5b9840e0d7e2dd65bb844188e41ac633146f996e12db837c869c8a6f1b564eb432e80b80f84292453a100a201640244430ddc2d965b3004316ce025e45489d40151⟩,
⟨3482,0x668822009c048022c0c205002480c003e00a,8,0x3e80004118036c02e20f50b66069a⟩,
⟨3625,0x19d00cc04402000d806082dc1520a004c822c110061028012406000a,18,0xb180f4c1ee23d3c85a8d9a0bde43e887e911a1ec83db48048ff30bb22218b671152⟩,
⟨3694,0xcc84001f20ea06c02e016e0a9,5,0x136302de5ab8b07960e⟩,
⟨3713,0x6eaf3a019808003601820b7054828013208803881840a0030,12,0x1c52547057016f4060834e453a0ddc2d965b30b670086⟩,
⟨2672,0x19d006402a414009904401c40c2050,65,0xad4054820f467e836c2b8655e047183d42a3454607c088291c522c7858496332c082bbc629016f2dc434c46968b8d29ee5b9840e0d7e2ddc3a0487d0f641cdc25ac5380d63198a37ccb7096dc1be40c1069c8a6f22a436ac66213ad0cba02e03e1012f275029240a88a7420123fc87f98ddc2d965b30b670086⟩,
⟨3625,0x1bab05002640e206102080dc060029,10,0x4e4877d2aa02b80b7a03041a7229d00430771⟩,
⟨2137,0x19d0064028013208803881840a0037,60,0x1c1621640f991f406aa17bc3e58dc90bfc244441d86230b880004ae095662a340190aa6154e2aa027245778a152dc434c4b73081c2dd65bb8714854a198a37ccb7096dc1be40c1069c8a6f0cba1f08804869a0b9222186ee16cb2d985b38097915227501dc438f8a7014e802185248151⟩,
⟨3713,0xdd5838414009904581c40c205002080c005201d,28,0xafe1eb822306b608f008380008c2d0b880a0c14601601c341df4156157c2ad45540a9b0ae02de80c1069c8a74010c1a682e48771⟩,
⟨3731,0xda76c87591a9bd3708c42000e106082f01700a8050022c110080038814008203f01800a403e008,18,0xaa795c40506382c35b10850f5c47f030185f4140c358c8051009142a5810b1c964b⟩,
⟨3809,0x41a07103401600a004902080c005200a,4,0x1c3455e0aa60771⟩,
⟨3731,0xce806601f20e106c030416e0a805002641100710308140092041,47,0x45c09a716af1b923a4c30405c42acc3b841728b090bde314887e910122342e347b20f6d14de4eb43b896eb2dcc5bb850a8d3110383a0444311521bb85b2cb6616ce0f845b84b6e0df21a7233146f982ac0e3e02181820a74⟩,
⟨3812,0x1bd7da76c87591a9bcd106401c20a004e022c11008003881a00c205002480c003e00a,4,0x1c163668ae2951c⟩,
⟨3816,0x6f5b7521f80f406d82000f907803841b00c805c02dc15009902080fc06c01f,11,0x499c471126c29864caca3c9170269c37243040a06⟩,
⟨2137,0xce8032014009904401c40c2050,62,0x6cd0e0b2a325708ab385ba1dd03b902f78fff2d5c5a3cb01163a2c385838b06960a1d262bbc50a96e21a625b9840e16eb2ddc3a0447208590ee21c7c53805d9110c4024805900a1bb85b2cb6607c22d9c358c6628df32dc25b706f903041a7229d00430a6f1492454809793ad0cba4ea00a880b8⟩,
⟨2672,0x1babce8838414009903881a00c205002080a403a014,26,0x2bf87b0088c1ad81070000185a1710141828c02c00ab0445156a2aa054d857016f4060834e453a00860b9217083ad8771⟩,
⟨184,0x32014009904401c40c2050,66,0xabd154e05480a3010b82100000057c58482ac15de33f4b710d312dcc2070b770a700ee21d6c38f8c522554515ca599131299034882da917026c243c887a910109023d907b693632c145ab8b658ddb1bac37686ee101110b24eb432e812f017045489d40a4902a233146f996e12db837c81820d39010c5b3cb690a74⟩,
⟨303,0x69bb2ec09904482180e2031,10,0x7d6871f07a81d6c20f0a4922fe40086ee16cb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨337,0x34dd9d00cf05001bc0b7050025811608001b80c002200f,12,0xf5c1f5c1c00cae0bd63fcc9d406220d3429248bf9002⟩,
⟨337,0xdd5e7401b20a004c82580e206102800c0022008,47,0x372831185d70b921354b0b961d02a231c099908f10cb4196c42694a622d8334058d0b1304600a4c65695ac2ad4547057016f40a943314b7096dc1be40c1069c8a74201a1a685378a4922fe40086ee16cb2d985b380430c3c⟩,
⟨1515,0x36f9b22d63e74012008b03881a00c205a0280124074037018007c038008,16,0x2a2c0d9011801f404080004091069a14de0f50b6616ce0bfc29248bf9002⟩,
⟨1515,0x1b7cd9167401c00a004c82400e206803081680b005002480c0038008,30,0xfa02300002546409215670c4417ac2f790002c38585826a854a2dc25b706f9069a14de29241ea08f1294c45fc8010ddc2d965b30b670086⟩,
⟨1629,0x1bd6dd4edf36459d00a003e41d00e006d828013209003881a00c205a028012406001d,49,0x15da14dc1758a8b8dba1b1a37140f9900126ca4d341a1134e276c17bc3e580011b9217f848881222d5e188c3158622109a5b84b6e0df214e8402434d0a6f22a44ea01ea133211f423c4a5305c9149245fc8010ddc2d965b30b670086⟩,
⟨337,0x19d006c83201520a004c81c40c2050,53,0x1fb04600a9000095192af00490ab395660cba17ac95a8c4f22d445b06568e18163c2bbcb710d312dcc5ba440e16eb2ddc05447db8c3c1ac633146f996e12db837c81820d3905b01a685378a4922fe40086ee16cb025e29d004303d41f5a02e0b6616ce⟩,
⟨1487,0x6eaf3a00e006c02801320710308140060011,25,0xe1f1076188858c95c52ad4173c57016f4198a37c869c8a740d3429bc52488f1294c45fc8010ddc2d965b30b670086⟩,
⟨1515,0xcd1099c3f00f907403601600a9050026411601c,18,0x9b0101b12c044a8869960c21e458602db84d50a943fc88a913a822fe40084789332⟩,
⟨1629,0xdd4e9bb3a014007c83c81d40e807003601520a004c82401160800388140060008,28,0x45c0d08a8e07cb1b92244431183ea0b9217ac9db131d02de5abc42690090d344ea01ea16cc2d9c4cc847d08f1294c29248bf9002⟩,
⟨1515,0xcd1099c1f20f207503a01b00a9050026411601c,11,0x4c742f5816f2d58586cb0c04d50a9445fc8011332⟩,
⟨1487,0x19d007003201520a004c81c40c2050,59,0x3c55d0aff05380a900fd8001068601c02f58230045c20eca8c95c22af055b0ab395662aca197495a8e18163c2bbcb710d3129ee5b9840e16eb2ddc173ca530d63198a37ccb7096dc1be40c1069c82d80d3429bc524917f20043770b65812f14e802181ea0fad01705b30b670151⟩,
⟨1515,0x674023c0d805b828013208b02f016c07601c,22,0x24385760c0613342f790d31ffe5830b0e10f22c3058582db84d50a945b3834d0a4922a44ea08bf9002⟩,
⟨1629,0xdd5e7401f00e106c028013209003881840a0030,51,0x58288698de023c2446824085ef088e36682b705d90bd623903110e1f186030b4583083b195a2c6466296e12db837c8182100a2016402434d0a6f149245489d4117f20043770b6583d42d985b385700d3914e80218a8e15362a7a55a8ae296f4⟩,
⟨2137,0x1ac7ce804782000f906c02dc1520a004c822c0c205e02c812407601c,16,0x1b3e05bcb560b092c3658602f584d50a943314b671152275045fc8010dab⟩,
⟨2137,0x1babce803841b00a9050026412007103401840a0030,49,0x136302de5aa8b108de023c23ffc88d05ef1b34176442c88e40c44387c618083b195a3314b7096dc1be40c10805100b201229bc524915227500f505700d3914e85470a9e956a2b8a5bd0321865d22fe400834d0ddc2d965b30b670086⟩,
⟨3245,0x1babd3706742000f907903a01b00ba05c02b81580a90308104060020,17,0x90e1b9418c0a6688fa2a0052c4472147926c24a880b796ac2c365864b0c0cc5⟩,
⟨1629,0x1babce803201520a004c81c40c2050,44,0x2c423ffc0b785ef11c8366844185d909aa32b468e8d2210b2190c32e951c15c05bd02a514d8198a37c81820d392014402c804869a149245489d4117f20043770b65812f2d985b3853a00861f5a02e00a885cf⟩,
⟨2137,0xcd103e41e40ea07403841b00a9050026410c01c,34,0x5491003243837a49ac1269226252c492014792544434c0b796ac2c605830b0290f22c365864b0c16160b6e13542a50a4922a44eb49d4117f20043770b6596cc⟩,
⟨1571,0x6ea7591a9bd3767402800f9070828012008b04001c40d005001b80c003a008,37,0x142c27064e2cb5b8b5b1b8a58743ee87e41a9832b841d91f42b863724a8d151c045c0d082f787cb0bfc24441f5062320123fcc34d13a807a85b30b6705c911f429248bf9002⟩,
⟨2179,0x6ea7591a9bd3767401f20e105b028012008b03881a00c205002480c003a008,34,0x24988a1122207e80fb87ae0f9600041aa8171046a08c0117083b2a325708aab95672ac8188c47d08e42014402c804869a14de29248bf900207a85b30b6705d9⟩,
⟨3245,0x369db210a401bc0da06802c0140092008,5,0xcdd15a82ae815202a0⟩,
⟨337,0xce803201520a004c81c40c2050,74,0x266836321a607d02408001089615a40510b09186030b4656883b107a570cabc15312a6e5468a8c15172a2c36682f78fff2c4205bc73708830b92176442c92b5275a386058f0aef2dc434c4a7b96e610385bacb77065d0b9e05441ea0fad1ac633146f996e12db837c81820d3905b01a685378a4922a44ea08bf90021bb85b2c09796cc2d9c02e053a0086⟩,
⟨1487,0x37579d005002640e206102800c0052008,56,0x1b8c45044eb8b09160c26e42f585b70c561eb87408c30185a30f035b06c40d7e083800094a61c340a0c146016011c823c43be95df2af855a8aa8153d1c522b80b7a16e12db837c81820d3914e8402880590090d344ea05378771149245fc8010ddc2d965b30b670086⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1515,0xda76c8411608003881600a004901800a4014008,19,0x337435c021005060a30000954f02ae55ec656883b107a57047708771149245fc8010a15⟩,
⟨1629,0x6ea73a00f907003681b00a004c822c10007203881a80d005002480c005200a,33,0xdaf1b744e5c9d5133f269c4ed86e48d522d825ad4b5782f0107620f4426862a2b825598aa6154a2aa0272499908f1294c402c34d13a80ee229248bf9002⟩,
⟨2137,0x19d00ff07e83f019608f03fc1f20ee07082d813c09904b82180b6037,22,0x6d791552938124089891300bfc37a42f7900b0d34292462913ad275045fc8010ddc2d965b30b6704cd⟩,
⟨2137,0x33a011e07f83e41dc0e106c02d8140099043016c06e01c,26,0x82c91e523e8216486996ac2c185af0b5816052c3843c8b0c16160b6e13542a50ff322a44ea08bf90021bb85b2cb6616ce⟩,
⟨2137,0x674016c0a004c81c40c205002480c0052008,68,0x42e0a7066e800f0fc01f743e58001122201902e208591b923548178083b107a1888ae095662af455b0a9b954c2a9c552caa5155013922390805100b20121a683b88aff0cba314858496ee18162c085870c3c0bd62854698881c198a35f8b7096dc1be45bac2e78df314de29248bf90021bb85b2cb6616ce1a7202181820a74⟩,
⟨2179,0xcd103e41e40ea07083681b00b7050026411601c,24,0x27a852cc872934b23884d58a349457223a434c99a16ac2c1843c8b0d96180b6e13542a51152275a4ea08bf9002⟩,
⟨3595,0x1b4ed9084a011607102480c0052008,12,0x19ba1ae0108000105060a300b00771149245fc8010a15⟩,
⟨3608,0x69b840a11c04581c80e206f03681a80b805b01f80e806c01d,14,0x18f056906aa17703d702f006081a682e48a4922fe4008aaf0803⟩,
⟨337,0x67401900a004c81c40c2050,76,0x1b8a4cf44eb91f408fe37242f784471370180c4dc856e1c303548503083b107a1710ae095662bb454c4aa6154b2a94554070585c9110625ac42c8c2d198819746290c0b16122c385810c3c0bd62bbc50a96e21a6253dcb73081c1afc5bacb7705cf0ee21c7c0a8812f14de29248bf869a20043770b6596cc2d9c33146f996e12db837c81820d3914e8021816c00b8⟩,
⟨1487,0xd37674729224b04481c4062018,7,0xebc39d041b0eae2738b6916cb⟩,
⟨1487,0x69bb3a394904c82240e2031,11,0x3eb439d03d30eb6107852485cf0a945b34b6796d2⟩,
⟨1515,0x37afa6ece8e5dc4380a904001c40a00400180080022008,24,0x1a98211c80f923307261f283e087b006be08cc11382302b8a54702af917f2db026b84e71281148a4df452496d2⟩,
⟨1562,0x1bd6cbb88901820b005002640e20610280124080011,38,0x5128dc9237418482da85600cb61868a9695a90cec2c2458f0d632dc25b706f90d392d9e157c6618c53139c0ff06e78a2626fa523cb690a74198a45fc52496ee2dd65bd06f98086⟩,
⟨1515,0x6402a414009903881840a0040,32,0x15de1868b7116e62ddc5bd02f58dcf144c0ff094083af0a9433146f902d81bac37602e780b8148a45fc9be948f14925b48b658ddc2022054453a0086⟩,
⟨338,0x6f5c49608003881600a004901800a4014008,10,0x10a026f00001af80a902a405ca5540abe077d⟩,
⟨1562,0x1a6ece884a016c06801d00c0052008,6,0x35b06d104f80a303b408eb⟩,
⟨1629,0x34dd9d109401bc0d003a01c00c0052008,5,0x7b00d6c1b7813e028c⟩,
⟨2137,0x3757a6ed2067444961c006082e014009104001c40d005001d00c0052008,17,0x12001b8c4ba885e07e40fec1ec013906be0cba20ec41e96d42b8a1868aa816f4⟩,
⟨2179,0x34dd9771258304162091,3,0x4aec85e10b8⟩,
⟨2137,0x37579d1125830414009904882000e206102800c0052008,16,0xefa21645700d392c9437688a909ae139c4df4b6916cb1bb840440430a74⟩,
⟨3595,0xda76c8b58fa6ece882000f207103401840b405001d00c0052008,7,0x20f432e95c22a9a573c4c78772⟩,
⟨3608,0x6d3b64212904001c40d00580280124060008,7,0x32b441d883d2b8255e8aa6154e⟩,
⟨3615,0x369db210b802000fe07d03881a00a0030,5,0xcdd19da341841d883d⟩,
⟨338,0x32014009903881840a0040,62,0x35c026f19ba085010b82a42af0570470f8e181b8a37249da93b61b46382c000015502a42c245778a152dc434c4b73081c2dd65bb842c8dcf144c220c6ea071f0bd6523c4e70c5326fa45fc5228a49198a37ccb7096dc1be45b481820d3905b03760b6595ed1bac173c6ee1011010c054405c0a74⟩,
⟨341,0x6eaf3a210107c038418208003881bc0d005002080ec060020,12,0x132c18ac66a8d06137020d86e513ae275e55a8b7a09b4⟩,
⟨1515,0xdeb81c40d006102c0140092041008803c014008,5,0x1fb00000a90065157c⟩,
⟨2137,0xdd5e6eb34619e07082dc140099047010407e03b,8,0x20ae47d088d0dca0bda26e03018a06⟩,
⟨341,0x1babd63e74734997711208703800f807083041700b705802a414008c04501c40d006102c814009204101f00ec060020,16,0x203e48cc7f591fc136c2c240aa8a51198a29bcae908251a982088ae296f4⟩,
⟨341,0x1babce882a414009904801c40d00610280104060008,56,0x26c605bc321815510b230f02f594a611d623c431106f70f600d549d40822046c179066296e12db837c8b6d83041bac37606ed96ae2c943768b0e8dd72d985b2c53787a7229a55a8ae283a304600d7c114951c2de80fd45700d3907a6377080880862d9a5b3cb690a74⟩,
⟨1508,0xdebe9bb3a397712582000a00410180080022008,12,0x7241ec031f0233153427388bf855f2da455a8118151c⟩,
⟨3713,0x1ac8d4de6932ee19c0b0030414009904001840b0050016808002200d,11,0x19688e08c68203446e88790b5b0b6a0d181a1035f⟩,
⟨3713,0x3591a9bd3767472ee19c0b004401820a004c82000c20580280124074030010004401e00d,18,0x32d11c118d0406887905b516b601c0058000003ea1f043d80e8106085b3cb69035f⟩,
⟨3731,0xdd5eb1c4942300fc04001e40b805481c40d40690308164092041,21,0xb182dd229b45f38c2e2a0051a4a3a133229664d84a3c816f25442c0857f8c3c14de348858d0cc5⟩,
⟨341,0xdd583201520a004c81c40c2050,53,0x116c02de529847588f10c443a047498643275017906698d1d16342c4c58a8155045208c0ad6156a2a382b80b7a14d8198a5b84b6e0df21a720b606ed96cb2d5c3768b0b0dd60b9e29bc8a683f507a63eb405c0ddc2022054404316cd2d9e5b4853a0152⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3731,0x1baace8892c1700a004c81c40c20500248104060011,52,0x21ea2fd886985d0223445a82b005ed1b4615e04758a4e0cb4196c31f04152a5a573cad49567188819d85848a9a291e27386298cc322fe157c6f996d22c143758b6616cb1bb8404453783f52ddc34c440e0b1e2dc25b706f90d3914e802186628d63⟩,
⟨1515,0x37afbaace882a414009903881840a004902080c0022008,42,0x9d69151294c23ac478862218a434b46d187b016122c381aa85eb104408a411802362b8a55a8a8e0df30608376c8088a6f07ea35f8a7b96ee163c5b84b6e0df21a7229d00430cc51ac64ea0749914d⟩,
⟨3812,0xda76c8442207103401840b00500248104060008,5,0xcad104a2088abc95c2⟩,
⟨2093,0x1b4ed9085e010007903881a00b00500248104060008,9,0x157805485704416883d19ba20c04b80996⟩,
⟨1586,0x37adba90a004041f20c102080dc060020,5,0x90e1b9218c89db08fa⟩,
⟨2096,0x1ac8ce885802200c105002640e206102c014009204101d00c0022008,14,0x740822904605b706f916cb1bb858586eb101114e8021853783f5⟩,
⟨3713,0x1700b0052028c14407002000e206d03401840b00500248114060020,6,0x78ab61564049432d0aba⟩,
⟨2096,0x1b4ed6467441820a004c81c40d006102c014009204101d00c0022008,12,0x195a209441115c32af05468a8c08302b523b906f98086⟩,
⟨3816,0xdeb6ea769db2113388c01f20f207403681b00c105c02000e20680280104060020,11,0x570870f95671b8a372431913b5276c4cd499908f1⟩,
⟨3816,0x37adbaad90eb1c4942300fc02e015207103501840b20500248104060020,25,0x147429664d60a3c92a2275a52987740c521a5a368c5848b0e187829bcb758d7e29ee5bb8698881c163c33146b193a8⟩,
⟨341,0x3201520a004c81c40c2050,53,0x16f275a45b0a530da311d623c441686222b9e559c4180ee41dd017ac9d40e93163c2bbcb710d3129ee5b9840e16ee02aa0fd41e98fad229a358c6628df32dc25b706f90d392d9a5b3cb6902d81bb65ab86ed05cf1bb840440430151017029d05378152⟩,
⟨1515,0x6eaf3a20a004c82441120710308140082029,53,0xfaa23f846e842c8a060b6a18ac538068b275a52989d40cd5139c1bac32e8b0e0d701afc23c114f0518209470d028311d623c43be95c52af855a8aa80e2915c05bd01820d392d9e5b4816c164a1bb458746eb96cc2d96173c6ee1011010c29d05378771⟩,
⟨2093,0xda76c8b643ac7d3767472ee24b03881840a004902080c0052008,13,0x8250cba570470c0ee11612273862996d2060829bc3b88a15⟩,
⟨2096,0xda76c840e206102c014009204101800a4014008,12,0x19ba1bac35c082505180a0cae08e181dc229bc3b88a15⟩,
⟨2137,0x337597712506601400990308164082021,15,0x4468869933221e452982da85ed0d1617082f916cf2d9845489d40c3c⟩,
⟨2672,0xdebe9bb3a207103401840a004101d00c0052008,5,0x8250cba5714aa80771⟩,
⟨3608,0x6f5b75226712507f83f00f906c02e00e407103501a00c205b028012408203a01800a404000a,29,0x9d71890277c6dd0d8d1b8a4e5c9b213aa269c4cfc6e482f01aa4209441106322b825598aed154c2a9655284e4933211e229bc3b893a8⟩,
⟨3610,0x1bd6dd488c03f00f907903a81d20d806081c40da065,6,0x9d514c81b8a52cc6768cf6⟩,
⟨2672,0xdd4ed3b645b21d4de9bb3a22300fc07802e00f907083041700a004881c80e206a030814009204101d00c0052008,36,0x2850481c5ad9457219850f43ee935917361ec0a618bac1010338c66e8e1a26b83724178154a0cba20944110cc50ee25b98a7b8c3c18a42c2441803042dc229c050a93ad⟩,
⟨3610,0x369db2109401c409204101800a4014008,9,0xcdd04201ae0000028c050605803b88a15⟩,
⟨2672,0xdd4ed3b645b21d4de9bb3a224a11807f83f01e007c82e014009103901c40d4061028012408203a01800a4040008,14,0xa530a701c3028549d40c3c161220c0b7095502b82553070d0304⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7c00f401e003b007400e401c0037006c00d401a0033006400c4018002f2df800b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a003380662e020194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c0114022004300840104020003f) else (if page<3 then 0x17e02f805e80bc017602e805c80b7016c02d405a00b3016402c405800af015c02b405600ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010a021004180820102020003f807e else (if page<4 then 0x1fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0 else 0x27c04f409e013b027404e409c0137026c04d409a0133026404c4098012e025a04b0095812a025204a00938126024a0490091812202420480330011f023c047408e011b023404644648118022e045808a8114022604480888110021e0438086810c021604280848108020e04180828104020604080808100))) else (if page<8 then (if page<6 then 0x30406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016e02da05b00b5816a194805a40b40a1902ce05940b2016302c405840b0015f02bc05740ae015b02b405640ab815602a8054c0a8014f029c05340a60427029605280a40147028c05140a20143028405040a0013f else (if page<7 then 0x38207000df96f5037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183 else 0x40007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c41f01ce039a07300e581ca039207200e381c6038a07100e181c2)) else (if page<9 then 0x47a08f011d823a047208e02f20237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e0e1a1060086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c10302050408080c1010201 else (if page<10 then 0x4f809ec13d027904ee09d813a827404e609c8138827004de09b8136826c14e009ac135026904d0099c13302650c460990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e else 0x56a0ad015982b205620ac015782ae055a0ab015582aa05520aa01b602a7054c0a9465682a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405263b901490291052020b430d0e0b051e0a3832e828d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d)))) else (if page<17 then (if page<14 then (if page<12 then 0x5e20bc017782ee05da0bb017582ea05d20ba017382e611140b9417209c91b340b8c17102e105c00b7c16f02dd05b80b6c16d02d9142c0b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6 else (if page<13 then 0x6640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f2 else 0x6e60dc81b8837006de0db81b6836b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a0333)) else (if page<15 then 0x7660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba8374 else (if page<16 then 0x7e80fcc1f883ef07dc0fb41f603eb07d40fa41f403e707cc19d81f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b4 else 0x86a10d02198432086210c0217842e085a10b0215842a085210a021304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f5))) else (if page<20 then (if page<18 then 0x8e611c8238847008de11b8236846c08d611a8234846808ce119823284640c36118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d08981894225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436 else (if page<19 then 0x96612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a8474 else 0x9e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4)) else (if page<21 then 0xa6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f4 else (if page<22 then 0xae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a8534 else 0xb6422182d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba8574))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xbe817cc2f905f10be017bc2f705ed0bd817a82f485e80bce17982f285e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba062e16e42dc05b70b6c16d42da05b3 else 0xc6e18d831a86340c66052431886300c5e18b8316862c0c5618a831906290c50189c3130624195c188831086200c3e187830e861c0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bf817ec2fd05f90bf017dc2fb05f5) else (if page<26 then 0xce6216433906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cbe197832e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206431d02190832092820c8018fc33a0ee80c7c18f4716063c0c7618e831c8638 else (if page<27 then 0xd701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35086a20d401a7c34f069d0d381a6c34d06990d301a5c34b06950d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b8881 else 0xdf01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b9))) else (if page<31 then (if page<29 then 0xe6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c903918cac0e441c84390071f0e3c1c7438e071b0e341c6438c07170e2c1c5438a07130e241c44388070f0e1c0560386870c0e161c2838487080e0e1c18b7c07050e941c0c38107010e001bfc37f06fd0df81bec37d06f9 else (if page<30 then 0xeec1dd43ba05eb0ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d343a607490e901d1c3a307450e881d0c3a107410e801cfc1f9073e0e7a1cf039d873a0e721ce039b8736 else 0xf6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d18a150f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc0777)) else (if page<32 then 0xfee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f043e007bf0f7c1ef43de07ba0f721ee03db87b6 else (if page<33 then 0x107020dc41b0d4e106a2f2c419883207e020c4417882e105820ac41508c610502094412082310442084410081f1c62207840e881b0e96206840c8818102e205840a881410262048408880f101c1a48406880c101620284048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f8 else 0x10ec21d443a087310e421c4438086f10dc21b4436086b10d41c1043308690f8421a0433886510c8218c431086110c0217c42f085d10b8216c42d085810ae215842a885410a62c48429085110a0213c427084d109821284248848108e211842288441086210870f8841104e210041f883d107820ec41d0839)))) else (if page<40 then (if page<37 then (if page<35 then 0x117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c4448888110e221444205cf110404bc440087f10fc21f443e087b10f421e443c0877 else (if page<36 then 0x11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1190231c46288c41186230846088c0117e22f876708bd117822ec45d08b9 else 0x127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa)) else (if page<38 then 0x12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a else (if page<39 then 0x137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a else 0x13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627204e389c6138a27104e189c2138227004df89be137a26f04dd89ba))) else (if page<43 then (if page<41 then 0x147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a212c5120a23144428845100a1f143c287450e0a1b1434286050b8a14142628485088a10141e28385068a0b141428245040a0702a428185028a04140628085008a0013fe27f84fe89fc else (if page<42 then 0x14fa29f053d8a7a14f229e053b8a7614ea29cc5390a7114de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a54195e05985298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e else 0x157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e)) else (if page<44 then 0x15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc13c0aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe else (if page<45 then 0x167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd else 0x16f82dec5bd0b7916f02ddc5bb0e3f16ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x1702eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8c17162e2841a0b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d else 0x17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef00a88155) else (if page<49 then 0x187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb else (if page<50 then 0x18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b else 0x197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580a74010c32ac6548ca8194e32986528ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b))) else (if page<54 then (if page<52 then 0x19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf else (if page<53 then 0x1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c069785fd1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff else 0x1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e)) else (if page<55 then 0x1b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f else (if page<56 then 0x1bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc0 else 0x1c8c39147220e431c8439047200e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6038bc7170e2d1c5638a87140e271c4c38947120e231c4438847100e1e1c3a3870b7f0e1b1c32385c70b0e151c28384c7090e111c20383c7070e0d1c1838287048e081c0e38187028e041c0638087008e00)))) else (if page<63 then (if page<60 then (if page<58 then 0x1d043a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394cb7d8e521ca239407278e4e1c9a39307258e4a2dfa283040816fa0e9c39247240e47 else (if page<59 then 0x1d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e83 else 0x1e103c1c7830f051e083c0c7810f011e003bfcb810efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758ee71dcc3b947718ee21dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7668ecc1d963b287648ec81d8e3b187628ec4)) else (if page<61 then 0x1e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f09 else (if page<62 then 0x1f0e3e187c28f841f063e087c08f800f763dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0b8d1eea3dd07b98f721ee23dc07b78f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7ae8f5c1dd43d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f49 else 0x1f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f88))) else (if page<66 then (if page<64 then 0x201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f2c7e50fc9 else (if page<65 then 0x209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d10192030405c80b1015202820a4809901220224040807900e201a4030805900a else 0x211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a24140827904e209a4130825904a)) else (if page<67 then 0x218e431886290c4218643088608883218042fc85f10bd217842ec85d10b9217042dc85b09ca216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a else (if page<68 then 0x2210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8 else 0x2290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c8851109))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then 0x230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a891500d26453c8a7114d2298452c8a51149 else 0x238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188) else (if page<72 then 0x240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8 else (if page<73 then 0x248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208 else 0x251039b89439286250a4a0c940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248))) else (if page<77 then (if page<75 then 0x25904b1c96312c525884b0c96112c125804afc95e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a280b79289 else (if page<76 then 0x26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c9 else 0x26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a)) else (if page<78 then 0x27164e289c49388270e4e189c2938427044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a else (if page<79 then 0x27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c else 0x28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc)))) else (if page<86 then (if page<83 then (if page<81 then 0x2890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca091411282032a8a07940e281a19d4a060826 else (if page<82 then 0x2910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca251449 else 0x2990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dc34a14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca451489)) else (if page<84 then 0x2a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c9 else (if page<85 then 0x2a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca851509 else 0x2b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa51549))) else (if page<89 then (if page<87 then 0x2b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac51589 else (if page<88 then 0x2c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c9 else 0x2c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb051609)) else (if page<90 then 0x2d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb251649 else (if page<91 then 0x2d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb451689 else 0x16f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b72881c2dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c9))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 45, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5869) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5877, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank27341) j)) : ∀ i<5869, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
