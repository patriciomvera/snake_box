import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010080302e9019d5b31e61f0918160a0709180c0230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907031b02bb019609021f20011e0903378208291304032d01e333be0f0918031d10090402e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,557) else (0x33e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b083208070510030509022f853a08038c0c0709310c040f0203070e0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a701de0207070a060401872f34bb0264071110080501cf140d0305018730fc01da01f11807090705018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a033383224f1329100421080201af143c031e0502318a01804020181803050800,511)) else (if page<3 then (0x32c542021c570729070401c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c30419030402ea670305070207091711100b0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c06020199600f09070928070501e333cf18600f0907072307100b0401e333cf186f0907072a0709050a0c0204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a04251004036f1009170a0710010209030c0c01071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309050800,590) else (if page<4 then (0x1b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f0712040536e60907090f083007022f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907033192743b1804042f85028338019f0907090f0804359919780f0702100807191f0b0236da0c44030336da0c35030436e605300f1c0c050700,621) else (0x1b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e06020708090315031d0c080202850804032d080705080201c01f190703021f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609180604019d2f8603bb100f09070612090410180266040a61600f0907090f070430b501b1100f091206071909035a5b02d131e6100f090707110f0a100d02318a018040200f050334e9447c0f2808030e08045c02fd31d9780f0910170a0707090c02328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040332a55940241b09180318090103d931d91820250b1f1007191809050d0201fe0109050310040d0c2501160c01039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f30290714050600,618)))) else (if page<8 then (if page<6 then (0x1e302d130fe681f09070704019d2f8601eb20301720280810280b0203180f032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a320701038c0c090329050436f210020510038c1c09031904062d09012c01b4019d2f8702ea6708090718182c0c0101f730cf018010313706023192740c2f040401e301f72f8503bb100f101808032d33a402840838410e010207180b04030c09031505042eea1b02bb11026d2f11080407080a0f04052f8501eb500180101f090807190a022eef01d20199054b1f090709170a0332c62f08060201a0060433c6280f062208112b0801019c2f8503bb100f09071127090232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b72802042c5b34d6090707110818090230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201da071f030403050202021b06045b30fc02cd027c071f020f090430a403e10207070a060501d60305021008071908035623018703045b34b8020634a83d01a2030501c01f081104032c01b4019d31d918055b07080907290c0403860d01020712060711080a030187029032d57a3a050401872f34bb02640708241607070b0231a93001873a07010624080130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab620050400,663) else (if page<7 then (0x2d75028060105040612100a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e010702041420080501910f09181a0607051c09023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f06111108182201820901018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a18040849090136de080c030336da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f083c050800,600) else (0x1bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0132ac2a56402a15090810090a0201c0201807040201c020020401cf111e030301c038020401e0180601110501018037190c0616010609061210060d00,425))) else (if page<9 then (0x1c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a0302e9019d5a2eac03cb300f1110090360019708090732060436d701086001900f091f1a0f0f080201b7308503f50d290408070c0c0a0201f730e7754b20030d050a090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f060305012d33f901b72804062d35b0100908070811071f0a02018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210070400,494) else (if page<10 then (0x1c001060f03020430050501c1010633c6404510052f0605348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d201806025b2c0101862d019d2f871a32061801e741180f1f010709110708070a07091a0235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f20090117070101e12d2d019e319047184110050b0f09181907131102328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c0202030c080b00,627) else (0x1008080301400103200103211ab20204231ab11e0206050120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238010301c02718180701090700019e162ef002a36818180a15690a0161480c0305073507420f0f0b022d33d901d9020510080741090101e0100807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f78040201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f08071907022d329003a009070908070811280b01348701bf02080720060201e1170106051b060201af143503032c015a59019d5a2eac03da10110708110d03019d31a9724e2e05042c5b59019d32d107080907070a160a0d0330a402a301be0230050402a301c0012f0404019d31a901b9072e020807080232ff01b808030421060101c0300807031e0601329702a8040201972006022d33a95001a80711100f20090333ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af30081107051c080800,514))))) else (if page<17 then (if page<14 then (if page<12 then (0x1cb30f7010b091102013c1f0437370d0103860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136de1110080719060336ef1008070811060336ef1008071108060336ef10080712050401b7091f08090107071f09013192740c052a110719110902594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702058f31bd3b12030b110704379903041701020c070236fb1b0a170304080708012a06090302041806080101b45b5b30e70d018877110e022046010907110f070a21050a16000180010132a91d4203021010020218010308084003012001031001b32d080709071101201e023e0d0120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f0303300808090400,461) else (if page<13 then (0x180601c030502b301f00206018070020601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a0702038c0c41030436da113c030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152405027c3b18111807083010151c03110d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b0200,455) else (0x36e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111f180704423e601f060b0f0a080435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020503028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f0306380c0800,421))) else (if page<15 then (0x31f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b0e0700,391) else (if page<16 then (0x200103101010030130b61801a83f0a0806090f09010180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c030101f72ee602f61b0f0918070f1a050a0c012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f030204380601019c2fd0402402019c06081010030c1110070b0648301301500a26262a050104872f8603a9096127060103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a0c100500,566) else (0x10023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a020330b801c03f03550503202010110400,420)))) else (if page<20 then (if page<18 then (0x3c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407012ead02d218400403022610311c0b0136e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c0216020109120a035c2d01b3019d2f8702d2780f091008190710030f0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120023e110400,534) else (if page<19 then (0x40010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157204150700,448) else (0x1bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05170a00,478))) else (if page<21 then (0x33ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204190600,454) else (if page<22 then (0x18040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140190800,399) else (0x31a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02041b0400,446)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x2100202080810030120200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fa8018a01c32004170a780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f020634c2550b1f09080f030608110b024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d701c0800,484) else (0x702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c0334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c0030532ac0107019d31910180403f05043191552b400f300a070335aa08380180040530b25e623e060c0e3f05050a0301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c060235af019b200a071106014010101f0400,517)) else (if page<26 then (0x20200202432ead01b201f8073808182009010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040001f831c010010608061103030b01a90c0102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050201f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e0729080132e90180630c10090809270901019e2f85028b5543283f070230a3028b5553180f30070231d702da063a191828172109010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a0801713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c90801884105021018020264600f04050709080704150f0231bc3702b7030732c4690282030e2a5030080303d931f1200a3d08090720090301e35b30a102d378050702be30a102d31e01103019180707190c035a019d2f86513201ca160806020f0f042e0111040110110f15032c01895a30fd1a3802c00f380709080907081110020180403f030401c7041c18030e06025b59019e2fb301855866021e020a020c06010b06083f130432c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c03f090810200800,648) else (if page<27 then (0x3c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101105022d3298019901f007080504180903200c0136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f8602ea054a0a264007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f0303432fdf01d70a1e11272020210a00,428) else (0x32ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c090101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c0904014001023801020408250300,328)))) else (if page<31 then (if page<29 then (0x31e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c050330d002c42107171106033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132911868030202d231d70f222807123f08180a0132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c030232a93d3112040133ad0704057b050233b8010432d7350e720e0501028c7130e101af10310f0918031d0b0201e301f72f8503a32f080907200903028c7130e101af1040090711010e11080d0132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a04280700,514) else (if page<30 then (0x1e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c17070203da32b10708081810110f180a0130cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a030333ae4f0203019d2f8603bb1f4005020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a0702019d32e0020432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b10f012001a10501018731fa100302019d329007090189050133c4010232d40102019d01032d32a90202329301023383010332d5430180280400,481) else (0x1cb2ed803ad70040201b430a302f210306b0602338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b377030334e57202032f34bd026b1005022d35b0020331d90187020334dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe010433df010535b20e79030434b9010634a90e7801070140070110010308023e030131d901870803030233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20290400,424))) else (if page<32 then (0x4332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f03015a2e31ae01e0100f09011604330c0c01338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131ba021e740402018633d20c1f1108071f1909030c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc03091820050130a303ad02610f0501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d02027131e601bd03027131e030100183022c0700,430) else (if page<33 then (0x32f37c010e070218070201f00f050517050235af7c0f0903152007012d01e331ce01f0040635ad7e0f0918011f07012d01e331ce01f004067131e66b0f0918060301f00f0903150306022d33b101f00f091801021d090101f00f0622040233b301866a0e01051c071909011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e21030301b4019e2fb37f0602565f09200216071102063f11022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e061c4e220e12080233856a010e130e011108022f85028b0180401f20030e0801019e30b208565f0625160911063f050c0e0102bf30861b02cd7e06090918160a022d01b531fc01f00f09180115090202bf30a101bb0192060e29020f100f0901070f07020e0a070f150230e7019501fe01090711010e09032d01b531fc01ff090711030c070a0201e55a30861b02eb06011305090807090f0901070f091810060a17012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08024330b701a2021c3f0603018041023c04032f85028b01c01f20050302d230b701b940070e0b1f09080f0a0c0201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301802e0300,604) else (0x41c02020818020201d301fe0108100a0620080101ea01807f0603081f070101b4019e31e6101a060a100502121629170e012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c330603019d2f8603bb030402e05b1f030301b431de01f0070e1a0603318e07090f20091916080332a9180a0304019e31f817210711021508031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070132bf3e090f090f0901182f0f0b010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b070133c43737030235b208061032301e20080201f831ce184f0403019d32e0020432ca010433c63730070402019d30911801c02e02181817310a0330861b018b01c3310b090810210e022f06090f0101800103400808030134a217092048380a063109002d2e31d902d10e340e285109012f861901f16040070e0b50090101f00f03020438060101ff0603073105015b33b301866a0708060433b301866a0906031e070201f00f03021c0502018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b0306052d33b101f0030731d001856b01020c060401862d31d32001c7090f110f120f010707080f040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050301f00f05030401ff030204040302bc32ee0838410f07021820300b00,565))))) else (if page<40 then (if page<37 then (if page<35 then (0x71329b02033387054b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219080332ee08080511191107090f0a470a0d01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a0605012d33eb01800d02200e3b080401804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da01082fa002ba350a0e05052ee902e73f1107090712560901019c32904f030230a103a3020333ae18370302019d2f8602f04b0403019d2f8603902b1f0502019d018831b0030431fa17101018050201f831dd10031540060110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da0c290505174827090110200202021e20310400,440) else (if page<36 then (0x780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c040302e8338f7602070202030208070d01030137100004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060231d702e00310080720070431b601f803030f050401a33f070710050331b601f80303120d060302b803152a040501cb38071704042e32d410111905061e21070704053f070304090712070201b718290601210f0702019b1c190703170502080a0a0201c0380728080502182006010512010908070a0201c038072e02050231a501b1370810050409330707090711070331a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101c00f080a1701060e05500a0101b52d31a402a4400a070721010e0241360e00,568) else (0x1010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f040301f8070f020707020f1209012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070201872d35a4060810061a08022d33a901ff03052f33ab018d720819060334a20f31480f05040199070701071206035c2d33a901807818060434a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e050534b96b020b013506032e35ab027c07050536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d014001020802370300,566))) else (if page<38 then (0x2c5b32cf01f804065b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d060101990707080120060234860188056b07051c070301f807140d0f11060133ab01800e6a0f070210110f0a0134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06380a0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f08012d2f33cf081a025416092a0a0135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334ab08066a16050334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022020370400,494) else (if page<39 then (0x3c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050131a9018d01a6300a040c0f09011604330d0101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d07012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b0708170220380800,513) else (0x30a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf30107604012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a0214053b0500,479)))) else (if page<43 then (if page<41 then (0x31fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f020501050c101d030e070302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a26190702010710090202ce040f0f1a18060301fd16290502110960080134a2070e221917060233cb080202030306082b031e07080202a4161019070a15070302a515101905020a100502590b0101f72eac018b0284040f090405570a012e338f0818040230f301f9261907050501991629050202180f080232ee152a18100851070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e101148060102e608080511190a0707090f0b03019c31d808060a071008180907080a0d022f8502ce040d0229050c080702d30e0a0711070a070802d306080a1807070307070907110d0330a126018d01980102050816011f0a0709070f05075d3004018d151019070208100502080901471201019d2fd502023801c003041f021e020711263a100101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff050408102006010565021404012807281011104007000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081802021010203f0400,596) else (if page<42 then (0x20e0202040c0202080802025b2d33e0450183030507022d33ab01ff03020330070135b2047515040235af7c070e04022ff602cf7c0c092a0601463e7b122a0901060b10160711270e01021e0202041c020208180202101020030101fc03030618050235af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d05022f01f72fb40280442018070e0327060502130f0102d35807111710110f080135af018912140c050134a2110f20411f060333ab01800187020e050333d85101930418050233846e041f04032c5b32cf01f8071107071109022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870400800,528) else (0x2d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a504771030410600,373))) else (if page<44 then (0x31fa01e30d501d200602081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a502025b34e5220180040133a106122a6f05013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050101b5338310200a07090502120a0231f0018801b608330e21013f090132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c0701368b07280709190601124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e0105044608000180450200,389) else (if page<45 then (0x1802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd0273040335c04237030301e432f31f200a0709071101160b030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b97801070120060133c8160a08711f060110010308021e030110010308041c030101f708060a1805011010020231d101fb0735095706031808020233d4130186030334d001045b34ce1f030334e801045b34e60204348e010435b2010533cf0197070110050102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f940502008490900,378) else (0x100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f060130e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040101f00c03091805012ff13303922019070810154c0a00,459))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x28071117101106010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070101f00e0105410206022d30b51b018301ce12100f4109030f050119040633bc06110416100f0901390a0130b71b018301e0100f41010d2c0a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e03012008784d0400,397) else (0x404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040032ae290186320807180a070f061b0c0101f00f030204050201f00f060318050132882802051f0907281011500700,381)) else (if page<49 then (0x804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180804550400,366) else (if page<50 then (0x34c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501349501042f3493067a065a06000180010108021e590400,382) else (0x2060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030133cf072803020712160302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818600700,480)))) else (if page<54 then (if page<52 then (0x2d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a06313310090208010201f62f85038a180907080a1609030c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b008404305022f32f901c01f1108071012210a02318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c0301200878610400,401) else (if page<53 then (0x7132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d101f80e081002200f310e0a01018931ba1d02d10708122f090711160c0234b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c020437090201e533930221070709071101160b022d35aa02032d35a8020334e57202032f34bd026b04030808080301100206030110040202020204030101e333cf0e790403038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e60180660300,409) else (0x1e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020035e1010101e134d50201358d01022d358b02022d35890180030102983f0402142404081e0901018901b532f3070810200a0709071101150e012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07002d35b602013481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e6b0500,413))) else (if page<55 then (0x338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090134a301021211051e1b01230a0131993401fc0102241d2102210a0134a30e08120f12070721100a0134ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6730200,464) else (if page<56 then (0x29f380705041808050909020f05050f08071b08080806080c02319601f008071805042f8501b301d728080207070211190e07030601110803051b06011106061a080612200601060b060302b61e122104045602eb0e01091006040e080703020e06040f0707050b030806080205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050150020e019f11102f0907110a0202d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f7c0800,494) else (0x1910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e1007035b32af019f1f04052ed7019a01b807183a06040198019f07180406070708020707023808042f8501b301c01721050401cf0108019801a60208019f1802201805045b32af01b707231706041001c0020701a618022804061001b0300804063e010701af290a030701b6082c0308038606011b07050706010708121707030707090709030703021a040803020c0e021e1a070502840e1122040602d7021e0218050211080201e11707050c05025b30e11b018301ce120e020f380a0301e019060533050330e21b01833801a503100f2909040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a08031612170307071007052f8502d908121e0908070612120c0307070907080401c4230d130a1005020809031001d010080a0706032e070a0301a7081209063305090101870a00,556))))) else (if page<63 then (if page<60 then (if page<58 then (0x2e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f0503200b020702b63707040507030503070a013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c080302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030802100f07032f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de02100803060401e0100902044106025f010b019907070802100f11300902018801b608021f020f0f080301c0032e030401b728080a04045001a807210f11010e08030106120f2807210101870900,458) else (if page<59 then (0x1b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f09100f05053801ab0d0b04191007030f05230305190f20030419010702be0809090f05061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a20111006045b01f72f8502d20f41060502e12002062efd02cd2008040601b2019b1311190b060708052f8502df1f0c1103040705308a01c0200804030907080302ca3f070307100106080301d70a1a04040302ca460307110303070331e80e0209060f021d080401ae112a070904010208031a1f050108050202d307060b17190711070a01870b00,555) else (0x19f180c1428050207080622081117070202d10806123005032d32fb01c038040432a101be2119040401cd01db0703050e10019f3b06010707080301f107030410050201f10707050b050201c807180139050301c901076001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a61803065b33c7070f0907022f080402c9010602bd310e030431a2070f12280505101117030502bf0611020f0811070501e920020602d00902080810020f1108060502fa010602ee0106100f12030632fa081002170a06063801073f030703060c1217070307070704121e0307020509070301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a050212090130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c0f01870900,445))) else (if page<61 then (0x1c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df03052d31f1018801b60821060501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba150901112706020c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0070909040402a7150a08063006025b319702bc0c0c02020f080401ff0a0e0a07052b1201870900,485) else (if page<62 then (0x3110d280404061b0f190404040309040b0316070401c103111020040807042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c060102ac3f0901070106090802182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c0050531f102c61102200504019801a60a0e02080711180903432eac01b301c004065b32af01be0307019001a6180220011707031001b01028040501bf1001b03008070907110901321404030a041007011801a83f05040107070504090f0c01050304030e1f060301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72402041f1a030201091504080302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336090231b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d1003041f110c0309040f070301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a0703301d100304050402f40403090403080306090101c020100f04031907100502050305080201c0201f03020401880700,583) else (0x2d02df041a0103060804018a0a0010100202080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b102807031e01880800,416)))) else (if page<66 then (if page<64 then (0x220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac0730030402ba29070908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0130ff2d029d070f12280710090202bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d01090804018a0c00,497) else (if page<65 then (0x4080202020638030170018c030c060a312308014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301cf18020601e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d33080130010124018b0200,376) else (0x1f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e0301200103100838018d0400,394))) else (if page<67 then (0x200103100802020206020204043803010504072003020427080120200202018731fa020301f72eac038a03033010020233ab070920040101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d329709080402071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb0105111f1d0304030d070232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f0302043801900700,431) else (if page<68 then (0x241d020109120109080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b01910800,374) else (0x83802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd04182024060201bb061f011e0502018b0201c03d0502040602110a0202a1030901033806090c0902400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102ca0106051c01110a04060c060a01960e00,406)))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then (0x1fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e410701349101031808020233d001045b33ce1f030302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c30070132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d2005025b319702b702030a0e0211120a02021e02010201f6020104180b150b1d0a0110010202ca0f0622190710070101c01f1907030d060102af281904060e0b070131ef400801990400,391) else (0x33e8040739040101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc0309034103090702019b0b00,405)) else (if page<72 then (0x1e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f03020418070104111017030e06020703021c1703020c0802018b01c1023c090503018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e019d0400,463) else (if page<73 then (0x34fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a10400,336) else (0x201020199070f1220010e0701291001ec030d170409100406090c016f31e04003020838020230100202019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a60700,401)))) else (if page<77 then (if page<75 then (0x201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a171010050202a40a030f2005100701339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e070134e301032d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090102b0010732ab01f807070812210e01a90900,421) else (if page<76 then (0x1f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110010302083803011001030220020208182003013001023e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe0109182005016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01014e0201fc0104142b0d08013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080301ad0900,393) else (0x32ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805053701b00700,390))) else (if page<78 then (0x3c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc020121040201f903031e032006014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e070301990707080207070220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711102101b70800,488) else (if page<79 then (0xc0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e030201fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2001bd0400,373) else (0x2be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c040801c50400,310))))) else (if page<86 then (if page<83 then (if page<81 then (0x20020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a81003022d34b202032d34b002030808020201e333ce0f030334aa010502b70708012001c90600,337) else (if page<82 then (0x20201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a00e01d10300,327) else (0xe010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d029132fa0c04025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e1040034f301011c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040201db0400,331))) else (if page<84 then (0x284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034e301013381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401e70200,316) else (if page<85 then (0x1ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028802890200,278) else (0x1cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f202a70200,278)))) else (if page<89 then (if page<87 then (0x196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a02cd0200,280) else (if page<88 then (0x1910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019902f70200,278) else (0x6301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a03970200,250))) else (if page<90 then (0x4301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016703c10200,216) else (if page<91 then (0x1804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014703e10200,222) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df70200,208)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5869 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5869, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨539,0x1900a004c81c40c2050,71,0x4e209a211ec1b9217e04df060d14144e8447886330c6418a84dd026f1aa620b8adc155d2a86551c10e067e1b462c4410d914a27380a5857907ac2db234ccb6f16dc1afe5b8cb73077c0ef237503940bc014e6282c44616c32cfa5804af216b72d4a5b086ed8dd61bb437708038bc105c42efc6630df32db05b4c6f916c9062434ec6580caf⟩,
⟨539,0xc805002640e2061,11,0x5b78b6c96e615e42b8857e021b1be434ec6580caf⟩,
⟨623,0x369db22d3767401920a004c82180e2031,23,0x3da4a4e92962c4e580c8ab87282bf021bc3b18872111422606f98a4b22944e708bb8ff81bb85b08b6196c5⟩,
⟨662,0x3755b2113389281f20f207503241520a004c82200e406a,2,0x8ac0d30⟩,
⟨1916,0x3753a6e0bc83f0116071036818406e030,12,0xfa6245c3f606371b8a3ffc3508900149645dc7fc15c9⟩,
⟨1916,0xce803801520a004c82200e206803081600a003a,66,0x7ac896621f04e209bc93ab26fe1df099a8dc92d705ac86368c751a9c0bf86a988540cce19a0421082e2ac05684adc95c82b8e5718ae195c9124c0a5840b132811ee527418916e31be635fca7706a114e6292c8a5139c22ee3fe06ee16c22d865b141378d332db85b60b698df2198c5b985710b2b1a76086c6580caf⟩,
⟨2159,0x1b4ed9085e010007903781a00b0041,5,0xcde19e6342052f0c26⟩,
⟨2162,0x9281e40ea06c03241700a90500244110086,3,0x3740855939c⟩,
⟨2186,0x369db22d3703e41d40e106482a4140099045822010c07103781b4074036,38,0x3f287b816ba204080e8cfe295c23a4b2e0f792d4443c46e88f6c1eb65890b15127e250223a8b6f14ee2db05b4c6f9100020023ffc7f4100322944a586f9915727424e708bb8ff8⟩,
⟨2571,0xdebe7401520a004c82200e206803081600a003a,53,0xf951f1e4ed89f28ce416ba1fa03f287d3122e18cc480088a1b4621bc421082e2b9256f0ab096de1ffe1a84539826f2dcc4a5869996dc15c42cacb6c16d31be434ec6580cc61be6175c2df11570ef8086c8a5139c149645dc7fc0ddc2d845b0cb628caf⟩,
⟨3007,0xdeb6ea769db21d646a6f4dc17007083601920a004581e40e407103501a00c205802800f0074030,34,0xa1a0b9e23fc52ec5d7937f19c833785ae8dc50fd01f943f607b810164e8c3198dc92ac00bf8ae415c31a9c21bc421082e06241a849ce0a731338292c8bb8ff8⟩,
⟨3007,0x6f5b753b4ed916c87537a6e07083601920a004581e40e407103501a00c205802800e806001d,23,0x166022806650bc0122c4bf8a5e2b425714a9415ba2b7056dc5df899c2db05b783508a730bae292c8bb8ff8⟩,
⟨3008,0xdeb6ea7591a9bd3705c01f20e106c032414008b04001c40de0680328140074030,20,0x286847f86e48b9e29ee4dfc409880e1b8a2d743dc0cee10701fa09d0939c22ee3fe06a70842⟩,
⟨3008,0x1bd6dd4ed3b643ac8d4de9b82e00f907083601920b8050022c0e20680308140074030,23,0x59845cd943427ce5a845cf0dc926902ebc6838ce419bc2f006a9882e1fd2400c5398a4b27424e708bb8ff8⟩,
⟨3009,0x10481b00ca03c01800b403a011,3,0xcc0360834f⟩,
⟨5869,0x6f5b753b4ed90eb23537a6e10485001f20e106482a411608003881bc0d806501d00c003a011,32,0x24aa4934b3288ea29884f3c5cd943427ce24006e48b9e0c66204c407080b0f702f04a570cf7200040047ff8fe920061a8494b05d7149645dc7fc0d53⟩,
⟨5870,0x37adba9da76c87591a9b10284001f20e1065032417008e03901c40de064,13,0x1661173650d09f396a1173c37249a40baf19c4339066f0d53⟩,
⟨5869,0x37adba9da76c8b4dc20910285001f20ea07083241520a004c822c11008604001c80e206f01d00c003a011,23,0x245c31987d312001fa044516ed2ddc37ccb698df22dbc3ffc7f490030d4245282eb8a4b27424e708bb8ff8⟩,
⟨5871,0x1a6ece804001f20ea06c03241520a004c821807e02f,18,0x93f08c111d417e840305ff200040047ff8a4b22944e708bb8ff81bb85b08b6196c5⟩,
⟨5872,0x1b4ed37674041214008003e41e40ea06c03241520a004c822010c0800360194074030,34,0x8788f791eb658a892a927e250223a848006332dde1ee0a570bc119ee40008008fff0d424a586f985d70b7c292c1f0087222944e708bb8ff81bb85b08b6196c5⟩,
⟨5873,0x32ec11c0880240116061028013406001d,9,0x1f200020d4008d86a1149645dc7fc03e0⟩,
⟨3983,0x4940f907403941b00d00668324152088,3,0x3e549db0f8f⟩,
⟨1916,0x67401520a004c82200e206803081600a003a,61,0x16ae2d444ddc9ab942329ee4dfc6e28cee1a9c5bc06720f8f27ca2d74b7895602a2254a0add95ba2b6e2f009d08da3177e282c43905be22ae1df0b718d7f2dbc53b85398a4b22944e708bb8ff81bb85b08b6196c504de5b9894b0d332db82b88595821b2db05b4c6f90d3b196033186f98caf⟩,
⟨2571,0xdd56d3b64226712503c81d40c9054828013208804001c80d406802c00ec060020,7,0x5714aae89260c540a5847b8a4b⟩,
⟨5874,0x6f5f69db2103c81c40d006102c0140082030,5,0x86f105c5724ade0a73⟩,
⟨5875,0xd3767402800d8064828013208604000ec070030,22,0xb01961511823fd42fd060d11d418cc315100020023ffc3508a4b273845dc7fc0ddc2d845b0cb6289ba⟩,
⟨5876,0x67401b00a004c81e40e206803081600a003b,31,0x20b843795b92b8a5578aae96f3133837cc5398a4b22ee3fe06ee16c22d865b141378d332db85b60b698df2198c5b985710b2b1a76086c6580caf⟩,
⟨743,0x37afa6ece804001f20ea06c03241520a004c821810005001d80c003a011,23,0x17e846082e724fc266c47516f30c545584189100020023ffc3508a4b22944e708bb8ff81bb85b08b6196c5⟩,
⟨5877,0x6f5b753b4ed9169b81f20ea07403841b00a9050026411608804301c40de036,37,0x13882904372468396b319fc5a8489008e9152837447bc8f6a21e25890b150f6c1eb63d90940927e11d437cca7716d82da637c880010011ffe292c8a513a1273845dc7fc0d53⟩,
⟨5878,0x67402e00a9050026411007103401840b0050,66,0x7ad8b43091a508c22e0dc516ba1b246770cf010705bb8aad8909115018a848016f51a9c210841716e32dbc3fa4801929613740b9c9d08da32de80f8043905be22944e708ab949d14161a84a770d7f1be61df01378d332db85b60b698df22dcc2b885958d3b14e6292c8bb8ff81bb85b08b6196c5043632c06578cc6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1916,0x33a00a9050026411007103401840b0050,63,0x49547bc90f1295c58a87ad8f8f250249f89f288ea16ba18a8b7895602a2254a0add95ba2b6e5bd89d08da32de821c82df1157293a282c3be0d7f2dbc53b880010011ffe1a845398a4b22944e708bb8ff81bb85b08b6196c504de5b9894b0d332db82b88595821b2db05b4c6f90d3b196033186f98caf⟩,
⟨2571,0x6c8b58f9d00700360140099045822010006102d8140070030,25,0x15602b4418cc33586080c3417e87fb16132c023db099408f7293a1a842eb8a4b18ae17802df16c522944e708bb8ff8⟩,
⟨5878,0x1bd7d37022c10006f02e01400740380180074022009,15,0xdb83dc01e81016000431980a32ac254b4a8986a10bae292c8bb8ff8⟩,
⟨5879,0x1bd6dd4ed3b643ac8d4d83841920c105481c40da02d,17,0x16b0243e4de49db122d2976508c9d1137f19c82d746e287e80fca1fb094b0d4e⟩,
⟨5880,0x19d00b802a414009904401e40e20680308140074009,65,0x166114ae2e5ca941434279e4f9caae0dc9173c33f83198813101c204040587b82dee5bd86a98842105c5b8c6f996e12dbc3fa435085d707c021c8a770c00183017802df114a2738282c616899c18821df01378d332db833185398a4b22ee3fe06ee16c22d865b14b730ae21656086c69d8cb02db05b4c6f90caf⟩,
⟨1605,0x6d3b645b21d4de9bb3a017107403841b00c9050026412008b04402000c205b02b01500a0030,39,0x4f48a2494ae276a4ed87cc0f952ca44f94b020b5d0c8a5bc452b95602a2254a0add95ba2b6e5b84b6f14ee2db05b0c80010011ffe3fa435085d70b7c5b148a5139c149645dc7fc0c57⟩,
⟨2647,0x67401520a004c82200f207103401840a0009,62,0x5a194231eb62d746e2848d2de226e022815102ba254a0aaf155c2ac215e8b798d4e2df021083228a0b0bc030606000c2d13385b8cb6f06a114e609bc94b0d332db837cc43914ee2dcc2b885958d3b19605b60b698df2043633182eb85be18821df08a5139c149645dc7fc0ddc2d845b0cb628caf⟩,
⟨5878,0xce805c01520a004c82200e20680308140074009,45,0x9002dec22285e00842105c5b8cb6f0a73149609bc69996dc0b7c0f80439114a273852746198d301b46295ca7716e6188235fc5710b2b04365b60b698df21a7632c06f98cc622ee3fe06ee16c22d865b14657877c⟩,
⟨5869,0x67401520a004c82200e20680308140074009,57,0x37a2dde1ee01b701ef03d00004b7680a32ac05444a9415bb2b7456dcadb15bc2dec5b8c5398a4b04de34ccb6e05be07c021c88a50c332742527469814ee2dcc31043be0d7f2db05b4c6f90cc6273845dc7fc0ddc2d845b0cb628da314ae2b88595821b1a7632c06f98caf⟩,
⟨5870,0xce805c01f20a9050026411007103401840a003b,64,0x16863d6ca11848d1b8a11905ae86c919dc33c041c16ee2aba556c31508a812003538b7a8842105c5b8cb6f0fe920061a8494b05d705ce0f8043905be22944e84a4e8d3029dc31043be0d7f1be64e701378d332db85b60b698df22dcc2b885958d3b14e6292c8bb8ff81bb85b08b6196c5043632c06578cc6⟩,
⟨2647,0x33a00a9050026411007103401840a0009,63,0x17e8460837224fc07a00f6099b11d40004b79862a01465580a94152e2b7656dcadb16ee2dda4e8461a8c33293a34c06d18a5707c021c82df0c410ef837cc6bf94ee200040047ff86a114e6292c8a5139c22ee3fe06ee16c22d865b141378d332db85b60b698df2198c5b985710b2b1a76086c6580caf⟩,
⟨3376,0xdeb81b0078030016809003a011,2,0x19a834f⟩,
⟨5869,0x6f5f69db21d646a6f4dd9760b803e41c20d806482a412008b04401c40d206102800e806001d,31,0x5984b27905a1f304f3c5cf080e0f7034c06a9884f19d01b2067214ae1f1e4f945ae96f12a5a544c7f490032d7a29cc94b05d7149645dc7fc03e0⟩,
⟨1579,0x6f5b3a0140054828013208803881bc0d2061,52,0xc5658608f6134a0bf453103040dc90c6620544800cfe2dea340cb718fe90d4229cc13792961a665b702eb85be22b0452852593a1293a0a58a7716e61afe37cc9ce11771ff03770b6116c32d8a3448b6c16d31be42b88595821b1a7632c06578cc6⟩,
⟨2096,0xce805c02800a9050026411007103481840a003a,74,0xa95032306f8176c1a8038c16ba17e89db0ff51060121c90e96002c30581831996a22d425a98b77922d29744d2037887b819c83378b7b8ce81a9c213c31596e30d4229cc94b05d714960f809d096ed293a0a586bf887229dc16f88a5139c22ee3fe08ac0d1204de3770b6116c32d8a34ccb6e16d8198c5b78b730ae2165634ec10d8cb02da637c86f98caf⟩,
⟨2096,0x67402e00a9050026411007103481840a003a,63,0x5984b27905a1f304f3c5cf080e0f70354c5e0884f19d03390a570f8f27ca2d74b7895102a505578aae08302dbc3fa480196bd14e609bc94b0d332db8527414b0d7f1be6175c2df0a4b07c021c88ac0d1222944e708bb8ff81bb85b08a7716e615c42cac69d8cb02db05b4c6f9021b195e3318b6196c5⟩,
⟨2096,0x33a00a9050026411007103481840a003a,50,0xb780ce819c83e3c9f28b5d2de25580a8895282b7656e8adb88302dbc29cc525826f252c34ccb6e05be10e445608a513a1293a0a58a7716e61afe37cc9ce11771ff03770b6116c32d8a3448b6c16d31be42b88595821b1a7632c06578cc6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1579,0x67402e0140054828013208803881a40c2050,73,0x1377290037145ba8b5d203a597094196a21a1a374487a10f819c83378b12162a1eb633a06a70f6c250249f842788ea0c5618a8b7196de200040047ff8fe820061a8494b02e710600f8043905be229445609d0949d052c53b86bf8df3273834481378d332db85b60b698df22dcc2b885958d3b14e6292c8bb8ff81bb85b08b6196c5043632c06578cc6⟩,
⟨743,0x33a0170054828013208803881840a0009,70,0x24f81ef03d8000402c045c121222a04b889002dea213c6740cea0d9033907c793e516ba5bc4a8815282a9c5578aae155b0c565b8cb6f06a1252c175c173883007c021c82df114a22b04e84a4e829629dc35fc6f9939c1a24295c1378d332db85b60b698df22dcc2b885958d3b14e6292c8bb8ff81bb85b08b6196c5043632c06578cc6⟩,
⟨743,0x19d0054828013208803881840a0009,63,0x23a47bc90f1295c58a87ad8f8f250249f89f288ea16ba18a8b7895602a2254a0add95ba2b6e0b9c41813a1293a21c82df029622b0344852b8d7f2dbc53b880010011ffe1a845398a4b22944e708bb8ff81bb85b08b6196c504de5b9894b0d332db82b88595821b2db05b4c6f90d3b196033186f98caf⟩,
⟨2281,0x1baad90eb1f3a00e006482a4140099045822010006a03081640a0030,15,0x30b45058da312000a5847b949d198c35fca7716e6149645dc7fc0c41⟩,
⟨2647,0x6ea769db21d646a6f2ec0e1064830415209003881b40a0030016808003a008,5,0x1513045e5bdc1a783e0⟩,
⟨1605,0x67401520a004c82200f207103401840a003a,52,0x2abe18cca88880b04701ee052b8842105c191460c0c00185a2670b7196de0d424a5817385d70b7c0f804390c4122944e70a7708e90ef809bc69996dc198c5b985398a4b22ee3fe06ee16c22d865b145710b2b043634ec65816d82da637c86f98caf⟩,
⟨615,0x67402e00a9050026411007103401840a003a,42,0x133956111142f00421082e2dc65b7817385be10e431048a5139c29dc23a43be026f1a665b7066316e614e6292c8bb8ff81bb85b08b6196c52db05b4c6f90da30c8a2b88595821b1a7632c06f98caf⟩,
⟨615,0x33a00a9050026411007103401840a003a,47,0x1ee00fa034f000208a011880a32a2254a0add15b704ce1a8417385be07c021c8620914a273853b861908e904de34ccb6e0cc62dcc29cc52591771ff03770b6116c32d8a2b88595821b1a7632c0b6c16d31be437cc657877c⟩,
⟨1605,0x33a0170054828013208803881a00c2050,60,0x1686508c7ad8b5d1b8a1234b7889b808a05440ae895282abc5570ab0857a2de630b44ce0da31a9c5bb842116e32dbc1a8443914ee0bae16f8620914a273830c8474826f1a665b7066316e614e6292c8bb8ff81bb85b08b6196c515c42cac10d8d3b19605b60b698df21be632bc3be0267⟩,
⟨615,0x19d0054828013208803881a00c2050,59,0x230493f13a10bf4368c0f9899c11d40004b79862a0462028cab015112a5056ecadd15b70c8a099c61908e907c021c82df0c410ef837cca77100020023ffc3508a73149645289ce11771ff03770b6116c32d8a09bc69996dc2db05b4c6f90cc62dcc2b885958d3b043632c065782e7⟩,
⟨1605,0x6d3b643ac8d4de7402820f907083601920a9048022c11006102800c003a008,32,0x2cc2593c5c98f98279e478ca570b9e0bf43e3c0fa81f327ca00045ae80722de208a011895102a505578aae0fe920061a848bb8ff8252c0f80b6196c5⟩,
⟨615,0xce802a414009904401c40c2050,57,0x103e601c82fd022804622304a88927e2b7423a8315862a0c8a4e841f0149d10e416f814b11581060344813382e71be635fcb6f14ee200040047ff86a114e6292c8a5139c22ee3fe06ee16c22d865b141378d332db85b60b698df2198c5b985710b2b1a76086c6580caf⟩,
⟨560,0xdd56d3b643a6ed36e5d81b20c904c822c1000680308140060029,28,0x3f20a3c0008230056002f81f015102a881ddcae308f7132a527462b8da322ae45508ac16d82da60c48b7306a10ef2292c8bb8ff8⟩,
⟨662,0x19d0070028013208803c81c40c2050,43,0x44442fd0f640b98205848e8c2d1afe16f88a5139c14161de411807ac0e50099c6f9826f1a665b706630a7314965b985710b2b043634ec65816d82da637c847b9328293a45dc7fc0ddc2d845b0cb628caf⟩,
⟨743,0x4580a4022009,3,0x40f50056⟩,
⟨1579,0xdeb6ea73a014007c83a01c00d8050026411608003880f0060029,15,0x4d10a380dc92d4c189031888540d42292c9ce08f7265052748bb8ff8⟩,
⟨662,0xce8038014009904401c40c2050,51,0x838000828f017c550caae862b05ce50086d1829605d00f803bb88f7293a0c48b7186a10ef2175c2df02300f581ca0133826f2dcc29cc69996dc2db05b4c6630ae2165634ec10d8cb01be437cc8a5139c149645dc7fc0ddc2d845b0cb628caf⟩,
⟨1605,0x19d0050026411007903881840b0050,36,0x177e5bd0b7916e31afe16f811807ac0e50099c13796e614e6292c69996dc2db05b4c6630ae2165634ec10d8cb01be437cc8a5139c22ee3fe06ee16c22d865b146578296⟩,
⟨1911,0xd916b1f4dc0e106d03601920a004c8244116088,14,0xb018f6c2bf023a879d0960217c40008008fff22944e708bb8ff8⟩,
⟨1916,0x65d8120068028010406002d014808003a008,7,0x5444aa2822f050c0d3c35e83e0⟩,
⟨568,0x17003c81c40d0061028010406002f0148080022008,7,0x550c147950f0dca08e04170779⟩,
⟨2070,0x4581e40e206803081700a003001780a403a011,15,0x834000828f0146550ca9415b82b6e08e03508779149645dc7fc02e7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1605,0xce8028013208803c81c40c2050,54,0x242028608a0550ca94155d2ab815e8b7987b8102c1df017383e00eee315c6168c330c8a1a843bc85d70b7c08c03d6072804ce09bcb730a731a665b70b6c16d3198c2b885958d3b043632c06f90df322944e7052591771ff03770b6116c32d8a32bc6628296⟩,
⟨2096,0x1f20e807083601920a004c8244116088,13,0x10f826ae4210b5196032bf03ce885f114a27424e708bb8ff8⟩,
⟨2132,0x1ba9da76c87591a9bd3703e41c20d806482e014008b03881840a003a01800b0052011,17,0x20d00020a3c05f15432b702f003dc077905d0292c8bb8ff80d421eb018902e7⟩,
⟨560,0x674014009904401c40c2050,53,0x1f9000208c414780be2a20550caaf155d2de621503be02e707c020c0a010da30c8a0a582df02300f581de439402672dc637ccb6f06a114e6292c8a5139c22ee3fe06ee16c22d865b141378d332db85b60b698df2198c5b985710b2b1a76086c6580caf⟩,
⟨615,0x6d3b643a6e0b8022c0f2071030814007c03a01800a4022008,14,0x66f026d0fd01af43ef87b8047021083508a73149645dc7fc07ac⟩,
⟨662,0x1b4ed90883410007901b80c0052008,4,0x19bc0a5c3a91543⟩,
⟨1605,0x1b4ed90e9b811607903881840a003701800a4022008,16,0x6c41ee01140238108418a8a8795b82aba0a583508a73149645dc7fc07ac⟩,
⟨2096,0x1bd6dd4ed3b6439d007c83a01c00d8054028013209004582000e206802800e006001c,37,0x8491b9218e86e293aa0c1047ec2df85fa12ca41ec7fb10cb2c5c580cb0990ea2c20583cb0685c409c215586b216c520003ffc7f406a1149645289ce08f7265052748bb8ff8⟩,
⟨2162,0xa0822c0d005001800a4022008,14,0x81f9046202f814795102a865578aae86a10ef2292c8bb8ff8⟩,
⟨1579,0x67401c00a004c81c40c2050,45,0x5d7106018aca010da30c8a23dca4e96e314e63ec43bc82e8149645dc7fc06a1062421c83d60df30e503ec01f00fa505c408c01378d332db85b60b698df2198c5b985710b2b1a76086c6580ddc2d845b0cb628caf⟩,
⟨2096,0x1bd6dd4e6881c20b8058028013409404600fc03e01c,8,0x274637242df86121414292c9ce1177⟩,
⟨615,0x369db21d37022c0f2071030814007c03a01800a4022008,14,0x14315430d8c56e031982670d4229cc3bc8a4b22ee3fe043907ac⟩,
⟨2096,0x1bd6dd4e7401e00e105b82a0140099048022c07e01c,20,0x106017e883d8ff52c5c584c87516102c1a171027085562d8a40007ff8fe822944e708bb8ff8⟩,
⟨615,0x674014009903c81c40c2050,54,0x40b0c330f702efc3be083004ce23a83228d642dc635fc80010011ffe0ba035083122de621c83d60df307c03e941710fb10ef21ca07d8023004de34ccb6e16d82da637c866316e615c42cac69d8a73149645dc7fc0ddc2d845b0cb62821b196032bc662862b⟩,
⟨560,0x33a00a004c81c40c2050,50,0x14315430d7a56e042a0bc01b46099c31596f310e40ba03d607790e500f807d88fb01f4a0b88118026f229429cc9ce0a4b22ee1a847fc0ddc2d845b0cb6283122dc637ccb6f16e61a665b705710b2b04365b60b698df21a7632c06578cc6⟩,
⟨615,0x369db21d3767472ee1c00d4032414009904401c4080031,10,0x94b074410b41d7c8a509d226e4291c52596c9⟩,
⟨615,0x6d3b4dd9d107903a81920a004c82180e2031,27,0x455ca4e8dd01ed24a588a209d20e880f7c42e87630852099c44608981be65b10b6316c92d843770b1496411bb458046eb1007⟩,
⟨623,0x66eb2ee24b11406601e40d805c0280132088,8,0x22244670a2610ea21d83d6c7b21486⟩,
⟨1579,0x6d3b645ac7d3767440f207103401840b405001d00c0052008,2,0x14a0cac⟩,
⟨1605,0x3645ac70fc03fc1f20e806d03601820b8,2,0x9a913aa⟩,
⟨2070,0x1a6ece8e5dc22009b02800e806002000f806c022008,4,0xf740e3011a0231⟩,
⟨2096,0xdd484441fc08003901c40d406802800e806000a,8,0x5fc210842215ba1b925444a869513⟩,
⟨564,0xd3767472ee11004d8140074030010006c022008,11,0x3901f40ae01ee840b0234045008c4b648312⟩,
⟨2070,0x14009903881840a0040,57,0xcae1b9220c0a8982340c8a50086d1862b0f581ca034f83df1f603e94171026f22a84528a4309d218b045dc2b58a4714960c48b6216c62d925b8c6f98d7f1bb25b086ee16a51bb458046eb100704ce08c069996dc29dc5b985710b2b1a765b60b698df2043632c06578cc6⟩,
⟨2132,0x369db21d3767444ce24a0ff06a03300ff07703781b60c90548280132088,11,0x4db89c4874726263da494b07b122944cd4994139c⟩,
⟨2138,0x3e01b20a004c82200e20680308140074009,69,0x7c70c661af436306a403de00000a6072810a8372417f0d5318ea210841706682ac056e4aa20680123a5720ae315c3265023dc4ca949d18ae5bc88ab915418825b2418916e31afe5b086ee16292d6e3768b008dd6200e099c1180d332db853b8b7316d82da637c86630a73273829584ce0da315c42cac10d8d3b196037cc6578816⟩,
⟨2186,0x6f5c1f00d8054828013208803881a00c2050,51,0x3db862b8b3c132a1c3438595c92b785b48b6f0ddb14e626706d1846f21d4099ca7716e6091a5b086ee0f640f623de8b148dda252c34ccb6e0ae21656086cb6c16d31be434ec6630df321e23d6c8a5139c14ac2058b008dd6200e08c06580caf⟩,
⟨1803,0xdeb6ea769db21d646a6f4dd9d10e405c01c20d806483041620a904401c40d00610280104074030,16,0x19fc4f3c4080f970f742d745cf16f70e1a1c2c421082e2da429cc3d89296⟩,
⟨1805,0x6d3b645ac7cdd668c45017106a026412e08003c81a00c203c01c008003a014,11,0x44482fc144c08aa315c4ca95c52a5056e0adb94ee⟩,
⟨1803,0x3e01b00a9050026411007103401840a003a,53,0x70b11143de894b16e32dbc58a46ed164f21e211bc13394ee0e1a17402eb85c221d45b18876048d1eb645289ce0a561ec858046eb099c1b4637cc53988162d865b086ee0dd9200e08c069996dc198c5b985710b2b043634ecb648cb02db05b4c6f90caf⟩,
⟨2186,0x1bd7da76c8b58fa6ece882000f206f03681a00c204101d00c003a014,12,0x6c41ee8192080b132a18ccae495612a5a26702eb85d0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2241,0x1f00da06c028013208803881a00c2050,55,0x54b8249955b0aea18206168c35103217e022b111211e251307b60dd92d8629cc6d18df309b243b023782671a665b70a7716e615c42cac69d96d82da637c810d8cc6091a3d902e805c221d43d6c8a5139c14ac58046eb16c21bb8401c1180caf2d8c5b246580816⟩,
⟨688,0x1f00a004c82200e20680308140074009,77,0x11ff290242f89c483df266a52089d182b01b92551017f08f12b8c570c22b0995185a315c460888a0e501c2c6a98842105c1c342e805d708de170887510ec091a3d6c7b2085a06245b10b6316c92dc635fc6ec96b71bb45804b3e8dd62d865b086ee100704ce08c069996dc29dc5b98b6c16d31be43318539899c1b462b88595821b1a7632c06f98caf22944e7052b0816⟩,
⟨660,0x1f00d9050026411007103401840a003a,60,0x1b92215017f0d5318ea210841706682b721a0048e87442b8c570c99408f705282654a4e8c572de4455c8aa0c412d920c48b718d7f2d843770b1496b71bb458046eb100704ce08c069996dc29dc5b98b6c16d31be43318539939c14ac26706d18ae21656086c69d8cb01be632bc40b02b0⟩,
⟨660,0xf8050026411007103401840a003a,25,0x62b18ae1ca0460870b05280ac06d18df304ce08c069996dc29dc5b985710b2b1a765b60b698df2043632c06578cc6⟩,
⟨688,0x6eab58f9bacbb88c04501f80fb06601f20ea0648280132088,21,0x96611ee4c90a4e946727544e849ab0f7228de4d5c87c139c1eb63d90137940222b0452ca7716e6⟩,
⟨1579,0x369db22d36e6eb2ee24a0cc036419209904402000f20680308104076030,17,0x6332ac01a0048495c8265023dc4ca949d18ae455c8aa16d82da64e704ce09ba⟩,
⟨660,0x28013208803881a00c2050,59,0x18342fc06332222558047895c808ac17404ca8c2d0b84315c875048d11823d6c7b2062b13740a50b6316c304ce34ccb6e14ee2dcc29cc4ce0da31be645289ce0a56056058046eb169f2d4a3768b610ddc1bb63764803823015c42cac69d821b2d9232c0b6c16d31be432bc6630816⟩,
⟨660,0x14009904401c40c2050,25,0xd1205280ac066316d82da637c8b648ae21656086c69d8dd91bb65b086ee16a52d3e3768b008dd6200e08c06580caf⟩,
⟨568,0x34dd9d110601e40e2068030814008203a01800a4022008,9,0x3620f7408a011c08422a1e56e05398400⟩,
⟨1110,0x6d3b64212803c81a00820300148044014008,7,0x83c66f0000051e0a5c05f0779⟩,
⟨568,0xda76c8b643ac7d3767472ee07903881840a004101800a4022008,35,0x2cb01b283a70aca162c4df8c35186418c8319886f132a27484dd0842105c08a011895c6047056e0aae95112ae85510aa195452a821158b64831214e610003bc87ac⟩,
⟨657,0xd37674422207103401840a004101d00c0052008,7,0x20b814895ba2a865444a878779⟩,
⟨1579,0x69bb3a397712584400a003a0180080022008,3,0x8d08bb856b⟩,
⟨1803,0xd3767442e007103401840a004101d00c001e00d,6,0x3dd0362073e21084170a73⟩,
⟨1803,0xd3767440e2068030814008203a01800a4022008,13,0x1f900000a3c05f15432b701c2c114023105220c482000779⟩,
⟨1805,0x125038010006803080ec0700300148044014008,9,0x28f2a860838000155d11ee02f020c149d⟩,
⟨560,0xa004c81c40c2050,63,0x18e842489091b9223c46e294c4268253dca57135726904d289d0870d2738274838594022296368c11c02e80f581de4200072807be3ec47d80fa505c40a50539881604ce5a94b610ddb1bb43770803823006245b10b6316c92dc637cca7716e61a665b705710b2b04365b60b698df21a7632c06578cc6⟩,
⟨568,0xda76c8b4dd97606803341920a004c821809c010,29,0x13cf295c2e5880e877722ae5970b30949d2bee57d88bb88f71e74400c7f48fe81ff025807d28ddc07c05b086f996d8173c5b78b698df2⟩,
⟨660,0x6c8b4dda6dcbb88a03300c90500264110040,12,0x4de45508a51486148e292cb6494ee2db05b4cb6296c3⟩,
⟨1612,0x4960a004c81c40d0061,51,0x4518137864c22a81a1054e14861988099ca770da305605a7cb528dda1bb637cc14a0fa507be3770b6216c62d9258046eb0dd9200e5b14b61823816ba2d98b6f0ba508822f741180d332db85b60b698cc62dcc2b885958d3b043632c06f90caf⟩,
⟨1664,0x337597712506601320880308144082021,5,0x1328293a1a00348939c⟩,
⟨1805,0x6d3b6422670d406601920c10548280132091,5,0x10ab1ed24a587d2914a⟩,
⟨2070,0x36414009903881a00c2009,70,0x3e386330d7a1b1835201ef00000530394070d2ac05510ae415c611ee2654a4e8c5722ae45501890bcf04ce53b8b14899c1b460ac0b4f96a51bb4376c6f9939c0d00193014a0dd91f4a0f7c6ee16c42d8c58046eb10072d8a5b0c11c0b5d16cc5b785d2844117ba34ccb6e16d82da637c866316e615c42cac69d821b195e08c0b648cb0⟩,
⟨2132,0xdd56d3b643a6ecbb88a03300f807903681b00b805002641100800340160082030,15,0x5580ae40819124c4448478944c1ed65b24b6296c31ec843b08750f5b⟩,
⟨2070,0x14009903881a00c2009,71,0xcb015d1528262657108ff8995284250c862b88541790175c23785c221d412347ad8f64102c2f3c5cf026729dc59f44ce0da305605a7cb528dda1bb637cc8a5139c0d00193014a0dd91f4a0f7c6ee16c42d8c58046eb10072d8a5b0c11c0b5d16cc5b785d2844117ba34ccb6e16d82da637c866316e615c42cac69d821b195e08c0b648cb0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1805,0x1b20a004c81c40d0061,64,0x8380a6028f2a881ca0ae3070d11ee2654a4e8c5722ae45501890bcf04ce53b8b14899c0528368c15816011bac3e941ef8ddc2d885b18b4f96a51bb4376c6ec90072d8a5b0c11c0b5d16cc5b785d2844117ba08c069996dc2dcc5b24b6c16d31be433185710b2b043634ec6580df3195e4e703260816⟩,
⟨615,0xa004c81c40d0061,73,0x36c06583d08a9413132b8847fc4ca94212864315c42a0bc80bae11bc2e110ea091a3d6c7b2070d0d0045289ce064c179e2e7813394ee2bec59f44ce02941b460ac0b008dd61f4a0f7c6ee16c42d8c5a7cb528dda1bb6376480396c52d8608e05ae8b662dbc2e942208bdd046034ccb6e16e62d925b60b698df2198c2b88595821b1a7632c06f98caf⟩,
⟨539,0x5002640e2061,40,0x1a24099c1580fa52c025a7cb5283df1bb637646eb0dda1bb8401cb6296c304702d745d28b6608822f741180d332dbc5b70b730ae21656086cb6216c61a765b2465816d82da637c86578cc6⟩,
⟨560,0xda76b1f4dd9d006402640e20680308140080005,26,0x3e1841c083e04a4ab7804f056229205860af2227c31645150a4b0d460c48b6c96de2dc8351cb6d83e02d865b14848021b⟩,
⟨615,0x3757b4ed90e7404960c803881a00c20500208080022005,34,0x6e50db9140a2d805a10ba1104a2bc86e300c50236027c2f305ae11ee0e5841708170c8e020cade15612a5a544cb7616d92dbc5b90b628a73085215ac4e98a9c⟩,
⟨739,0x1b4ed63e9b33a024b0a083e413208804381c40d00610280104014009,44,0x265038cc5a116a6135a0b8c0338ba105fc020c4128822108420b8a8815b92b945578aae155b2ac21a8c6c20d4708520f80b6196c513a631648a591622dc85220956874602c829cc848021b2db6015002d8010⟩,
⟨812,0xcc03a01b00be05c02dc1520a604c822010e036,7,0x2380b1890f22c4a3d687188ec3⟩,
⟨1135,0xd36674049614007403601700a905082641100870400184082030,10,0x46c832c1d8623d84ff88171062191c3518a9c⟩,
⟨739,0x369dac7ce8092c190099044021c0e2068030814008200a,29,0x3e2a200b8caaf046f255a45888a5874602c8192c579016d04ce3164a4406a32db25b78b7216db002029cc21483e02d865b14848021b⟩,
⟨739,0xda76b1f4dd9d0064026411008703881a00c2050,51,0x3c4c7bd874615e40264062831b08aa5440a9416ec18825578aae1561011202f841000e000ca01c82eb89000b8817e899408f7226644e45488a8d293a4e70171842914e608c000806a306245b64b6f16e41a8e5b6c8a003e02d865b14848021b⟩,
⟨739,0x6d3b58fa6ece8032013208803881a00c2050,31,0x557ca88882005de24002fd08f7226644e42148a73293a4e7052591771ff02bc86ee0df205c60f80b6116c322804240b62821b06245b64b6f16e4⟩,
⟨1611,0xd37674449609e04e01c4062011,3,0x1f2c20e0426⟩,
⟨1612,0x1a6e125827813803b,2,0x3e587de⟩,
⟨1664,0x1b7cd916b1f4dd9d1cbb092c12008003881a00c204901d00c0040005,2,0x920128⟩,
⟨1805,0x69bb3a39760880278138090030814009203a0180080022005,9,0x7ba015401cc2fc022f018a5b241588312⟩,
⟨2070,0x369dac70a401a00c205a0280124010005,3,0x13c58616e4⟩,
⟨2082,0xda76b1f4dd9d104c81c40d00610280124080005,23,0x16a82f10586102c55bca87870d0c98192c8ce02b1226644e484703e322ee15ac5238a4b0d46086cb648312⟩,
⟨1995,0xd3767444960a104c81c4082031,6,0x3e5908c211a21743ed0874⟩,
⟨2085,0xdebed3b58fa6ece8892c0e2068030814009204101d00c0040005,19,0x33783f40ad60f7406544058b0c105620b833506472b78568cab995612dc85b6c5398a9c⟩,
⟨2132,0x1b4ed63e9bb3a214006001e40e2068030816809204101d00c004001b,10,0x2b615210bf6175cae1899c0c862940b720a73⟩,
⟨2138,0x8240d803c01800b4012005,3,0xcc002d8054⟩,
⟨2186,0x6d3b58fa6ece8892c132091044021c0e206803081680a0049,63,0x14042d07ec2b6e1ee842489e3101437146e4937b263a4d10a3e08e011c45ab8b1896262c4a3e08856119a232c458819608d91a5c368c42a0f131d8623c48a2062e1062191c3a2012602b82c3066316e429e835c06c20d472db629cc2b5917719882a70b7608250c98423084687cb10440040351821b⟩,
⟨2186,0x369dac7d376744496099048822010e07103401840a0049,8,0xb5017882c3088a04365b242b59177⟩,
⟨348,0x1b4ed63e9bb3a224b04c822010e07103401840a0049,41,0x1162290c0cb034008d92db834b86d196ec1e263b0c42a082511e2162c8a2062e1062191c3a2012602b82c30094088a0f962a70662056b198c1a8c10d96c92dc83610a7a0d472db629cc4110010⟩,
⟨1664,0x37afb4ed6381a00c205002480f8076032010007c03a005,7,0x15040b032008b055cca9680e0⟩,
⟨2070,0x6c8b58e11d07002000c205a02c0140082037010007c03a01a,8,0xbba2f9833385592b3c54b8a941527⟩,
⟨368,0x1b4ed63e9bb3a2099044021c0e20680308140092031,51,0x1564a970be62ada177403f04500640205862a0c411ef6368cb7606800ae803802fc0f130b845b0c458074407c021743b1886410d005c021486a32d8c5b24b7096e42db629cc5468a91104400408471139226623dc994149d227a4e7010d815c⟩,
⟨202,0x1b22d63e6e81c009e04e02400e2068030816809204101b80c0040005,10,0xb7616dc019404901f0062a103204985860a73⟩,
⟨292,0xdebe9bb3a209e04e0240100061028012408203a01b80c0040005,6,0x38683e010325584a8996c9⟩,
⟨292,0x369dac7d3767472ec099044021c0e2068030814009203a,33,0xf131ef61d1062a070b056205fc1f003122dc25b6c5468a9126500328b7216c92dd804900b808f7293a44f48999139211c4e700ae0a7310440040351821b⟩,
⟨383,0xcdd65dc13c09c04001840b604101b80c0040005,10,0x22a952801c0175caae05f80b842064b6196c6⟩,
⟨292,0xda76b1f4dd9d104c822010e07103401840a0049,22,0x3150124024a05fc60d00ca02e023dca4e91332272423889e939c02b829cc41100100d46086cb6496e4⟩,
⟨348,0x69bb3a39770cd0284132040,9,0x1178226644e4a43137222ee291c52596c9⟩,
⟨368,0x1b22d63e9bb3a3949125866813207103401840a0049,35,0x193c41582a82b7455bcab195672a22543ca87150d2b4018ac1f902b107be4220586148613a431609b907cb198845dc2b586a306245b10b6316c914e60570b61021b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨292,0x369dac7d37032013208803881a00c2050,48,0xe881920178029a2a865bb0aaf155d2ac220644800429056223dc1ef949d226644e4847113d22944e700b80a7302b85828b5296c21bb637646ed0ddc02482bc880396cc05c6351cb6d86a304360c48b6216c62d925b64b6f16e4⟩,
⟨739,0xd36092c1c009004001c80e20680308124060020,17,0xbe0160a2c0809395a02b7455bcab495102a225434094812a18b25b306a30012⟩,
⟨739,0x6a6819009903901c40d0061,24,0x2abe2080a88890002dc23dc899949d27380b8c21483e02d8629cc8a010902d8a28a800916cc15e85b4c351821b⟩,
⟨560,0x369da6ece8032013207103401840a0040,11,0x3fe000891770460292cb6c02e31b085b08b6196c5⟩,
⟨615,0x6d3b3a024b064026411207103401840a0041,26,0x3a3016415e405b41338e59002237707fc11770d465b64b6f16e42db65b601718d842d8429cc21483e02d865b14848021b⟩,
⟨560,0x1b4ed37674019009903881a00c2050,33,0x203e601c8118822f2a20557841009000b8817e847b9133227252749ce0267085229cc11803e02d845b0c8a010902d8a1a8c10d82e202485b601718d84⟩,
⟨615,0x6d3b58fa6ece882640e20680308140092040,11,0x5b088ce0011226644e44110a471496086cb649007⟩,
⟨1010,0x66e84960a104c8244114089,6,0xb610ddc2338394c846108d⟩,
⟨80,0xda76b1f4dd9d112582400e206803081400920410180080010005,22,0x2f48a000b08202c2c58668105c18b832395582b400140093029a161804a0b7216db14e615ac6620a9c⟩,
⟨80,0xda76b1f4dd9d1125826411207103401840a0049,15,0x58280b80dd90022004002803f20f961a8c10d96c92dc80b888038267⟩,
⟨294,0x69bb3a209904481c4082031,6,0x72c87441bb81d8c4461007⟩,
⟨202,0x3645ac7d3767441c009e04e026412008904381c40d00610280124082037,16,0xe1618a81f0012502fe30683a200ca1cb20040351821b2d920b885398126⟩,
⟨80,0xda769b819009903881a00c2050,44,0xc900a68b76155e2ac2375040c95e42d4a5b086ed8dd61bb43770065012611ee52748999139211c44f48a5139c00a029cc1338af2200e5b3011802e202481a8c10d96c92db25b78b720d472db65b601718d84⟩,
⟨202,0x35380c804c81c40c2051,9,0x3e02d864240b6296cc15e4110457e021b⟩,
⟨103,0x69b33a024b07402a413207103501840a001c,41,0x5ba17fe1f9433583390f760e5c033805b00a802a8043003e2b425440aca155f2abc55702378c41014e16b83519140002429cc21483e02d865b1484811441cb237c82b589d318b22a70515021b⟩,
⟨292,0xd916b1f4d99d012585001d00a90508264100078030814006001d,40,0x2a1455600de85e91750306c5f305dd073c19a005180862b4654b4a8996ec1b464588620846f102e191c351914007c05b0cb6290902db6004c00911441cb237c8a4409d318b22a7051505ce⟩,
⟨296,0x6d3b58fa9bd36674049609903881a40c2050,63,0x7589ef8f14295c4a709e096a521b25814b0116011eb443b05fd94f716ba17746368dc522c4046c051809f1a2454a0b76155c2ac2049088b10650bf417380338c4918b252208bb8cc60d465b78b720d231ae036106a38d1900260048539842914540f80b6196c52120086c8a20e590e8c1eb0b6d8df2⟩,
⟨296,0xda76b1f3a00c804c81c40d2061,50,0x68912812dd83104b15156101123e0841000e01e2624002e205fa265023dc899913915222a34a4e939c025039642148a730e8c28a86f9001215e82bc859307ac1a8e5b6c66306a329e80328b6c96de2dc8348c8a003e02d865b14848021b⟩,
⟨296,0x6d3b3a00c804c81c40d2061,24,0x22664e700b701292a1a33306650429162a2c5c51500121a8c2bd0b6996d802500f80b6190902d8a1a8c10d8d84⟩,
⟨80,0x369da6e06402640e2061,12,0x2db62c98b6c0af22da65b30094005001945b64b6f16e4⟩,
⟨296,0xd1f01c4062011,3,0x1f0c20e041f⟩,
⟨368,0x68fb3a024b08802400c205002480c004000a,15,0x2a83e185ae00e6179811780c505620f800088ff822ee5b08b6196c5⟩,
⟨560,0x6df7593ac707f83f41b40b8054829814808803501840b4059,13,0xf7926a253ec6978da2185c3104b6f0d341ade3600a780cc6⟩,
⟨560,0x36fbac9d63e9b747d9d0125826411008003881a00c2048,56,0x1ef24d44a7d8d2f15ca36886130230245a45106e507070e8a341c68402c519ca33506e3022f0fd01fb01b107c3073e210842206a3291031646ee16ce2b785724043012800223fe08bb96c208820f80b6196c52120086ca8996ec2db85b7869a0d6f1b0053c06630d45⟩,
⟨615,0x353ba3ece8092c22010007f83e41b009d04c82401100780308140060020,47,0x531092494ab1d9248b47ad0f792c0c4d44b5096a61a5e34c43838745058a08bc9748073173e20043e1838e015416b887505e629103770b67008607c000447fc11772d845b0cb6296de1a6835bc6c014f02db233186a2914b⟩,
⟨666,0x1b7dd63ea774dba3ece8092c13208803881a00c2048,58,0xa3711081e3651247bc90ec21e23d68b0313512d425a986978d310e8a0b1488b1186045e17e803905ce0b88099c8a58dca15ca36886570cac1b9e08c03518441291037700088ff822ee5b08b6715132dd85b7009403e02d865b14848021b2dbc34d06b78d8029e05b646630d45⟩,
⟨666,0x358fa6ed36e74019009903881a00c2040,39,0xe703e1827300e601ec3a2822f1cb20b8814d0af202e0021809415472a265bb0b6e0d332d9c35140088ddc14903fe089f117714963318351831200a05b0822083e02d865b14848021b⟩,
⟨365,0x1ac7ce8092c1200710308124082020,22,0x2d703960bcc191c06280862ac2544cb76016d088229cc21483e00ad62a700088ff822ee5b08b6196c5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1010,0x358fa6ed36e7404960c804c81c40d0061,89,0x13df03ac4a703f912a90df41fa067294ab27825a9486c96052c0458047ad10ec17f853dc1710ae51b4426945af05dd18da371811786430c6a445808d80a3013e01c82eb85fa0b5c0e781cb03af1a6821084290647102e02186b796e505d056f0ab0952d2a263600a7816de2dd85b645788af202da004c0088ddc136831287fc0a9c26e631644e9948822ee15ac66306a306240140b61044114e610a414d03e02d865b14848021b⟩,
⟨666,0x1ac7d3769b73a00c804c81c40d0061,24,0x1a6620d857896dc2b725bb0aaf15611040240047b949d07e410a4539829a198c01408a003e02d865b14848021b⟩,
⟨1010,0x36fbb22d63e9b33a024b054828413208003c01840a0030,40,0x1eb45804876116225502fec6d10124189253b866311441cb2522062c8ec311ea5af840b8df20bba0298a9685ae072c191c54e0a2a2ac215ac04195132dd85b7035183e02d865b148480012⟩,
⟨1608,0x71037819c07e03a01b007801e006,7,0x5428aac01bd0bd22ebc683839f⟩,
⟨1010,0x36fbac7d3667404960a904c81c40de061,44,0x8de334466806481b480fc81cb033600a81b1432186470f76205c01f06401538274ca44056b198c35180098a732ac2451072c8df20fee0e7c04195132dd85b70351842908820f80b6196c521200048515021b⟩,
⟨666,0xd63e9bb3a00c804c81c40d0061,29,0x90011ee2080a4e83f20e8c20b817415bc2ac25bb0b6e042914e634cc5150d4605343318351831200a0450022083e02d865b14848021b⟩,
⟨1010,0xdbeec874d99d012585001e409903881a00c2049,37,0x14ad25444a902378c411b46049cad015ba2dd83964ab795692a205444a89899c134a1d18094812a0c8005903519140088235180090df214e610a451503e02d865b14848021b⟩,
⟨666,0x69bb3a00c804c81c40d0061,30,0x48008f7104052741f90125085229cc6998d821af6308051500121a8c0b8c57a16d32db00a6822083e02d86450084816c5198c1a8c10d8050⟩,
⟨739,0xd91e9bb3a224b0bc05802000fd07a03c81d80d9060829013208003b01c80d00610280120050020,19,0x3f383a396b226de4de46978ae518da30983338c41198c5b308038d44198845289bf8744⟩,
⟨1010,0x34dd9d107f83f41f20ec07503981ca0d806082e0110028,9,0x13710e8e4df47c5128326fe52ec3a213ab⟩,
⟨739,0x6eaf593a6ece8892c18209904001c40d0061,57,0xc26185c36901f902e3275648b46e507442976341c6840d0d058a0b886728cd4045e37183f400730fd81ee86a7039f0cd4210842215a32b7857248a500830e1a0044b6110072338193084704410c9644cc89c83e32d92544cb7606a304365b7869a0d6f29e036006630d44⟩,
⟨1615,0x6b274dd9d112584001fa0f907503a01b60c105c02a4110087,11,0x58a8b590e3c26f61d1c8cd119626de45dc9bf87b1⟩,
⟨1664,0x6b274dd9d112584001fe0fd07c83c01d40e006082a4138099044021c0f0048,35,0x4358876123d23404af4a12137d26f64dc48c5874724d45ab8b4516731df85a88b5313511a622bb43278d2f0f625b308bb914a2dbc34d06b794f01b0035109bf94f7⟩,
⟨60,0x1bd7d3767472ec09003881a00a003a01800a4040011,5,0x3c00ac0044b611007⟩,
⟨2070,0x69b819009903881a00c2040,46,0x3400e590e8800f06e50da21b8c32b86560cad1b9e0b8ca7816d915e41c340088ddc2d84192c326119c088244cc89c908e07c633105238a4b1ac81a8c10d96c9200e544cb7616dc1a6635100280cc62db05b4cb66029a⟩,
⟨2082,0x1b7dd6383e00f00710378184092041,6,0xa770da214a65724b7616dc⟩,
⟨2085,0x6c8b58e1700b005201c008003881bc0d406803201840b405002480c0040005,7,0x332cab40ad6024e06545860d7e⟩,
⟨2132,0x2e01600a4038010007103781a00c2058028012407e0360180080036005,9,0x155a0bd255b02c20a00024e19a02c5880b⟩,
⟨2186,0xcdd092c1d00d805f02dc1520a104c8244114036,11,0xcb046c8f131d863770b61119c1f4842308469146⟩,
⟨2085,0x6b1f4dc24b0b805802900f905f02dc1580a904c822810007103781a80d0064030814009203f01b00c0020005,26,0x46c832c1cb23b0c7890ddc25660f7c1f0088a25522c406208854104a3318b6216c62d9215ac33808f70d46086c6621146⟩,
⟨2132,0x66e84960a104c8228020004,12,0x211052189b9160a07be5b086ec801100205b10b631177⟩,
⟨2082,0x1b7dd63e9b84960b705602a413208a03c01c40d406803201840a004902080d8060010,17,0x825104455ccad1864715381a8c418956114e620b8ade16ec2db82150b64821b⟩,
⟨2085,0xdd589984960fd03881bc0ce04c,7,0x36e45a10b60174237285d78d07⟩,
⟨2082,0xd37092c19009903881a00c2050,49,0x2b10450208857916d919a820943a207791b8c18d432187e80fca0d883f607df0fde1ee84058842105c0c4880395132b78162c323856b11ee23c43170a9c14e65584b7616dc1a6635100280cc62db05b4cb6607cb102c1a8c10d829a⟩,
⟨2241,0x6c8f4db9ba12583c81d40da05f02dc1520a104c82280f0072035012006c010,13,0x8d9065839647898ec31bb80f7c4450d2f15ca5b10b631146⟩,
⟨2281,0xd6482000f206a03401840b4041,3,0x26704c996de⟩,
⟨2082,0x69b84960c804c81c40d0061,51,0x1ee83ef86e40c6a05043bc8744118223a46c016de233453b0b6c885417a203282208afc104419c047888f70b1620c431706470f962a7066211770ad61a8c10d96c9200e551cab095a32dd85b706998d4400a03318b6c16d32d980a685398816⟩,
⟨2560,0xd37032013207103401840a0031,75,0x2c2477c807e2c5458d8b030af22d645b649bd0be71b8c363809a05e318da36e8234055908a0158403d84550ae80c8007005f8002237702e116c311601d101ef83e010ba1d8c432086808521a8cb6216c62d92401ca9695342ae65bb0b6e0d331a88014066316d82da65b3014d114a15202a3c5468a91211c44e48999328120023dca4e913d2738086c4110816⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2560,0x69b819009903881a00c2050,53,0x150a013606f42d50baf0c10335031987e80fbe5b643dd0af2073e1c34041801300220f80b610842105c20643150a000d465b2480395132ac256f0b7616dc1a6635100280cc62db05b4cb66029a14e6423889c9133120023dca4e913d2738086c4110816⟩,
⟨202,0x34dc0c804c81c40d0061,53,0xbe702681564228007b116011542ba032001c0217443205f80022170840c96c32db20f7c1f000ca0882280048008f7293a44cc89c908e227a4e704110a73102c5584a9a152d2dd85b70b6c0d332da6351080396cc05343318351821b2d885b18b648050⟩,
⟨666,0x1a6e06001c4062011,3,0x29200940429⟩,
⟨2070,0xd7b6b241f20f707903a81d00d805b82a4132087,13,0x16052c523d6872190ec295651449a0933c2dbc451072c8ec3⟩,
⟨2082,0xd7b6b2747c0f907903a81d00d8054826410e036,15,0x58a0b1a0e371d7a48f8990929c102c5a987198ec311ea23dc8a20e59⟩,
⟨2560,0x3593a6e0b004d81c00b604001840b405002000f4070037016808003600f,11,0x2f9c60c8bff095019ac3340393072e0e582f388b1⟩,
⟨2571,0x1ac907e83e41e40ea07403681b00b6054829813208e04381a80c8006,23,0x7589ee0ec426484d58a7d96a42d364d44b1416251ef248b46868ce519a85b7869a0d6f1b00451072c94f7⟩,
⟨2560,0x6eaf593a6ece8092c1f20f205b0264100071034818408002d,52,0x140026680600ce81416371838380c20faa45002b580132aa8568c1d78083002220885728d1a1a6835bc6c016de145405c0a8996ec053411041f0109006241a8c3a287a21a8a5b38524113e043637707fc11772d845b0cb628c4a291031646918cc6⟩,
⟨2643,0x3757ac913f09984960fd04001b80c205d02d00f806e01d,10,0x6e50db9121c2d085b00be70bb61774aee96ec⟩,
⟨2082,0x3757ac9d3767404960f907902d813208003881a40c2040,60,0xd9e2668458832314a6371804f807201c016b85d0885007180e781c8039f07381f0c50013282a5a5550ade0083002220885728d1a1a6835bc6c016de145405c0a8996ec053411041f0109006241a8c3a287a21a8a5b38524113e043637707fc11772d845b0cb628c4a291031646918cc6⟩,
⟨2070,0x6bdb5920f907903a81d00d805b82a4132087,13,0x16052c523d6871b90f8247c4d58b5308161c663b0c8a20e59⟩,
⟨368,0xd3767404960c804c81c40c2040,71,0x51b88848f1b28a03de487610f11eb444588c311782c18581813396a12d4c37289a89282195c373c411081615ca368868d0e59228834d03a28d6f0f443600b6f16d915e405c0a8996ec2db834ccb6c16ce1a8a3478b698a481454533c66306a30624014069180ca08824dcc625148818b237707fc11772d840a6889f03e02d865b14848021b⟩,
⟨615,0x19d012582640e20690308124082030,42,0x5f70c4922b845786d196e61b043080604846f2abe5bb06660e5922885444a8981290e8c04a86a316d32db005b458a8b21162e1e183518d232120086ca440c591bb800447fc11772d845b0cb628a73⟩,
⟨2560,0x1b7dd7b69b41fa0ea06e03681900b804c825811c08804381e00e206902a0130090006,26,0xeb126127be52ac9ab13c12d4a4364b0296022c023d688760bfc2dbc53dc5af16d91b442bc85728d1e299e348cb6c0af4⟩,
⟨292,0x69bb3a024b06402640e2061,81,0x123529f63de46e516a12c4a306c8820bec0cd045708af0c411b4811bc09208f613fe1d1850002e20ef226946e305dd18da08bc31a8643222c046c04f80a300e4175c2fd05ae1a660e581d7882f102e20c432380832b78568cab0952d2a265b60b760af415e2099c53981700534004c0088ddc18943fe089f0c59291045dc2b58cc60d46014069180ca22805b0822083e02d865b14848021b⟩,
⟨292,0x34dd9d006402640e2061,33,0x11018a0bbc57895102dd85578ab085c80c1024002e205fa11ee44cc89c842914e652749ce0a4b024811041f016c22d86450084816c5198c086c1890050⟩,
⟨368,0x1a6ece883e41e40ea07403601820a9050826410e036,10,0x46c120624064a047198f131d8623c48a50e59⟩,
⟨615,0x1ac9d3767442e00fd07c83c81d40da06c030417009b044021c1000710348140090030,29,0x71819ee20f895e8d4e26fa4de88c7074724d45ab8b450e3c2d444d4494e94f727524dfc6b20d230e881e8868d0d341ade36006a216de⟩,
⟨2560,0xdebe9bb3a20c104c81f40e206101d004401e005,8,0x71816a83dd00a50184086cb64952d⟩,
⟨615,0x69b84960c806082640e2061,57,0xcae04ce372857286800c9e4ea46e30a001b44346872c8d340e8835bc3d10d802dbc5b64579070d010600446ee16c20c9619308ce0441226644e484703e322943590351821b2d92348c8038d1e0194533ca8995bc2dd85b70b6c16d32d9834cc6a2012400a033188bb8cc4⟩,
⟨382,0x3757a6ece8892c1f20e8054826412207103301900c204902080fc06c005,57,0x147c11c40ce8b5716310d8a3718b1316250c7c178c1ac8f822d9e17e02b78f13136816106ee119a232c4dbc33386682d8405f86689113188246704450fa42118423466306a32d92401c6a216d82da65b30a8995a322ee331041895612dd81f2c10d8a730b1615ac4788afc⟩,
⟨382,0x1babd3767444960f907402a413207103301900c204902080fc06c010,29,0x32c11b23c4c72c8ec319a23770a4303df07c005f842a0cc62d885b18b6490071a885b60b6996cc10625584b7607cb043629cc8a308f1⟩,
⟨382,0xdd5e9bb3a224b04c81c40d2061024810407e036,31,0x1cc3dd0011073c5b08118822f04680ac4223017e0e882c6c58a8b170f0c2bf066306a30624348cb6610071a88544cb7611770f96086c2c5856b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1615,0xdd5eb274dd9d112583e41e40e805f02a414209904001e00c205002400fc06c010,45,0xdc626f6178c98e947c0b50238047105842d5c58c433386682c4c58946208f131d8638f04450fa41bb842a81f016c2233446589b794861182331835196c92d98401c6a215a32dd815ac8bb8cc4228c23c4b6f0d80⟩,
⟨1664,0x1bd7da86c8f4dd9d1ca4092c1d00e006002f81520a104c81e00e205002400fc06c011,32,0x2c4e586c721907819ca47088f58336027201cc57287ba06580e7846c80831e26396476180111bb81a8cb6610072a261f2c523858b0ad645184788446⟩,
⟨2643,0x3757ac9cdd65dc4961f80cc04041f20e806c02dc15209e04c822008203f,14,0xa30129c28a053e488a0dca1eb4184887505f823384518b619486⟩,
⟨1615,0xdd5eb274dd9d112583e41e40e806002a413207803881840a0048,50,0x99e145011ca43b08790f5a222c294c94096012d4a58d46ed8dd61bb420581710c4a15ca08e4a4316c20d00193cb6496cc200e45dc32388310ce023dcad18cc4228c23c43170a732ac25bb03e58a470d46086cb6f0d341ade36006630d44⟩,
⟨382,0x34dc24b06402640e2061,45,0x119a11822f44220864f1b44346869a07441ade1e886c016de2db22bc80bf08f111ee18b841886470f9629cc523826722ee1a8c10d96c91a46401c68f00ca299e5584b7616dc2db05b4cb660d331a8804900280cc6⟩,
⟨615,0x1babd3767444940e804c81c40c2031,53,0x137a1b8c5ab86c705e318da36e8b13046a08a015847c1007b0ae83c4c19000e00bf000446ee05c22d8622c03a203df07c0049842e876310c821a021486a32d885b18b6490072a5a5bb05478a8d1522423889c91332650240047b949d227a4e7010d8a4b⟩,
⟨80,0x1a6e06402640e2061,76,0x21a844044b713df255c43ac0eb14f7250258a8b1416251b443bf068d0f131cb234d03a20d6f0f443600b6f16d91b8c2bc850003af0e1a020c0098ec3088200446ee03e02d8418a840c8267265023dca4e91332272423889e8a91151a2a3c548114a14e64e70525817e2ac2544cb7616dc2db034cc68f16d31a88401cb6601241a46032802816c9299e3318351821b⟩,
⟨202,0xce8092c19009903881a00c2031,65,0x162a21ba50808760e3c22c653dc9548dc617f8222c8a20da20cc02d780c68ac00e482c500ca80d1019e014c6630afc29e055ccad195bc2dd85b5cb7296de2db25b54b63914005620c3c6251488161631644d4113e13a64dcc0b696d82da82bcc02806a31bb800447fc11772d84226020a83e02d865b14848021b⟩,
⟨202,0x67404960c804c81c40c2031,63,0x53ec6e5116618be5a909941628102c38f06e3019922c6222c8a206690cce19846d107241a7222185908b1d1a46032820a8898198c2bf0a7815a32dd85b5cb7296de2db25b54b63914007c03128a440b0b18b226a089f09d326e605b484816d82da82bcc02806a3043637700088ff822ee5b08b6196c5⟩,
⟨196,0x33a024b06402640e2061,53,0x1328102c05a88b18dca1b8c36883920cae195a2c843c30b1d1a4605a006200ca002237704d40b0b18943fe00b6913e26e631644e9948822ee331835196d82da82bf057994f02a2655ccad196ec2dae5b94b6f16d92daa0140b6103e02d865b14848021b⟩,
⟨196,0x19d006402640e2061,18,0x480082011ee10a4539949d149603101f016c322804240b62821b2ac25bb0b6b8050⟩,
⟨202,0x4fc26612583fc1fa04c,3,0x36e45b00b42⟩,
⟨292,0xd37e6ef2ee24b06082c013c09c04382000e20680308124040005,49,0x162a255c3e08a7b8d2f26883c4c4a38933265023dc06513ab1b942e8430e05fc0bf217082ee8b6a17ce37183a10ad30cc0017017101950cce19a00298b0b0cd435906630d7c15f85b78a7816d92daa55ccad195c92dd85b5c6620d43⟩,
⟨360,0x6d434de10007f83f41d40bc05c02c015209b04c821c0f006a,18,0x9aa8d992d485ab8b1516282c4c3bf06978d7c1b445b60b6a14f02dca5b78b6c96d5⟩,
⟨360,0x24b06403041320710340184062010,39,0x1630029875e05b21d080b4137f1b9437186570cac195a373c09200111bb80f7c8ce83e02d94350c8999139211c0f8c8a50cc60d46086c57e0af32ae65bb0b6b80500ad63fe08bb8898⟩,
⟨362,0x9fc0be047,3,0x2b40a158ba1⟩,
⟨365,0x1a6f13f092c1fa0f807802000d4068030817c0b004c,14,0x6e500ca167c23dc61309471b483318b6f16d92daa5724b7616d7⟩,
⟨382,0x66e84960a104c8078038010,5,0x3e00b5015c02b59177⟩,
⟨1448,0x92c1900c005802641000710340184080010,53,0xe3c1bb658a8957134426500328a7d8dca0c3805f895494f702da05a82ee8b6a22882f9c6e3071715a6198002e02e2032a199c3340053161619a86b20cc60d462bf057996de29e05b64b6a95732b465bb0b6b8050198828440620854148c3fe08bb821b⟩,
⟨1664,0xda86b2449614808003fc1fa0f907502c015209904381e00e406a0340140092005,28,0x282c2e84a138ac4032a529467f93282332466862094c42688459894f12ae2d485ab8b1516282c4c589477e0d2f2dbc53c08bb94f7⟩,
⟨2241,0xd37e7444960c003881a00c204902000c4052005,13,0x58c0f6e014c3a5874d05b22bf0ab996ec2dae15ac8bb8a11⟩,
⟨1448,0x24b06402640e20680308100062010,47,0x4220a4313722c140f7cb610dd91bb81a0038b88c11b9436886e30cae195832b46e785a82d8834d042a16c614222918663021b1af85b58b6c16d415f82bcca7815732dd85b5cb7296de2db25b5402800c41ff045dc44c0168⟩,
⟨2241,0x1bd713f092c0e804c02080ec048014,6,0x47b89001684114c2c8056b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2355,0x24b06402640e206803080c4020005,49,0xbc30f9a2b5867381d30bf856a8ab5817e05ee0bec42e08c1180e17745b50be702d42b4c330005800b6065402980132db25b54ab983060ad6200c3ed0bc22b7819a03338b0b0cd41a8c10d8a730b50331057e0af32b465bb0b6b8050⟩,
⟨360,0x12583201320710340184062010,49,0x9000f6a19547c38d2f0b1626e817116290e8421700f38ddb1bb421500000010126623a43350bc20fb4200c3b18a730b5005a066306a3043635f057e0af32dbc53c0b6c96d52ac255ccad195bc2dd85b5c02803060ad63fe08bb8898⟩,
⟨1448,0x1a6f12582000e20680308124040008,13,0x3ce014c3350bc215f855ccad195bc2dd85b5c183056b⟩,
⟨2355,0x92c1820a104c816c05c02c,7,0x1ee42d5058c0b0c17882b59177⟩,
⟨83,0x1a6f03501a00c205a0280124014008,6,0x1e700a655ccb7616d7⟩,
⟨2643,0xce8892c142099038816c062011,7,0x1094499858c0ad645dc20f841c⟩,
⟨360,0x92c19009903881a00c2031,55,0x4d546cc96a42d5c58a8b1416261c7839646ee16c223384aa49bf913322721c445088d431390014c529914b1b9436886e30cae195832b46e785a8082a10a41588168198c1a8c10d96d72db05b5057e0af329e05b94b6f16d92daa014006203060ad63fe08bb8898⟩,
⟨2643,0xd37892c1fc0a104c81ac0c205f02e8168082010,10,0x5f385dd183605f86e506132dae5b64b6a8d43⟩,
⟨2646,0x24b0d483f41900990388184062010,59,0x17f02d20ba10bb650585af142716484ca08cc919a29884d108b312ae29f6533c8bb8d230e221e184e40a7a1b442c84b6c16d429e05b94b6f16d92daa294c50883e31a860310333866816163310335088615f81a8cad196ec2dae2c740b40cc615e6014010d962a2d5c5898b521628⟩,
⟨2647,0x69bc4960fc050826410006b030817c0ba010,7,0x5f830c05e3181c3718b6b8d43⟩,
⟨2646,0x92c1900990388184062010,44,0x211052189b9160a07be5b086ec8ddc1c78295852b888b07c65b64b6a8ff822ee226069191440e2203103c309c82d885b186a18b1d198c19a03338b0b0cd41a8c10d888602d0331057e0af32b465bb0b6b8050⟩,
⟨2647,0x35921fc0fc03f41f20e806e0304136099,6,0x8cd116626f44ea49bf94f7⟩,
⟨360,0x4960c804c81c40c2031,58,0x2d50618014a30386e30a572d485ab8b1416261c7839640088ddc2d8446708999139084a295863686670cd02c2c8a2066a1b441c446a189c8110c2c843c30b1d1a4605a044c0cc60d46086cb6c16d415f82bcca78152d2b465bb0b6b96e52dbc5b64b6a8050018833107fc1177⟩,
⟨292,0xcdde5dc4960c8060826410e08003881a80c2005,53,0x116626de5a8c7f016af2d644de495494f702da3718935126e02d419804198c6d0e8406543338668240648040a90b0b1a9c049033508351ac81a8c6be0afc2dbc53c0b6c96d52ae6568cade16ec2dae33107fc117702d02c746630af300a044e4899821b⟩,
⟨2646,0x359224b08003f41f20e806e02f0176099,8,0x2d5c5a889bd9166231c4dbc8bb94f7⟩,
⟨1797,0x19bb06082c4076028,6,0x400070510121f789370742⟩,
⟨3007,0x69bf37624b08003fc1fa0c1050826410e07803501a00c205a0280124060005,45,0x146e182a4e285698c752d661998b508c6d22cc312852b118e26de26d43828748240434bc3400742032a054858586a31af855ccad196ec2dae45dc6620d34198c5b58a7b8da22db05b50a7816e52dbc5b64b6a937f⟩,
⟨292,0x125832018209903881a80c2010,32,0xbf217082c305e2177e37286e30cae195832b46e78124002237701ef919d07c044cc89c908e07c6086cb6b8afc0ad63fe08bb8168163a33185798050⟩,
⟨295,0x19ba125832013208003881a80c2010,73,0x12492d4249549ad8d2f26505310a7d87171684372832389ad0c3816102c1817e229636ac2ee94f72b9605b45f38cff1b8c55a00b50ad315ac19804198ad8024e065442a0d641af85b78a7816d92daa5584ab980c41ff045dc69a16d60248354c42201682b780ad82d40b1d198c0c182b586680cce2c2c33506a30436331057e0af32b465bb0b6b8050⟩,
⟨295,0x125832013208003881a80c2010,36,0x11ee20944800dc619aa18d43f287ec0fd01f7c3dc880b0b16191c5230127108820d4351821b1af82bf0b6f16d92daa5584ade16ec2dae15ac0b40b1d198c2bcc0280124⟩,
⟨1632,0x19d1125836c1800b10548100074010,8,0x2568429c85309a807c04dbca430a46⟩,
⟨2646,0x1ac912584001fa0f90740370176099,3,0x29588c61177⟩,
⟨3007,0x3647a40ce888c44520ff07c83d01e40ea074036018c0b205882a414209d04d8264110087,14,0x92614c425be52ac95a122d24563b1c86b0f5a22fa43a88a59606⟩,
⟨3008,0x6b273a224b08003fc1f20f407403181800ba05882a4142099044021c0c205d02d0100074010,28,0x21d82ff07ad05dd222c17088ce0bbf07c04c6484409a82c185818b5216a6102c45988b18c4a0cc03318b6f14f022ee5b18523114b⟩,
⟨3009,0x337424b0508264076010,5,0x17e0af6160c2b59177⟩,
⟨3008,0x1ac9ce8892c2000ff07e83e41d00c606002c41520a104c822010e06102e8168080010,6,0x52b0bc018da53dc5e08a46⟩,
⟨1664,0x6d435939d1125858029010007f83f41f20c0054828413208804381e00e406a03401840b40580280124080010,28,0x28dc44247620c1515a631d43330bc02d4245988b18c4a0cc01a003518cc429ee2f0456c019510a829187fc11771a5e3318a7816de⟩,
⟨3008,0x337424b050826410c010,12,0x211052189b9160a07be5b086ec8ddc1ff045dcb6216c6⟩,
⟨1664,0x69bf3a224b08003fc1fa0c0054828413207803501a00c205a0280124080010,21,0x680161635f0ab995a32dd85b5c69a0cc62dac3688b6c16d429e05b94b6f16d92daa39645e00a46⟩,
⟨3248,0x337424b05082640b6010,5,0x17e0b0c17882b59177⟩,
⟨292,0x92c19009903881a80c2010,26,0x38b868002a432c042a0dca148c37186570cac14e632b46e7812702482c74663021b2dae2bf0579805001883fe08bb8168⟩,
⟨292,0x4960c804c81c40c2010,16,0x7c61edc4160d4310241fac4e4012404362bccade16ec2dae01400620168⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨295,0x359224b09404402000ff07e83a81b40d806082e014209903c01c80d406802480e806001e00e004401e00d,32,0x1c665a989940d311a5e39640650742174209cc1c8039c0f7201cc03d80b100223770b6105c20bf216a889991390d465b78a780ff822ee0ac4183056b⟩,
⟨295,0x4960c804c81c40d4061,80,0x1c6e4d44994008b1a5e39640650717174209cc1c8039c0f6e01e0039807b016200446ee16c22d9e31604d40a461418049c8a58c411b9436886e30666195c32b05398cad1b9e16302cb85980b0c178860d0c0518ae16a00298d34163a33186be16d62db05b50a7815472b465b94b6f16d92daa03106620ff822ee08a011882b1060c15ac0b406a304362bf057981242a265bb0b6b8050⟩,
⟨292,0x24b06402640e2061,66,0xb5201dc26864d1099400ca17422b60054023b0b5401f403900b1002639640088ddc2d842c2c8ce07111b943718499913322721e186918cae195a373c66b07b710a42c5041608361a86341867688120fd6272009383af046208a0158812402d03fe018311770ad61a8c10d8afc15e6544cab995bc2dd85b5c02800c4⟩,
⟨295,0x34de0e004001840b4050024808003e01d,11,0x2f9c2ee86180cce19a058596d92daa568cb7616d7⟩,
⟨338,0x69bf37597707002781380800308140092020,11,0x19ac30d05e0024e17082fc16c62b465bb0b6b96c3⟩,
⟨360,0x34df9bb07003040e206a030817c0ba05a024810406e031,10,0x47c085c10c85bb0b6b8afc12002c746630b0b⟩,
⟨1448,0xcdd83f419009903881a80c205a,49,0xef91bb658a8b1b16062d644de46a7082b02d01d08a7b8c6d056c251c333866800a62c2c6b206a315f85b78b6c96d52b4656f0b7616d714e645285480a8f151a2a4452588f72650527489e939c0436049058e8cc615e601408030310⟩,
⟨1664,0xcdd832013207103501840b6031,33,0xfca2d4236886988b1118821d0843e0763198c5b60b6a0afc15e653c0ad196ec2dae5b94b6f16d92daa01408a50a8d1522292c89e939c0248086c8030c57⟩,
⟨1664,0x66ec19009903881a80c205b,37,0x16a11a623f288b187421b440bc0416868018ae5b60b6a14f02a8e5bb0b6b96e52dbc5b64b6a914a151a2a4448008f7293a44f49ce021b1496049058e8cc615e601408030310⟩,
⟨360,0x32ee0c804c81c40d4061,29,0x5f90b8418042f181681b8c199c33405a816161a000a906a315f82bccad196ec2dae01405398a4b227244cc47b949d227a4e7010d8124⟩,
⟨196,0xc804c81c40d4061,60,0xffe1f484da8fff200240007e516a11a621be46d10c5718820d88315082d1056014c14e0228046e0ba021482b1061e0f80b610168163a33183518d7c2db05b5057e0af329e0544cab095bc2dd85b5cb7296de2db25b5402800c414e645285468a911496423847b949d227a4e7010d8124⟩,
⟨80,0x6402640e2061,21,0x3e002a410d06a180c4226644e4847113d14e64e7052581242b782bf0b760af32dae0140351821b⟩,
⟨196,0x1a6ece889281f009903c01c40c2031,17,0xd331b444a58a7702671b48368c66300501a885b6cb6c16d32d981d103b18a4b⟩,
⟨292,0x3757a6ece889281f009904001f00e2068030816806e032018807c03a005,44,0x125a30c06230cdb128e0368ae60be617c82f886dd0979132e1564228128e251e1584aee95c92a6854b413396ec1ac8533c66306a30436014048005d71a881820b6c16d32d9803803a207630ae8217452580c4⟩,
⟨360,0x1a6ece889281f00e004c82000f807103401840b4050018807c03a005,24,0x17c0177430c15c30cce19a048e091d185a35fcb73012401881a8c10d88f7293a3510b6c16d32d9822c042e8a4b⟩,
⟨1448,0x2000f907503241700b705802a4132087,7,0x38cc9408f80252a456072d0f13⟩,
⟨360,0xd3767444940f8070026410007103401840b4050018807c03a005,24,0x17c025e44cb86642a4e5710acf0450022e178c6c481680d46086c48008f7293a175c07008b00ae8217452580c4⟩,
⟨360,0x34dd9d112504001c00b8058026410e08003881840b4050018807c03a005,16,0x4ce348c68901680b501d103b18cc600a0292c994149d1a885b60b6996cc⟩,
⟨1664,0x1baad37674425010007c82f81700b7058026410e07103080dc060005,24,0x1d8233f887906a602703d683a20e45280416a08ac0ec31cb40140b6d94ee2dcc34ccb6e16d82da65b306a20cc6⟩,
⟨360,0x34dd97712504001c00be05c02c013c09c04c821c10007103081680a0005,34,0x4ca8da31a241a0069996dc2dcc5714b76155d2ac2019440c8168198c1a8c10d831226501708b63090011ee527452585f82d923510b6d96d82da65b30b6296c3⟩,
⟨360,0x1a6ecbb89282000e005f02e016009e04e026410e08003881840a0005,17,0x15a22a5819ac22a861a0bc005a0351821b0bf05b0c2eb8a4b01c01708b6316c9⟩,
⟨292,0x1babd3767444940f804c82000e2068030816806e032018807c03a005,12,0x8a0178ca9681242dd81a8c10d85d701c015d042e8a4b⟩,
⟨196,0x34dd9d112504001c00b8058026410e08003881840b4051018807c03a005,35,0x2f9860384500ab2045ca94152e2b88570c48e0c2d2dcc049006205a80ae822c03a2085d0ec621f866306a304360140994090011ee52742eb8a4b2db05b4cb6600e0⟩,
⟨196,0x1a6ecbb89282000e005f02e016009e04e026410e08003881840b4005,35,0x26546d18d121a661a00b6e16e62b8a5bb0aae956100ca20640620cc60d46086c18913280b845b1848008f7293a292c2fc16c91a885b6cb6c16d32d985b14b618168⟩,
⟨196,0x69b818209904001c40c2010,43,0xdd00dd95072a5c200ca93817f08aa18682ba80c4174a05a007000130022377030410070bae17e0b628a91151a2a402e116c311ee292c1ef83e0293a0f8c8999139211c44f48a506a304365b10b6316c9⟩,
⟨292,0xce80284132010,4,0x7c05b0c84816c5⟩,
⟨360,0x1babd3767441f00c004001c40d005001d00c004001f,20,0x104a371866b07e50fd81fa03dd080b11ee267042108440c8e18b82fd95bc2ac25bb09ce0a47⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨360,0x34dd9d107c030010007103401840b405001d00c004001f,17,0x15602b9017ec4ca899c1a66368cb6e16e602d03318b6d96d82da65b306a20a47⟩,
⟨1664,0x6eaf4dd9d107c030010007103401840a003a018008003a005,21,0x8251b8c33583f607e80f74202c47b88421088190c323862e023656f0ab0952d2dd84e702eb8a47⟩,
⟨360,0x1a6e07c026410007103401840a0010,31,0x5714aae89950c8626706998da32db85b9834005d702fc05a066306a32db65b60b6996cc178232c00080bc02d9235103e58a4727380310092021b⟩,
⟨1664,0xd3767442800f90648300142099048820006001f,15,0x4a54445074411e21de4418862e0bf61a8cb648ff822ee4e705239158⟩,
⟨2296,0x69bb3a214108083e41000710340140074030,24,0x102033343dd0cee0fd83714a7d8dc905fc210842216e31afe56e4b76155e2ab65584b6d96d82da65b301890d44⟩,
⟨1664,0x69b82800f906483001420990488200060010,19,0x222894a87440ef218d42eb817e11e21a00418862e0d465b247fc11772738291c0921158⟩,
⟨3537,0x4001f20f207503a01b00b70548264110087,3,0x38cc940914b⟩,
⟨3945,0x3645a6ece889984961f907403601920b80548264122087,14,0x8c70e19215442b0b290e622d485a98b6c16d32d983fe08bb8e5a⟩,
⟨3948,0x6d3b645a6ece8892c2000ff07c83a81d00c90548264122087,15,0x5310a57147025343da49940dd12db639688a5915829dc5b60b6996cc⟩,
⟨3948,0x1a6e04c824410007103401840a0010,48,0xfd033783dd06f20dca1a9009c07790e883db06e482fe1a66210842214022dc635fcb6e16e62b72550cb7608f82abc5574aad95610d0005a066300502db65b60b6996cc06242f040080bc02d9235103e58a4727380310092021b⟩,
⟨3954,0x1a6e07c026412208003881840a0010,53,0xba116c02ea08cd0be615ca369032185dd0236175c0bf05840cd0199c620888a11e223dc41886470c5c568cab0952d0e885bb03d58d12198c1a8c59580502db05b4cb66056b198832c07fc117700202f00b648d440f96291c9ce00c40248086c6918f6c⟩,
⟨3983,0x37521f80a084041fa0f907403801b00b804001c40c205002400f806e02000f8060020006,25,0x4c206e413a85ff81bc0cd019ac4f706100c3836446e4935629f653dc6d595612bae54b8a83955b2b1e5574ad0955f⟩,
⟨4042,0x1b4ed9087e02020fc07c83c81e00ea07403801920c005802a4132087,15,0x393ca5d1460253853e49cc8f222d7839887fc1177273839688a59158⟩,
⟨5869,0x69b82020b604c8244100071030814003e010,67,0x3390a5d09dd253826bca7c8dcb27325aecb290e19231c42a88560fca13c637147c786081ed223c499405561ac81a8c595917719882f046580e5a002600405e016c91a46452c8ac15ca2ab65744aae16e329dc5b983a207ac1a665b70b7615610d003dc83e58a47273803100280d44198c5b6cb6c16d32d983db0092021b⟩,
⟨5870,0x6f5b4dd9d10fc05f82020f9074030017e0a904c824410e08003b01c40c204f,24,0x29f63f286e490aa13dc46345050d6400a045dc662139c2dc65b6ca7716e61a665b70b7616d82da65b306a20cc6⟩,
⟨2186,0x34dc10104c8244100071030814003e010,86,0x38c083e13ba1fb04f189af0f7437148cd849513dc3e3c4b8860811145bb826a0c1909d42ffc334066b0c2c2e7875796a62ca85aa47198e322dda15583518b2b19882f046580ff822ee3968009801017805b246918dab22964560aeb952e2b94556cae8955c2b1e5574adc955e2b42557c6bf96e32dbc5b983a207ac1a665b70b7615610d003dc83e58a47273803100280d44198c5b6cb6c16d32d983db0092021b⟩,
⟨5869,0x1ac8d4d89984960e806c0324142099048821c09c04c,10,0xb0610882ca846388cd0eaf16c02e785d09177⟩,
⟨5870,0xdeb6ea43f017e08083f41f20e806c02e0100071030813c082037,7,0x27b848a0d911b924d58a7d94f7⟩,
⟨4042,0xdeb69bb3a217e0be05e82c010107c83a01800b6054826412208704001c40c205a028013007401d,42,0x5390c0b135e2eb05f8918e189219ac33210aa2158178c7e50dc52ddc5bb47b488f126503590351821b22ee33109ce0a472296456002816e32db65b78a7716e61a665b70b7616d82da65b306a20cc6⟩,
⟨2186,0x1a6e080826412208003881840a0010,55,0x52b89db0f321e583e60b2a0e331f9442f05ae811b02fc22283518bc11960004072d0bc02d92348c8a591582bae5728aad95282ba25570ad0955f2dbc5b983a207ac1a665b70b7615610d003dc83e58a47273803100280d44198c5b6cb6c16d32d983db0092021b⟩,
⟨1664,0xd37026412208003881840a0010,42,0x7bc8f141c9e52b8a30123e25344d5c7b493281ba222283a207ac1a6653b8b6e16e62dd85584340115822963dc86918f6c198c5b6cb6c16d32d9839685e016c900a035103e58a4727380310092021b⟩,
⟨360,0xd3703e013208003881840a0010,42,0x4c1099c1a082bb0572915018820cb046c8f131d8623c4418862e228855843a216ec0f5634486918168198c1a8c59596d82da65b3072d0bc000a035103e58a470248086ca4303e00d004e7006216c9⟩,
⟨2186,0x369dac8d4d87403901a80b803a01c00d806482e0152097048022010e08003881a00a0030,12,0x107033905ae922d1c8e3de47a98ec71d923590b6d96d8⟩,
⟨2186,0xd3767442820f906d0300152099048021c10007103401840a003a,54,0xa37110823d03c6c83c144f1ef243a887610f11eb42228b3496522c3c58a8b5216a626a4372472282fe1a6653b8b6f084210885b8c6bf96dc2dcc56e4b7608f82abc556cab08cc62db65b60b6996cc0624331072d0d440f96291c9ce021b2296456094a8050⟩,
⟨2186,0x69bb3a20f906d0300152099048021c10007103401840a003a,18,0x19608d91e263b0c47888310c5c222894a86a31cb41f2c523939c0436452c8ac0050⟩,
⟨2296,0x37afa6ece8830010007103401400740300148090040006,15,0x1f7c0dc06f20dca211031a862e0d4856f0ab09547062435103bc8a47⟩,
⟨3945,0x1a6e0a0030014209904000e0060010,9,0x5d702fc18d42fd86a32d924e705238124⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2186,0xd37026410007103401840a0010,43,0x1fa066f07ba0de41b9442108440d4856e4aa1955e2aba3da469996dc2dd823e009c07790e88222866306a32db65b60b6996cc1782004c0080bc01a881f2c5238124043652181f0068027380310b648168⟩,
⟨2296,0x34dd9d10a003a01b00c005c02a4142099044021c100030,9,0x32c11b23c4c76188f1106218b83518a47⟩,
⟨1609,0xd37674428210107e03a01b40d806483001740b6044021c10007f03c01c40c2050018008003e018,33,0x6492ca25a9c60c84ea180c5ae8b5c86680cd64e6430e0dcb1ac82cac662139c148e563caae95a12abe35fcb6f16e61b8a5b8cb7615612db65b60b6996cc⟩,
⟨3948,0x6c8b58e0f907a83a81d00da0648264128087,9,0xec41eb4513c72894601cb4452c8ac14ee⟩,
⟨1609,0x34dd9d10fc05042020f907a03a01b40d806483001740b805b022010e08003881840a0030010007c030010,21,0xdc929f219249ab0f8f165633109ce0013002036acb7196ec2ac25b6cb6c16d32d9818204788a47⟩,
⟨1609,0x69b82020b60548264100071030814003e010,71,0x3644251124c0392343496f8814295c4acc76484d9245a48889158f5a21ac4c6473116062d485a983248f6c22fa43a88ce06080c42155835196db1ff045dc009801026e452181f006800f6254ecaa7155b2dcc34ccb6e16ec2ac223e0691888a22b0452c0b407cb1cb401405e0139c2d925b60b6996cc1a88331848008f1148e049010d80c4⟩,
⟨3954,0xd4d87e028210107e83e41d00da06682d8132096047021c100071030810406e01e,38,0x25101c20dee308c0ed944f2ca83d9848a13e41c8e3cb86c88dc9173c4d58a7d96ee29ee155872d00130020452c8ac00502bae5538a8a155b2dc65b6cb6c16de2dcc5bb0ab08900⟩,
⟨3983,0x1a6ece885f02c013608e04581c00b604001f40f007203881a40c2050024010405002000f0074030005,16,0x94a1bc468287c70e30070803c89d80cc80c8c2f180131a8823c42eb80e0⟩,
⟨1609,0x34dc10105b02a413208003881840a0010,69,0xf2f289e3d4c8760e471eb459a4b2916062d485a987b90dc51f1e2d7488b1065023617e00bf06490aac35903518b2b22ee331000816c3290c0f803400dab0f625538a8a155b2a505744aae15a12abe35fcb7196db2db05b4cb6616de2dcc5bb0ab088f81a4622288ac114b02d01f2c5238e5a00a02f009ce16c9018823c4092021b⟩,
⟨3954,0x1b4ed9167fb3a220908003e41d40da06482e816c0a9050827413609904381a4082030,39,0x1f019807df16ba33a03e913b519c848ac36610d91f34594886b1319289e5a90b5116a61d883b249ab8f5a1ed845f88be90ea2db60040b6f0e451a463968a7716d82da65b308ac114b⟩,
⟨1609,0x1a6e05b02a413208003881840a0010,62,0x7a98e472cd2594879796a4289e4d5c87610f816ba3d6808d91160b8446707b90e450c92359035196c622ee331000814862d9e26d09b903e00d002f04a94155c2dbc53b8b730d332db85bb0ab088f81a4622288ac114b02d01f2c5238e5a00a02f009ce16c901885b60b6996cc1a88049010d8cc6⟩,
⟨3954,0x3645ac711803e41d40e806d032416e0a104e826c132087,8,0x26ac451c7b6117e21d4452c8ac16a6⟩,
⟨812,0x1d00d805f02e016e0a904c822010e036,4,0x11b20cb07618f13⟩,
⟨360,0xd3702a413208003881840a0010,67,0x178c3320dc518285bb87978b9e1ea6391c5ae832c023646142e1119c1ee45a98b2a16681ba238cc7190649189253b8b6f16e32dcc5684a9415d72dd8557caae155b2ac223e06b20cc60d465b6cb6c16d32d985b188bb8cc41960004072d0bc00f96291c092021b290c0f80340139c01885b248a5915802d00140691888a⟩,
⟨360,0x69b813208003881840a0010,22,0xb7616dc2ac234cc7b487ac0ef21d100b4088a198c5b6cb6c16d32d9835103e58a4727380310092021b⟩,
⟨1609,0xdbee9b81f009904001c40c2010,21,0x14ec1b442f444ce08f71ed218b8ab096ec2db81a8cb6c16d32d981f2c523939c0188049010d8168⟩,
⟨1664,0x1a6e0a003a015209904001c40c2010,24,0x23342f44572899c11ee23e07b4862e0d462cacb6611771cb42f00b6480500f96291c9ce00c40248086c0b41144⟩,
⟨1609,0xd3703e015209904001c40c2010,27,0x34644ca899c1b465714b76155d2ac21a0094b0d332dca192466300502db65b60b6996cc19604e70b648d44148e049010d80c4⟩,
⟨1664,0xd916b1c44219807c83a81d00da06683241700a104e826c132087,10,0x9da90d9289e3b107ad0f6c22fc43a872d1158⟩,
⟨1609,0x69b815209904001c40c2010,67,0xdf040307060dee354c0ed8b970374445883291860c42467034009b407c046388cd16ed17a223c499416611c665818b28164f2ca8391c7970b9e16ba5b78b7315072dd85578aad956111f04a548ac064922881ec466316d82da65b308bb8bc11cb40140009801017805b243e58a4727380310092021b17ba2d985d28168⟩,
⟨2186,0x1ac8d4d892c1d00d80648298142099048821c09c04c,13,0xec303b64ca073b96ed0026004079716541c8e39685ae8b9e⟩,
⟨196,0x34dc09904001c40c2010,60,0x3b64458832919c0d0052181f0088a2c0c5940b2a0e47280445608a586f71b461a904ca8f2e0f582e785ae8d332dbc5b70b7315c52a865bb0aae95611ed204e03bc87440c922e945b301680f96291c6a200131cb400406580bc022ee4e7006216c9198c0140b6d96d82da65b30092021b⟩,
⟨360,0x92c1f00c104c82000e206102f81740b4010,31,0x18582fc8ba10b8405b46e305dd16d430345f38c1c184c3468b650d4307c00f8c8999139211c359010d95c92dd85b5c6160da42dbc5b64b6a80c4⟩,
⟨1609,0xcdd092c1f009904001c40d406102f81740b4010,26,0x30b0ba102fc05b46e305dd16d430345f38c1c184c346869a0d64198c086cb6b15c92dd85b5c6160da42dbc5b64b6a80c4⟩,
⟨1664,0x1ac9133092c0f406102f81740b401f,6,0x5b50b4217ce2e8430c0616⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1995,0x69bf37426612583fc1fa0a104c81e80c205f02e8168082010,17,0xba817422f9c06505dd023605f834006a32db25b54a9696ec2dae21507fc1177⟩,
⟨2186,0x22d067832414c096048822010e006,3,0x76873b8f2e⟩,
⟨2265,0x6b2737424b05082640c205f02e816809e010,5,0x5dd17ce05f85d40616⟩,
⟨1995,0x337424b07c02a413208003881840a0010,56,0x1eb443a8577919c290c41941f001da11143cb85cf8ec311b23c4c99407cb2c0a58a477d889814a6213c53c8a111a7234dc69b0649002621505e00cc616560490ade11441f6001407fc117702d019a03338c2c1b485b78b6c96d5198819a8351821b2b465bb0b6b80c4⟩,
⟨360,0x24b07c02a413208003881840a0010,22,0x68d08e9148c5b286a187cb02d019a03338c2c1b485b78b6c96d5198819a8351821b2b465bb0b6b80c4⟩,
⟨1995,0x4fc26612583e80da05d,3,0x2dc8a0b0b60⟩,
⟨2643,0x34de10107c82000e206a034014009e030,9,0x83d19aa53ec5d7883b108856f0b7616d7⟩,
⟨3954,0x34de1c807503a01b00cd0648244110087,2,0x72410bc⟩,
⟨3983,0x36a1a6f133092c1d40da06c03241600a90508264122087,20,0x231c5058a1590881ee43abcb0396542c4a3f5077e11441f604a4ca7816de2db25b547fc1177⟩,
⟨4042,0x35eda9d133092c1f40f9068032415209904381840ba04e,20,0x276a4364a3010ec17f859405b50e49282c2d805cf8ba11f604a4ca780cc62dbc5b648ac0c6d⟩,
⟨5869,0x6b243920fa07c83c01d40e006e03681b00d506483001780b805902b0152094,22,0x9cc937829f24ae49ab1282276a48b4b5d96a521b25ab8b4510d62ca4594cb281654252653c0b6f1460⟩,
⟨5871,0xd3789984961c807d03a81d00d80648244110087,4,0x282c50ac7b90eaf⟩,
⟨4042,0x6a7737426612587242c00fa07c83c01b40d006482f01640ac054828413208003081740a0010,18,0xb7690ec17f82ffc33408d91f9431b466316d9228833108ac03e31780312833506a3⟩,
⟨3983,0x1a6fcdd09984960f907803681920a905082641220800308140080010,55,0x2e5c5cf8bac25b83728a3594f91e0a3cbc63a8c150cd619907e512822d4a5a3cb3096532c9e5bbc8c7118b231826a095a105f214e429884f8f8f189445107d8129329e05b78b6c96d522ee331033506a32b465bb0b6b915817822f0069a0a1107c6049066316d6⟩,
⟨3983,0xd37e6e84cc24b07c83c01920a905082641220800308140080010,24,0x2ca83f50b77866023343e3c8a20fb0252653c0b6f16d92daa3fe08bb915817822f0069a0a1107c6049066316d6⟩,
⟨3983,0x66e84960a904c82441000710308140080010,55,0x5f82ed86090cd627b85d60dca29f236447bf8e4f1df82d785cf866028b63dc87578c4a2ca8374440b0e331e264ca047b8f8f1ac857748a20fb0252653c0b6f16d92daa331033506a32b465bb0b6b915802d001405e08bc01a6828441f1812404363318b6b00c4⟩,
⟨4042,0x35eda6fd2066eb2ee24b118088443a19808083e41920ba05802a4142099030817409a010,44,0x20a24ad0a610ec71cf048ac8e514a526ac3d6886914fb229e51808be90ea0c4237185fe05c202fc2dbc5b505db02485b5c8a20fb022ee5b181f196a62c6e4c5040b115817804a4ca7816de2db25b546630c6d⟩,
⟨4042,0x6bdb4dfa40cdd092c460228110887433010107c83c01920ba05802a414209904801840ba010,26,0x75d146228983b247990f2f1ea6391c5af0fca18da45107d8129329e03318b6f16d92daa33108ac0bc0290c0f80b2a166b⟩,
⟨4042,0x36a1a6fd2066e84960f907803241740b0054828413209004001840a0010,57,0x1d61e24419495a119c202e40d087510f4279248b47ca0f981eb4393c7978ec4181830545f386641f945814af5965426a2589cb1416292c4c58947ea0efc024845107d8129329e03318b6f16d92daa33108ac0bc0002621507fc1177189452181f0066a0d46568cb7616d7⟩,
⟨5869,0x37ae0cf06601bc0d806903281680a004d024011006002d0140060020005,10,0xaba14fd166406dc5998024067e01f0ac00013⟩,
⟨5869,0x19ba125872019e0a904c82000e206102e8140080010,66,0x1b9080b073e1edcb76884f10702dcc6728f9a098418605fe0be702fc2da82ed8ac016bc3e507238f2e0aac2caca9a15bc0f623ec042a0ff822ee23c840b0c4a290c19a835195a32dd85b5c8ac0bc0252653c0b6f16d92daa5b2c44c0fca13502f0452183e01f1e34d050883e302483318b6b01680188014010d8d64⟩,
⟨5872,0xd37e6e84cc24b07803381980a104c82000c205d02800dc060010,20,0xc1220a86e514171b8c05f85b785db16bc3318a1588d9173e19a835195a32dd85b5cb6c96d5⟩,
⟨2265,0xcdd092c3900a904c82000e206102e8140080010,53,0xec91f283ae89da0e482de051805fe0bff0cd023645cf96ed18da45107d80cc4265023c840b0c4a290c19a835195a32dd85b5c8ac0bc0252653c0b6f16d92daa5b2c44c0fca13502f0452183e01f1e34d050883e302483318b6b01680188014010d8d64⟩,
⟨5374,0x1bd707d81ec0b805a028013809a04802200a004001d00c0050020005,9,0x1b7003653f83630343064601e8a968013⟩,
⟨5869,0x37579bacbb892c1f20d706482a4142099030817c038010,16,0x1e0a5804a370f5a1b9443a830e05c202fc45107d811582d8c31d47620bc0⟩,
⟨2265,0x66e84961c805482641000710308140080010,82,0xe11514094053f442801b710201b8c00d8cd50f6e1b184cd08b116e61f94191834500f41738b768b5e27683e507cc0f2f09122adc60a8be70cd6199c33208d90aac2caca9695542b0056f03d88fb01988004c42a0ff822ee23c840b0c4a290c19a835195a32dd85b5c8ac0bc0252653c0b6f16d92daa5b2c44c0fca13502f0452183e01f1e34d050883e302483318b6b01680188014010d8d64⟩,
⟨2089,0xcdd092c1980a904c82000e206102e8140080010,77,0x82917221824a6113241cf037289ab0f5a29f6518030c0c2321d418846e30bfc17ce17080bf0f2e16de2da82ed940a2de02d787d80cc42d8c4ca04790816189419a835195a32dd85b5c5e016cb11303f284d40bc1148634d050883e302485b5810d8d642ca25818b2a16552d36593c94116a52ca62364a4303e01f1e45600b4129300a053c066316de2db25b540621144⟩,
⟨5373,0x8841f20dc06a8334192099,5,0x10d9276a51808761158⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2089,0x66e84960a904c82000e206102e8140080010,27,0x19a0b768bff0bba2ff0a2814fd105231b402816d92daa33100b40c4a290c0f807c7866a0d46086cad196ec2dae0310b2808d9⟩,
⟨2089,0x337424b05482641000710308140080010,80,0x28144ed85ca921d25b835385cf8f12107c2eb07bc9065295833fc6e510f1233851aca7c94f61eb417987828f2f1d885bb463a8c150cd6199041492822d4a5a3cb3096552c545818b2996502c9e595046c88981f9431284d4148614860f807c78d341422359009216d62b7845107d8129329e03318b6f16d92daa45dc662066a0d46568cb7616d7018845600b4005007c62f045e0021b⟩,
⟨2265,0x6eaf53a26612583f419c0cc04001d80e205e02d0104038005,10,0x5d881181b94505c5cf942b2bba5bb02b58b5e⟩,
⟨3983,0xd3789984961c807e83a01b00cc064830011008704001d80e206602f016809c041010007c038005,25,0x8850d6c19703238b73027c04603090cd51b9434e4a0b8b8a17425584aee96ec0ad62d785600f941e5c2364b6b96d5⟩,
⟨4042,0xdd5eb274859d107c83d01b40b6054826411408704001d80e2061027810406201f,21,0xdca13dc53e49410608268c5a983db0e620fb4200c44c15dd2dd8451094994f0198c5b788ac0050⟩,
⟨3983,0x337424b0e403f41f20da06b033015209904001d80e206102f0168082010,52,0xf80cd809c8cd50f6c22fc2ff86080c8e3f287c789b51a1a4dc8a5603e01f343abc79708d926502058a280c4a02485b58ab08fb0252653c066316de2db2456002803e317822f000bf011b16bc5b54a9696ec2dae031035188541ff045dc10d94f7⟩,
⟨3983,0xcdd092c3900cc054826410007103081740a0010,50,0x6e514fb13dc3744304132811ee2e7cb778eaf07c04668a430f8f183219a061186181b8c2f9c0bf0b6f16d4046c5af152d2bba3ec094994f0198c5b78b6c96d5198819a835195a32dd85b5c062115802d001405e008541ff045dc10d8829⟩,
⟨3983,0x66e84961c8054826410007103081740a0010,28,0x1d745188a280ec91e643cbca430f9407c04ed07b90e481f1e45107d8129329e03318b6f16d92daa03108ac016800a02f0010d8c6d⟩,
⟨4042,0xdd5e6e84961f807c83a01b00b805082640c205d026810407e010,15,0x53ec9ab8dca29ee18486e3017e16de046c351952d2dd821507fc1177⟩,
⟨5869,0xcdd092c2c00a104c82000c205d02a814007e010,8,0xb0819a00bf0bff0bba1a8c2b58cc4⟩,
⟨3983,0x337424b054826410007103081740a0010,48,0x1fba429c853107826de47088f58c4a17f85bb4a7e8b5e1f94191c44c16a51cc45878b2896532ca059507c78c6d2ac2451094994f0198c5b78b6c96d5198819a835195a32dd85b5c0620ff822ee45600b4005007c62f0010d8829⟩,
⟨5872,0x1babd6483e41a80c906002a413208a04382000c205f020808003e01b,22,0xa7c93561f1452e8b530e4f1cc43bec44c0dca0c8e18702c215612dd845107d8129329e03318b6f1158⟩,
⟨5874,0x1a6fcdd092c3900ea07403601a80cd064822010e010,10,0xa280f2f290c3e501f013b41ee43920b6c96d5⟩,
⟨5876,0x69bc44221d10007e03300f907803a81c00de06d035019a0c906002a4132087,23,0x4874a1393b629584e64878946b29f253d87ad0f051d884a08a2816d622883ec094994f02dbc5b64b6a9158⟩,
⟨2089,0x19ba12582a413208003881840a0010,58,0x7ee90a7214c41e09b791eb2de85aecb528e622c3c5818b2896522ca65940b2796542de42d7808d85e602fc5bc06060c7517ce19ac3320f8f105221505e003e31ac854b48a20fb0252653c066316de2db25b542b58cc40cd41a8c10d95a32dd85b5c0620ff822ee45600b40050⟩,
⟨3983,0x6d434de24b07e83e41d40dc0648304152099,13,0xfda14ac4a749d49144252653c0b6f16d92daa3fe08bb9158⟩,
⟨5877,0x1b50d3787201f20d806683241820b8054822010e08003b01c40c205e028011803e01b,30,0x94f13aa2d483728b1409ee1ef20e589168387295835407990f941e344ed05cf8e481c8e5b58ac395dd2dd85b5c94994f0198c5b78b6c96d5⟩,
⟨5877,0x36a1a6fcbb892c1f20c1054826410e08003881840ba050,44,0x26de51407eb94fd1cc45944b2816542dea306456906680c3017e46118b5e0b8430345b785e31b8c3e3c63686a32b465bb0b6b91441f604a4ca780cc62dbc5b64b6a856b19883fe08bb915800a044e4899821b⟩,
⟨5878,0xff07c83a01bc0d806b8318182096,3,0x4420a3713aa⟩,
⟨5374,0x1a6fcbb892c3900f906d03501980c906082a413c09c04c821c0c205f02e01680a00440100050020005,31,0x1708a7f14160bf22e285d0861c17583728b7b13281e5e3b1040b14501894155859596ec2dae1ec47d8129329e03318b6f16d922b031d45af16d5⟩,
⟨5879,0x34df9bbcbb892c1f20db06a030415209904382000e8071030817c0b804d,40,0x1b944ea830e129a0bf2393c2e10efb0bb01d204ed09b516ea16346e30f8f1fb446589b795d62dd85b5c3d891441f604a4ca780cc62dbc5b64b6a856b1ff045dc8ac00502d9444e4899821b⟩,
⟨5374,0x4960cc06082a413208003881840a0010,48,0x2504480cb528e622ca65950a7f16f716bc451094994f0198c5b788ac0050002219ac55b8c020912199c6060be70cc85bd46ee03df233a44e48998ff822ee0f8084716ca105205a0662066a0d46086cad196ec2dae5b64b6a80c4⟩,
⟨5879,0xda869bc4961c807c83601a80cd06483041700a9044021c0c205f,22,0x7ed136f253c51409d50f2f1b943e505d613b4173e392072396d7252653c066316de2db25b547fc1177⟩,
⟨5374,0x24b06082a413208003881840a0010,48,0x26de34c47eb92032d4a3988b2896532ca85bdca7f0c0c17ce19ac33216f51bb80f7c8ce83e0226644e484711441f604a4ca780cc62dbc5b64b6a8cc40cd41a8c10d95a32dd85b5c0620ff822ee36ac8ac016800a0350cb650829⟩,
⟨5877,0x353b9bb133092c39017e0a003a01b00c9060022010e08003f81d80e205e02d013404001c,10,0x323885c140a16405c50bb1023015ac5230010⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5880,0x1babdbf6a7737626612587201fa0f906d03601980c906002e015208804382000e206102f015c0a0020,35,0x5a909260d31286c5310a7d8dca2dea3c50a560f9a1e5c236460c86682ac2577494994f0198c5b78662066a2b4636ac6a1811b16bc54b4b760010148c514061196d9⟩,
⟨5880,0xdd5edfb53b9bb133092c3900fd07c83681b00cc06483001700a9044021c100071030815c0a0020,6,0xa0b8dca1742306c5d416f8⟩,
⟨5880,0x6eaf6fda9dcdd892c3900fd07c83681980c0054826410e08003881840ae050,18,0xb7c1328102c31288a20fb0252653c066316de2db219a8351821b2b465bb08ac0050⟩,
⟨280,0xd4ee6ec4961c80bf05001f20c0054826410e08003f81d80e206102f016809a01c,26,0x92713411c663c4c67f93281a0e35406a996f502301a8c10d91441f604a4ca780cc62dbc5b642b5915800a05b285230010⟩,
⟨5877,0x36a1a6f12587201fe0fd07d03e41d40e006483001520a104f0270132087,15,0x41e0b0f16ef2d4c4ca094f0dd129f63ec094994f02dbc5b64b6a9158⟩,
⟨280,0xd37e6ec4961c807e83e41980c0054826410e08003881840ae050,30,0x60c86680230306c6e516f5233447088f596f8198c0140b6b15612bba45dc662066a2b465b2808d8b5e2daa54b4b7616d70d46086c0080a46⟩,
⟨280,0x34df9bb12583e41980c0054826410e08003881840ba050,43,0x24503ee8dca0f92162ca7d8647253a2260b528e331cc4594cb2a01181b8c2f9c5b78b6a16bc55848a20fb0252653c066316de2db25b542b5866a0d46086cad196ec2dae3fe08bb915800a05b20b650a46⟩,
⟨5877,0x34de24b0e403e41d40e006e03341920c00548284132087,28,0x20f058748e111eb2c5251407bc8eba245a52e8a560ec91e643cbc7ca0f1a27683dc872416d622883ec094994f02dbc5b64b6a9158⟩,
⟨5880,0x33762310a003a01b00c906002a413208a043820004001b,14,0x48006350fba1f7c3e4858b0c8e22607198e6222883ec0b640a46⟩,
⟨5881,0xdd5ea7737624b07c83681a80c0054826410e08003881840be05a,37,0x64710b828082c80b8a17583728a7c932821f83cbc76208162504514062511441f602918b2a16a62df045607fc11770ad64a4ca780cc62dbc5b64ab096ec00a01a8c10d8c75⟩,
⟨280,0x4960cc054826410e08003881840a0010,61,0x58d10b8371831e94fb1b9437444800bac265023dc5cf96ef1d5e0f802e105f9233447088f596f92de030306010be70cd6199c332011b02302d78a9695d61f60331033515a3148c0040b2a16f829fc20a48ac01681ff045dc2b5929329e03318b6f16d92daa5584b7616d701880140351821b⟩,
⟨280,0x24b054826410e08003881840a0010,39,0x30547978c4a0cc83d4c8cb0c6d1ee4391cb7a81182cd65950b7c0d642ac23ec094994f0198c5b78b6c96d50ad6331033506a30436568cb7616d701883fe08bb915802d0014041494fe⟩,
⟨3954,0x1a6f07c83d01d40dc06b03541920a9050826c132086,25,0x13411bd24458a560f5a229e43b0b6b0fb01bb658046eb15fd1bae4d5894994f02dbc5b64b6a914422b05a946ed0ff8⟩,
⟨5871,0x34df9bb12583e41800a904c821810007103081740b404d,41,0x64710b818482c185f90b8447088f594501ee43728a7d929d29ee308c6e30be716de2da82ed8c6d198c1a8c10d96de2db25b54ab096ec2dae15ac8ac00502d942918b610ddc2d4a37687fc1177⟩,
⟨5872,0x6eaf37624b10007e02020fe07c83a01b00d7066030017008003881840be020,19,0x191c42e0a020b2036c8994133c26ac2e84a7b8bac273237286b215612dd815ac6620a46⟩,
⟨5877,0xbe02000fa074038817009a041,2,0x5380b75⟩,
⟨5871,0x1a6fcdd892c1f20cc06002a413208604001c40c2050,55,0x19502eb88f70b8450582fc919a238447ac5d0945017581870b780dca29f64a746e316f5181830085f3866b0cce1990b778b5e2ac257588a2129329e03318b6f16d92daa331033506a30436568cb7616d722b00140b650a462d843770b528dda2d7237587fc1177⟩,
⟨5872,0x8a01f20dc06a8334192099,5,0x10db276a51808761158⟩,
⟨5880,0x69bc3f01c807c83a01b40d806a03341920b804401840ba05a,19,0x4ed87ca14ac27b851ac9ab047a15702ffc245145017f8312866316d72dac5b78b6c96d5⟩,
⟨5881,0x6b244960f907503801b60d806683241800b80548284110086,26,0x91f0f79253849789ef8df01f3a3e6085e1078238447aca33929329e05b78b5296291bb45864b278dd62c94375c7fc1177⟩,
⟨5880,0x1a6f11407e03900f906d03341920a904c81840ba05a,12,0x2de05be063691441f604a4ca780cc62dbc5b64b6a9158⟩,
⟨5882,0x69bc3f01c808083f41f20e806c035c19a0c905c02200c205f,10,0x5cf8f9717584f706e5135629f653dcb6a96d7⟩,
⟨280,0x12582a413208003881840a0010,52,0x29744d18672946e13b0278c9cc8dc62df4305433586642df04a0862516f92dde5ae4b2796a51bb637646eb0dda02302918a7f16ca105245600b40ff80cd433108bb8d640d46086cad195d62dd85b5c8a20fb025260140a780cc62dbc5b64b6a80c4⟩,
⟨360,0x34de0e004001e40c205a028008003e01d,11,0x2f9c30c05dd0cd0199c61616d92daa568cb7616d7⟩,
⟨360,0x69bf375977070027813808003c81840a0020,11,0x19ac30d05e002d017082fc16c62b465bb0b6b96c3⟩,
⟨2089,0x1a6fcbb838017c0b705802a413c09c04c82000f20710308140082037,37,0x133d28a03d708760f5a1e263b0cb028dd61b9458a4b12892b18ae3e1c6160c411fa82518b6510061a8605a06b206a304365bb0b6b91441f604a4c02814f0198c5b78b6c96d5⟩,
⟨280,0x2a413208003881840a0010,27,0x45606cc0da410524ca047b83e0293a44cc89c908e227a2a445468a902738292c08c0fb0198c086c02816de29e05b64b6a80c4⟩,
⟨360,0x60826410007903881840a0010,19,0x1df852586700cd41e5c3a1016807c044cc89c908e227a1a8c10d95a32dd85b5c0620118⟩,
⟨2347,0xce885c01f00a804001c40d6050,4,0xf381c8c5e10d06⟩,
⟨360,0x3e013208003881840a0010,24,0xf301d08324892b0cd0199c616066a19884e700b40da40d46049010d96de2db25b54ad195bc2dd85b5c0620118⟩,
⟨1609,0x67441800a803880e8062029,2,0x3a587c4⟩,
⟨5374,0x34df9d106002a0100071028013408003a,14,0x3db87e5102033544210844107019243d18717142256f0b7616d7⟩,
⟨5883,0x67441800a80388104074031,2,0x3e207da⟩,
⟨5884,0x69bc44221d0cc03fc1f20f407703a81b80d50648318132087,17,0x1249298852b076393b91eb4436487616d622964560a0096de29e05b64b6a8e5a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2265,0x337424b066026410007103081740a0010,64,0x28a05218b7e03e017763abc7248f2e17422364a0b96522c0c23dc6e516a42d445a84b5306080c243f2832396fb29fc306433414f70c30308c6e30be702fc2dbc5b505db16bc0490ab0811822964560a0081682dbc53c0b6c96d5198c331033506a32b465bb0b6b80c407c62f040080e5a1780086c0280c6d⟩,
⟨3003,0xf907403701aa0cd0648318132088,5,0x16501f2853f49da9158⟩,
⟨1146,0x1babd7b6b2737424b0fc03e41d00d806a028413208003081740a0010,19,0x3728a7d861c26ae11e86e3066802fc2ae06030bff0bba12285fe06a32b465bb08a58cc4⟩,
⟨1146,0x337424b04c82000e206102e8140080010,63,0x1fa03e90ce520564ed85a90b582d9e42f04d4107823284dbc8e111eb189411e8b52965c2c3c594cb2816542de42eec6a70d501084211032487a31a6853f838b8a1102485b58ade011822b050040b416de29e05b64b6a8cc622ee331033506a32b465bb0b6b80c407c62f0472d0bc00436014063688d9⟩,
⟨5885,0x7c83a01b80d50668324132087,6,0x7648eba177651808a58e5a⟩,
⟨5886,0xcdd092c3980db068033415009904001fc0e206102e8130082010,42,0x5ac13b61a9c339419a83361a681be438887790c7c0d642eb813a0bf005f84050612198c0140b6b16de2db25b542b58010178031b432396fb17820490ab096ec2dae031035183e3043647ac8ca1177⟩,
⟨1146,0x19ba125826410007103081740a0010,64,0x11e623543a1932112001de49ab063d29f253ec9aa8dca2dfc42f07e509b520f05a94b2e161e2c6c4dbc8e111eb2ca65940b2a14502de45bf46118be72dda191c41896fb08f4236463681242ac204608a59158280205a0b6f14f02db25b546630cc40cd41a8cad196ec2dae03101f18bc11cb42f0010d8050⟩,
⟨2265,0x19ba1258264100071030814009a010,24,0xb0805f8323811b2df653f8092152d2ac204602b583e3178200405e0066b08f43310ad196ec2dae0310351821b⟩,
⟨4042,0x6d434de21d07c83781ae0c904c821c0e206f,11,0x341c67f8dca28d651b878296d72dbc5b64b6a9158⟩,
⟨5869,0xd37e74449622110e86801f20de06a030015009904382000e2061028013008003a,41,0x7e80fa4339481593b616a42d60b6790bc135041e08cb136f238447ac8c994501f94353842108440c921e8c69a07171422331810d80502dac5b78a7816d92b785bb0b6b917719882d78b6a965c⟩,
⟨1146,0xcdd092c13208003881840a0010,71,0x52e89ab0ce529f233a09aa884f10883728405880a1a681be438880790ef20c8c31a85d702fc161032396fb2dda5a94b0f16532ca0593cb2a16f216bc23646060c7509122f9c33586670cc811e872d001017802f041f1866a198815ac351812404365b58a9695612b4656f0b7616d70230452c8ac140102d05b78a7816d92daa03106630050⟩,
⟨1146,0x66e813208003881840a0010,43,0x17745f384500ab2116007005741160004037c887010d01f6840187630bae17e040c85c22d8623dc1f0149d226644e4847113d2738292c23d16c60d46049010d96d92daa54b4a9a15612dd85b5c0620118⟩,
⟨2265,0x6eaf37797712583e41d00d806082e013c09c04001c40d006102e814009a029,20,0x26f25ab86a716a20ef64d5c2c194f726fe4ea42fc8dc60b842dbc2ed95bc2dd815ac8bb8c6d⟩,
⟨5869,0x3757ac9cbb892c1f20da06a032418209e04e026410e08003081740a0020,23,0x3728b7b061c18ea17e433405c217fe17747978ec417f85140625115828025b78a780cc6198819a8ad196ec⟩,
⟨5886,0x1977125827813803b,6,0x2e105f90af6160c2b59177⟩,
⟨5887,0x34de1c807503a01b00cd0648318110087,3,0x4ed07ca0e48⟩,
⟨2265,0x34df9bbcbb892c1f20c104c821c10007103081740a0029,42,0x672883d26a84664b5296ae2ca65940b7f96ed2dfa2d7846c8c6d0d46452c8ac14012dbc53c0b6c8cc622ee39686a7077b10803540422075e2dfc44cc89c821b0f46350cade16ec2dae5b28b6a8050⟩,
⟨5869,0x69bf37607103781b409a03a,6,0x40807b919aa1f945b98d43⟩,
⟨1915,0x125830413208003881840a0010,62,0x672883d26a84664a2816a52d5c3f28b2996502c9e5bfc5af16ed181831d45f3866b0cc823646a80844108035383af077b2dfc39686ee03df233a0f808999139211c56f08a59158280205a0b6f14f02db25b546630050200c5b283d187420230350c23d1177198819a8351821b2b465bb0b6b80c4⟩,
⟨1915,0x92c13208003881840a0010,24,0xf721f7c405858b0c6a211032387790ec629183bd856b0d46086cab095bc2dd85b5c3d18742023003106a1847a⟩,
⟨280,0x13208003881840a0010,45,0x16ff1aa03968b290ddb2d485a9899f8b5e26505bb4a4e8842108818c889e87790ec62a449ce0a4b0ef61e8c3a116ca200c350c23d140122b005a008c0cc60d46086c02816de29e05b64b6a95612b785bb0b6b80c4⟩,
⟨360,0x34de24b0d483a018009904381c40c2051,30,0x73b90781726465c8e111eb23262bbc8a8115117a0594cb0e96612c525898b12821b165653c0b6c8bdd22ee331072d0f2e00a02e7c5d296d5⟩,
⟨1146,0xce8e6e849614006d83001620a904001e40e206102880e8040010,22,0x17b0d3f0fbe201847b90a7214c190c3238bd1136a0f80330119a26de521866303060ad63fe08bb8898⟩,
⟨1915,0x36fdac9cfe892c1f00c005b02000e206102d01600a203a,19,0x26a047488f21a34251c69a0d39231c2d085e893281ac833185b30ba1174a45dc6d216de⟩,
⟨1146,0x19ba12583e015209904001c40c2010,44,0x1c9c38c4577847a1c8645080b40f13252633183518b2b29e05584b7616d71ecc3b0c3bd8c2c19602f041f196d62d9604905a00da42dbc5b645d08e5a16bc2d985ee8f2e1780086c0280b9f174a0460b6a80c4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1878,0x6b273a22670bc05c028012806002a010007903881840b003a,14,0x3ab07c40e46284468307eb128c23dc6b20cc62db05b4cb6616de⟩,
⟨1146,0xcdd092c1f009904001c40c2010,32,0xe2e23a43ca8d1a1a6834e45a1075608f430b06d20cc602485b58b6f16d92daa551cab095bc2b925bb0b6b80c416cc2e845d2811807c62f04658021b⟩,
⟨1878,0x4421fa0fc04041f60f907403681aa0cd06482e8152099,6,0xa7d1364253853f4a301158⟩,
⟨360,0x34de24b07c830015209904381c40c2051,40,0x21f04a707ad14521d885bd0a280756250446388cd0bd1265038c46b20b5e16cc45dc662114b02d05940b0316542d4e593cb5296532d7659485e814012dbc53c0b6c8cc62daa456072d0050⟩,
⟨1878,0x11088003f00f907803a01c00d50668324180099,9,0x139929f250809ab135729fa51808a59158⟩,
⟨1915,0xdbf6c8c4582000cc03e41e00ea07403801ae0cd0648300132087,17,0x142724404ed8a56139928d651b89ab135721e243e07ad0ec41cb4452c8ac16a5⟩,
⟨1146,0x66e849609904001c40c2010,46,0x73b90781726465c8e111eb232651403bd87562d765a94b30961e2c0c5948b2996502c9e59505e8140122b011e87970e5a17800f8c66211771ac8331810d80502dac5b78a7816d917ba2d785b30b9f174a0460b6a80c4⟩,
⟨2112,0x6b244ce17808f0470100079034018407c03c01c008003e01d,11,0x266026c048b0926115430d057517ce24f84bc88f7⟩,
⟨1146,0x337409904001c40c2010,54,0x4380fb01cb43e74b2916a4267e50048ac0da4108021a043f05d70bf0240040c85c22d864ca047b83e0293a44cc89c908e227a2a449ce0a4b08f45b1866306a300a0049010d96de29e05b64a9695342ac25724b7616d717ba2d785b30b9f174a0460b6a80c4⟩,
⟨2265,0x34de24b07c036413208003881a80c2051,14,0x5e888f72334251c5778c411ac8331859580502dbc5b64b6a9177⟩,
⟨2880,0x1977125827813805b,6,0x2fc85c20b0c17882b59177⟩,
⟨2265,0xd37e6ec4960f8060826411008003881840b4051,30,0xb0611312ca846388cd0f9d17a24a4c47b8742128e1e6061608d91b483590663021b00a05b78a7816d917ba2d785b30b9f174a5b546a19177⟩,
⟨4042,0x6d434de24b11888903f00f907503601920c105c02a414208a,10,0x9b792821fae480c7ea14012dbc53c0b6c96d5⟩,
⟨5888,0x36a1ac912588c42500f906d033418c0c104c821c0e206102880c0052024,21,0x14501e523d9867f8ec30d4c4ca047b8bd1231c462c8c68ecb2dbc2f748bb914a1cb445600281636⟩,
⟨1886,0x92c18209904001c40c2010,65,0x6d902821ffc3b80e7c11ee2e4c5e889b5232846688cb936f2e0004e03af07a30e843f28b5296612ca2594cb2796541f3a50048ac08d916803cb872d00111bb80f7cb7f119d07c044cc89c908e2294331810d80502dbc53c0b6c95472dd85b5c5ee8b5e16cc2e7c5d281182daa0310b640d43200c5b2823d1177⟩,
⟨2265,0x69bf3760e0060026c100079038818404001b,21,0x7df0f8c190c323885c11ee163033809921a342670b6f16d92daa5584ad196ec2dae350cb650a46⟩,
⟨360,0x34de24b07c830015209904501c40c2051,18,0xb280dd71f3a05a07d80bdd16bc2d985cf8ba522b05004b6f14f02db25b546630050⟩,
⟨360,0x49609904001c40c2010,34,0x37207b90d481f7c363058b0c6a191c3bc87630f461d080b40da411b229183af0cc422ee15ac351821b2dbc5b64b6a95472ac25bb0b6b80c40230350c803047a⟩,
⟨1886,0x34df9bb13383e01a00cf06682e016009904001c40c2041,23,0x59507ce8fd425263ec03a10c410efc251c6d20d64198c0140b7616d72dbc53c0b6c96d51a864018b6508f7⟩,
⟨196,0x9904001c40c2010,35,0x2f4072d16521bb65a90b53133f280245603af1328293a44f48a50a91151a4e705258168200c11e85cf8b5e174a2d985ee811829e05b78b6c96d50188331810d8050⟩,
⟨280,0x19ba13f84001fe0f907a03a81920a90508264080010,54,0xa2890ec28dc3d689c41116230a45e05df931913504dc8a24144007c039247578f2e28563914b0616b32d425948b520dd11cb42f0062506601fa83fe08bb96a626aa5004b6f14ef2db05b4cb6616d92daa456069a0a112dac291c8a58bc107c604906580a4b⟩,
⟨360,0x34df9ba12588b43900fd07503a01b00cd064826410e010,4,0x21bc43b0b790e5a⟩,
⟨280,0xcdd04001fe0fd07c83a81920a90508264080010,29,0x1417265004606e88e5a29ee05a0b2916a42d4a4d548a594012dbc5b64b6a94ef1a682844b6b16d82da65b308ac0a4707c604905e00a4b⟩,
⟨1146,0x1a6f11088743300ff07c83d01dc0ea06d032418c0a104e826c132087,11,0x514076216fc1eb445f88750e5a2db25b548a59158⟩,
⟨1146,0x69bf37427f12586602000ff07c83d01d40e80648284132010,35,0x5144876146e1eb44e2088b118522f011e8625148626e45120a2003e01c923abc797142b22ee32c072d0bc02d445830b5316b32d425948b5213552db25b548a59158⟩,
⟨280,0x19ba04c81c40c2010,65,0xd5310823cac5b98cff19aa1a9899408f7282e11e809c06490f461c5c08c0b5e02d05948b5296a42d424d5472294f7280245608a58da42b78551cb6f14ef1b943718b7616d91a685b58b6b96d51cb42844523885417802f041f18cc600a05b60b6996cc0248086c6e78cad179e32b06570ff822ee292c53980c4⟩,
⟨360,0xda869bc4961f908003f41f20f007503801980c906082a4138099,23,0x435891e92bd21d84df48d0118e23164dbc9350f8f1fb43f507fc117722944dfca7b96a62ce65a28b5716a2⟩,
⟨1146,0x70036010007803041780bb05c02a0120040,7,0x290483d918d25904b908bb8a4b⟩,
⟨1886,0x7f02000fd07c836c17809b,3,0x4dec8cd1196⟩,
⟨196,0x4c81c40c2010,55,0x50900b4137d08f429588c70ecb0ebc5ab8b2116302d445a989aa94f7280245606ee0da407be4dfcb6f119d1b943718b6c9133227242388a514ef2dae5b5452316ca2d9204607fc0cc422ee292c6570cac14e632b46e780c42db05b4cb6601241ac8331810d8050⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨280,0x1b22d63892c1f00e906482a410007103501840b004d0180080022005,22,0x6840844199056f00d20c262dd835a4b6e0d3301344a3894792961a463318220856b19885b6c6bf14ee⟩,
⟨3007,0x1bd7cdd092c1820a104c82000c20580280134060011,18,0x2d503970bb619a033380832b46544c351856b19880044b61119c226644e47fc1177⟩,
⟨4042,0x1b22d3766e84960f806c83301820a904c82000e2061,68,0x11904cd4b188df61b925894797122d1a183c3ca158ce419bc3c4ca0b0d91026623c447b8c26027a026404d0d331a24368cb6e16ec177e2d7466306a3088215ac662114a002239686ee16c223383fe0b6d8d440c9644e406211332dbc35c06bf16d82da631048898c57233445dc93c936f15d84540595805014542a7089f021b⟩,
⟨5874,0xd916a6c4960f807483701b20cd065032415209c04001c40d40610180080022005,17,0x103c20442d245ac965b2bde0460948129227d44ee866304462dbc53b8b6c0c41⟩,
⟨5884,0xd63e9bb3a20f807903a019a0c105802a4132096045021c0f007103080e8060005,24,0x1fa64ed8a1394bb295c37187380a00075e020ca898d332dd836886d18cc60d46086c028044101884528b6d8d44⟩,
⟨3288,0x1bd7da86c8b37424b074036419a0c105802a413208003c81c40c2030,53,0x162a2ccc336082c8ce91a083cb89f20c26173c2e8460e0ba817cc17742b78397075e19a033380832b92568ca8986a3088203102b58cc42294377000896c2233844cc89c8ff82db65b60b6996de1882315c8cb919415d84540595805014542a7010d9177⟩,
⟨3288,0xd9169bb37424b07c03641820a904c82000e2061,67,0x39c067f03af1a18020c6e48830266a2388b1896251e1e3c4c6c888f1184c026869980991a245b70b760cd82df85bc87e512790d46110466203060ad6377000896c223383fe0b6d864c0c9644e406211331ae034d06b78d7e29dc5b60b698cc61a8844f8620911318ae4dbc8cb119415d84540595805014542a7010d9177⟩,
⟨3288,0x6c8b4dd9ba12583e01b20c104c82000e2061,32,0x2dd8026001e07ab0e88336062b8aec22a01a8c5958050088c11042b58cc400225b088ce0ff822ee5b60b698a2a153819303259139018844f8899821b⟩,
⟨280,0xd916b1c4960f8074832415208003881a80c204d0180080022005,14,0x33515a3185a5bb06b496dc1a66046094b0cc608825b6c6bf14ee⟩,
⟨4042,0x6d3b643a6ece883c81d40da06483041740a9050826c132087,7,0x3c88b13960c2c1249e4898914a⟩,
⟨5874,0xd3767444fe17004001c40a004d01d00c002200f,7,0x1f943dd084f07200eb8a158ba1⟩,
⟨5888,0x8c01e40f007503a01c00da06c03301920b705802a412c090047022010e006,8,0x3ac58949e690831f0e3c7c789966b⟩,
⟨5889,0x3a01b00c605c02dc152099047022010e006,7,0x38c4b12960403ac07707618f13⟩,
⟨5890,0x1b4ed3709f84960f207803a81d00e006d03601980c906082a4142099048023810e006,22,0x7251083295c39107970f322e0259ac7199328282c46387e51177229444f872d16db2db05b4c5150a9c⟩,
⟨5891,0x1babd9169bb37424b07c03301820a904c82000e2061,69,0xd4e107c4de067f14bb1bf03b0c72796252d644ca07910e62282c49e48cd119626de516cb8116f21a664dfc6d10dc6185a28001d7866a01062efcade15a32a265bb06b20cc6088c1104662114a1cb4377000996db0c9853b866c011816ba5b783258d44227c5b60b698a2a15380044b61119c226644e47fc117701880140351821b⟩,
⟨5892,0x3755a6ecdd092c1f00e806c03041760a904c82000e2061,30,0x19608f10132463462b06a30ad633108a500111cb43770b61119c1ff045dc028064b227203108998d122db05b4c5150a9c1a8844f810d8cc6⟩,
⟨5891,0xd9169bb37424b07c03301820a904c82000e2061,58,0x6e493351a180cb06130cde11e202685df8cf7013230b47278c5728b63c887310fca24f25c106998d121b465b70b81811816ba331835184410ad633108a500111cb43770b61119c1ff045dc02816db1a88192c89c80c4227c44ccb6f14ee1ae035f8b6c16d314542a7010d8cd8⟩,
⟨3472,0x3645a6e12583e01d20d806082a413208704001c40c2005,48,0x1942e846e50d90075831c461306681b8c30b450008440cd4020cae495bc2b46544cb760d692db858d8b030d3302304a4894b0d23198c1a8c028044119885b6c6a2064c0c9644e4062113e226635f8a7716d82da628a854e021b⟩,
⟨5893,0x8a01fa0d806a8334192099,5,0x10db284051849da90ec⟩,
⟨5894,0x1b22d7a6b1c33016008003f41f40e807003681b00cf06683241780b804c823810e080030814009a020,22,0x5c0905926f431d487c066b1eb42da87620bfb289e5c14b5716612ca45940b278e471e5c4f9072d0b87⟩,
⟨5895,0x69bb3a39ba08e0304142099030813c09a03a00a004401e00c,8,0x646174c2ed87ba0b540e401c706a3⟩,
⟨5894,0xd9169bb37424b0b004702200fd07d03a01b40d806683241820a905082641000610280134060011,36,0x24065c1873116062ca82e345cf170700b008a003a0b861988452889f16d82da628a854e0e5a1bb81930b6f03af01060044b61119c226644e47fc117726fe312433506a3⟩,
⟨5896,0xd7a6b1f37427f0b003f41d00e006c03341920c1050826410e080030814002200f,13,0xbfb2e0a177433596520b540eb4723838e28562e843518e5a⟩,
⟨5894,0x6d3b645a6ecdd092c2c011c08803f41d00da06c03341920c105482841320800308140060011,39,0x43788761629289c391079797011c664ca05b017082e0c46386248fca198c33108a5113e1cb4377000996db29dc5b60b698a2a153819a81d780830d460044b61119c226644e47fc1177⟩,
⟨5884,0x1babd9169bb37424b07c030415209904001e00e2061,50,0x7a98e471d9259acb2a16fc1cc449e49b797061a6636886b20cc6088c33108a50e5a00a03510a7716d82da628a854e17031b2033606ee152d2b46371850000832a261a8c325844100225b088ce0ff822ee193089c913301885bb089f021b⟩,
⟨5884,0xdd5ec8b4dd9ba12583e01820a904c82000e2061,54,0x994170101943cb86e50b9e1742306c5d40be60bba16a81cb86680cce2efc61696fc1b8c28001d7866a0106568ca8996ec0d4611042b58cc422945b60b698a2a1538396802800130c98192c062113e2dbc364066c00111bb85b088ce11332272086c7fc1177⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3288,0x6c8b4dd9ba12583e01820a904c82000e2061,61,0x8e121e436447ad0f1b1d92309804d08f12c0a58c47a98e47185a0264b1496252cd6595062b8f221cc43f2893c8d332e0834486d196dc2df83640b818d64198c1a8c223056b198845280088e5a1bb85b088ce0ff822ee0140b6d8d440c9644e4062113e226653b8b6c16d314542a7010d8cd8⟩,
⟨3472,0x358fa6ece8e5d84960f804001c40c203a01800a4040011,18,0xad095450cd402e804c0da32dd800f03d58446088215ac66200112d843fe08bb96db⟩,
⟨739,0x3647ac9d37092c18209904001e40e2061,11,0x34d068d0d6f05c63600a780cc61a8844f810d96e6⟩,
⟨3874,0xd646a6c1e40da06c832414c09904b023810e06102f81680a8006,11,0x2e787970ba803ae2fb08a90c4a2db039688a89150⟩,
⟨941,0x9fc0be00f,3,0xeb4a158ba1⟩,
⟨3874,0x3647ac8d3766e84960f807803641920c105482841320800308140060011,42,0x791119a29d82d801d685dd0b543c4c1cb88f111ee19a03338bbf128e444c6208cc60ad63310b698a2a153837700098d44227c19a8ad183af0106544cb7616e60d460044b61119c226644e47fc1177⟩,
⟨4042,0x3647ac7d3767444960fd07c03a41920a904001c40c205a02800e806000f,23,0x209466488f70fd01f944a887ba18940e7ca3694841af6517c42108442526348c6b20cc61a8856f0b7616e6⟩,
⟨5874,0x6c8f4dd9ba12583c81d00d8066030415209904001e40e2061,53,0xd0710a233246b78d741b9436c8a0b93282e023cb85cf170700b008a0b7901a400e82d74663114a2da628a854e0e5a1bb801400098d442a5a56f01d78dc61400020ca8986a30c96110400896c223383fe08bb864c227244cc06216ec227c086cb7302e3⟩,
⟨5884,0x36460fd07903a81d00da06c033c19a0c906082a414209b04c823810e006,26,0xa13937d295643e078a0f5a03b64638762120322625130b8296ae1cc45830b0316522ca059507238f2e1ff0452872d137f⟩,
⟨5891,0x6c8c4fc26612583f41d408003c81c40d4064028013c098030,7,0x33246820d7410762d0806516e6⟩,
⟨5891,0xd91e9bb37424b079033818209904001e40e2061,50,0x5d78851199235bc237090111ee5c0cb8387e80180174c02c005b0f7416a81140390071c0d305cf142b198c5b4c5150a9c1a8854b4ade0dc61400020ca8986a30c96110400896c223383fe08bb864c227244cc06216ec227c086cb7302e3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<93 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803b007400e401c0037006c00d401a0033006400c4018002f005c00b4016002b005400a40140027004c0094012002300440084010001f003c007400e001b0034006400c0017002c005400a001300240044008000f001c0034006000b0014002442a0008000e00180028004000600080008000 else 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033006500c8018c031006100c0017c02f085a00ba017002d805a00b2016002b805600aa01500290051009e0138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x17c02f405e00bb017402e405c00b7016c02d405a00b30164046005880b00e1a02bc05700ad015802ac05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c0450089011028000438086010a02100418082 else (if page<4 then 0x20003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06480c8018e031806280c30184030406000bf else 0x288050c0a10141028004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131026004bc097012d025804ac0950129024a05fc09181220242048008f811e023a047008d811a0232045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101))) else (if page<8 then (if page<6 then 0x318062c0c501890310061c0c301850308060c0c10181030005f40be017b02f405e40bc017702ec05d40ba017302e405c40b7816e02d805ac0b4816702cc05940b2016302c405840b0015f02bc05740ad815a02b205600ab815602aa05500a9815102a0053c0a7014d0298052c0a501490290051c0a30145 else (if page<7 then 0x39607280e481c8038e07180e281c4038607080e081c0037e06f832401bd037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d else 0x40a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef96fc2e04077844501dd03b85c040ed81da03b207600eb81d603aa0750b800a0b03a607480e881d0039e07380e681cc)) else (if page<9 then 0x48609081208240047e08f811e823c047621c8385823a047218ac11b8236046a08d01198232046208bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d00a6087010d021908ac086010b8216042a0850109821204220840107820e041a0830105820a041208201038206 else (if page<10 then 0x5080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009b8136826c04d609a813482680ef80998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c049609281248248048e09181228244 else 0x58c0b1417382c405860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05320a6014b829505220a4c149029605200a3c147028d05180a2c145028905100a1c1430285)))) else (if page<17 then (if page<14 then (if page<12 then 0x60e0c18182830406060c08180830005fe0bf841802fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9817282e405c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7 else (if page<13 then 0x68e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c54b83831406260c481888310061e0c38186830c06160c281848308 else 0x70e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348)) else (if page<15 then 0x78a0f101e183c207820f001df817e077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075a0eb81d603ab07540ea41d403a7074c0e941d203a307440e841d00fca073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388 else (if page<16 then 0x7fa0ff01fd83fa07f20fe01fb83f607ea34c01fa03f307e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f9009203e307c40f841f003df07bc0f741ee03db07b40f645e000c4196008e01ec03d707ac0f541ea0bc107a619801e90f6907a20f401e783ce079a0f301e583ca07920f201e383c6 else 0x86c10d421a0433086410c42180128085e0a68217064b085a10b0215842a085210a02138426084a109021184221e442efc2108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff86c8003c))) else (if page<20 then (if page<18 then 0x8ee11d823a847408e611c82388470118211b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115422a045308a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437 else (if page<19 then 0x97012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23c8478 else 0x9f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9)) else (if page<21 then 0xa7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f9 else (if page<22 then 0xaf015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d0539 else 0xb7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c4858811b2161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd0579))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xbe817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d52de217502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a049c42005c40b8617082e085c00b7e16f82de80670b7816ec2dd05b9 else 0xc6818cc31906310c6018bc317062d0c5818a831486280c4e189831286240c46188831086200c3e187830e861c0c36186834006190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f5) else (if page<26 then 0xcf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a433406670ccc199433206630cc40548330865f0cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064e0c9a192832386460c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b0635 else (if page<27 then 0xd761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a08340867f0cfc19f433e067b else 0xdf61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc))) else (if page<31 then (if page<29 then 0xe781cec39d07390e701cdc39b07350e681ccc399073107e41cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e0a1c5438a07130e241c44388070f0e1c1c3038507090e101c1c38307040e061c0838087000dfe1bf837e86fc else (if page<30 then 0xf001dfc3bf077d0ef41de43bc07760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af86490eba1d703ad875a0eb21d603ab87550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d else 0xf7e1ef83de89330f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c10781)) else (if page<32 then 0x10001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f283e487c80f8e1f183e287c40f861f083e087c0 else (if page<33 then 0x10862108420883f107c20f441e083b14a620e841c8838106e20d841a8834106620c8418846f105e20b8416882c105620a84140827104c209041188211040207c40f081d1038206cb79881a1032206040b88151028204c40908111020203c407080d1018202c40508091010201c40308051008200c4010801 else 0x4ce220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc093087110e021b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b65bec42c885810ae215842a88f810a621484288850109e2138426884c109621284248848108e21184228844)))) else (if page<40 then (if page<37 then (if page<35 then 0x118a231046188c2118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c4448888110e22184428884 else (if page<36 then 0x120c241448209031204240448008ff11fc23f447e08fb11f423e447b88f611ea23d047988f211e223c047788ee11da23b047588ea11d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d811ae235846a88d411a6234846888d002e0233c46708cd1198232c46508c91190231c463032c else 0x128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0932126224c0497892e125a24b049509291250249c49309251248248c49109211240247c48f091d1238246c48d08292ddc246448c0917122c245448a091312242444488090f121c2434486090b121424244840907)) else (if page<38 then 0x130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947 else (if page<39 then 0x1388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad13585bb44d589aa135226a04d394fe134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987 else 0x1406280850089ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf0c985bf84e709cd1398272c4e509c91390271c4e309c5))) else (if page<43 then (if page<41 then 0x148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac515015c145228a05138a26144a28905118a2208f428845100a1f143c287450e0a1b0528286850c8a18142e285850a8a141426284850888221420283c5070a0d141828285048a08140e28185028a04 else (if page<42 then 0x150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac4748a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba21bc52e0a5b14b4296452c0a552dea29505290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41 else 0x15802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81)) else (if page<44 then 0x15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae204602b845700adf15bc2b743278adc15b62b6856c8ad815ae2b5856a816a15a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac1 else (if page<45 then 0x167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe else 0x16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b080ca16c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a1082516822cfc59f016d)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x17782ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c else 0x17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a24ac5e20bc317845bbc5df0bbd) else (if page<49 then 0x187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe else (if page<50 then 0x18f031dc63b0c7518e831cc6390c712df45bdc6380c6f18dc31b46360c6b18d41f2c6348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8b4018a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c62116f81882310061f8c3e else 0x196632c86588050043632bc66c0cae195a32b017197032de432ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c79))) else (if page<54 then (if page<52 then 0x19e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4 else (if page<53 then 0x1a6a34d06998d321a6234bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf5 else 0x1aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d36)) else (if page<55 then 0x1b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d76 else (if page<56 then 0x1bea37d06f98df21be237c06f78dee1bda37b06f58dea1ee437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba45be46e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db7 else 0x1c6837447198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df6)))) else (if page<63 then (if page<60 then (if page<58 then 0x1ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e5bfc7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e35 else (if page<59 then 0x1d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e74 else 0x1de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0f6c1d6e3ad875a8eb4)) else (if page<61 then 0x1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f022dfa3c047800eff0ef63bf877e96f4102c3bf077d8efa0b503be477c0ef71dec3bd477a0ef3 else (if page<62 then 0x1ede3db87b68f6b1ed43da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a0eee3ce479c0f371e6c3cd479a0f331e643cc47980f2f else 0x1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea2eec7ba0f7305603dc47b8026f))) else (if page<66 then (if page<64 then 0x1fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf else (if page<65 then 0x205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff0 else 0x20de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030)) else (if page<67 then 0x215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c88389070 else (if page<68 then 0x21de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0 else 0x225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b2214442488411072dec4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f0))))) else (if page<81 then (if page<75 then (if page<72 then (if page<70 then 0x22cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f2de053f4b82914e229a45303ab0a56229645288a49148228e45188a28f8f2288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc0b40a57226444c4898112f else (if page<71 then 0x234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7875e231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b41167 else 0x23ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6)) else (if page<73 then 0x244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e6 else (if page<74 then 0x24ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226 else 0x254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a09339266))) else (if page<78 then (if page<76 then 0x25ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6 else (if page<77 then 0x264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e6 else 0x26c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a30645268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326)) else (if page<79 then 0x27484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b31365 else (if page<80 then 0x27c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a5 else 0x2848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e5)))) else (if page<87 then (if page<84 then (if page<82 then 0x28c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca131425 else (if page<83 then 0x2948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca331465 else 0x29c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a5)) else (if page<85 then 0x2a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e5 else (if page<86 then 0x2acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a941527 else 0x2b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab41567))) else (if page<90 then (if page<88 then 0x2bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a7 else (if page<89 then 0x2c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e7 else 0x2ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b141627)) else (if page<91 then 0x2d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b341667 else (if page<92 then 0x2dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a7 else 0xb7616eb2dd45ba4b7416e7))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 6, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5894) : wantedMask i=outRhs i := by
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
    · by_cases hh81 : i<5184
      · by_cases hh75 : i<4800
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
        · by_cases hh78 : i<4992
          · by_cases hh76 : i<4864
            · have h := outPg4800 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · by_cases hh77 : i<4928
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
          · by_cases hh79 : i<5056
            · have h := outPg4992 ⟨i-4992,by omega⟩
              rw [show 4992+(i-4992)=i by omega] at h
              exact h
            · by_cases hh80 : i<5120
              · have h := outPg5056 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := outPg5120 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
      · by_cases hh87 : i<5568
        · by_cases hh84 : i<5376
          · by_cases hh82 : i<5248
            · have h := outPg5184 ⟨i-5184,by omega⟩
              rw [show 5184+(i-5184)=i by omega] at h
              exact h
            · by_cases hh83 : i<5312
              · have h := outPg5248 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := outPg5312 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
          · by_cases hh85 : i<5440
            · have h := outPg5376 ⟨i-5376,by omega⟩
              rw [show 5376+(i-5376)=i by omega] at h
              exact h
            · by_cases hh86 : i<5504
              · have h := outPg5440 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := outPg5504 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
        · by_cases hh90 : i<5760
          · by_cases hh88 : i<5632
            · have h := outPg5568 ⟨i-5568,by omega⟩
              rw [show 5568+(i-5568)=i by omega] at h
              exact h
            · by_cases hh89 : i<5696
              · have h := outPg5632 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
          · by_cases hh91 : i<5824
            · have h := outPg5760 ⟨i-5760,by omega⟩
              rw [show 5760+(i-5760)=i by omega] at h
              exact h
            · by_cases hh92 : i<5888
              · have h := outPg5824 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := outPg5888 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5869, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank27897) j)) : ∀ i<5894, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
