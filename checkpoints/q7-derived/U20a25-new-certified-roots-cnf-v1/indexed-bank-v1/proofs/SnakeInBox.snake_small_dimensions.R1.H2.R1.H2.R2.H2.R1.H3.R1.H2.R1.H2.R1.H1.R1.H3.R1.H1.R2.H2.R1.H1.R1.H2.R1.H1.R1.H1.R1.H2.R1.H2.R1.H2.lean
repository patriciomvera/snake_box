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
    let pair : Nat × Nat := if page<93 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x318a0180411f180503019c2f8502bb018004062eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907031b02bb019609021f20011e0903378208291304032d01e333be0f0918031d10090402e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b012eef03aa080f7a05021001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,550) else (0x8042511070504030c09030425040c030309070133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a033383224f1329100421080201af143c031e0502318a01804020181803050800,499)) else (if page<3 then (0x1c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c035b30fc02d30f2020290f0709141d0c0401c30419030402ea6703050702070917110a04019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c06020199600f09070928070501e333cf18600f0907072307100b0401e333cf186f0907072a0709050a0c0204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a04251004036f1009170a0710010209030c0c01071c0d0709031f070202e9019d3290281c0c102729020a0b0133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f0309050800,608) else (if page<4 then (0x19f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907033192743b180404359919780f0702100807191f0b0236da0c44030336da0c35030436e605300f1c050232c542021c57072918180c050b00,619) else (0x30fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e06020708090315031d0c080202850804032d080705080201c01f190703021f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc260918060430b501b1100f091206071909034331d9021c1f061a0a07100a02318a018040200f050334e9447c0f2808030e08045c02fd31d9780f0910170a0707090c02328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040332a55940241b09180318090103d931d91820250b1f100719180905160e01039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390714050900,605)))) else (if page<8 then (if page<6 then (0x404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f1805032d33a402840838410e010207180b04030c090315050407080a0f08071907022eef01d20199054b1f090709170a0332c62f08060201a0060433c6280f062208112b0801019c2f8503bb100f09071127090232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201da071f030403050202021b06045b30fc02cd027c071f020f090401d60305021008071908035623018703045b34b8020634a83d01a2030501c01f081104032c01b4019d31d918055b07080907290c0403860d01020712060711080a030187029032d57a3a050401872f34bb02640708241607070b0231a93001873a07010624080130a402df3a0302040c343001110b022d33f901df120e050301af1138070321050700,635) else (if page<7 then (0x30030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0132ac2a56402a15090810090a0201c0201807040201c020020401cf111e030301c038020401e0180601110501018037190c0616010609090402d75028060105040612100a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e010702041420080501910f09181a0607051c09023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f06111108182201820901018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a18040849090136de080c030336da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c0440050400,588) else (0x100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f1101070710090434a60b08020e0209020408180806020b0f0301e02ff03302d90206020806020c0308180808090207130202d21920070413060302de06231005090603019b01ad02082908080806080a0302e30f020710120e010e100b070402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503070402be0206020806020c0312070713060206010181120133cc040708020e02220d030d0b071d065e100101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c030080721060600,439))) else (if page<9 then (0x2cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b62318200404019d32e00907110f070a07180a022d31d301b81f09100f3a08670a0302e9019d5a2eac03cb300f110804019d5a2eac02bb01c0160a10080336d701086001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b0101e019040205050707010a290609060516070201c020100f0306060130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e32201801060f07022d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e107070907120701300102202010070400,553) else (if page<10 then (0x33df01dd0206348301b90206348f01ad020601a7080623040501af300811040401c001060f03020430050501c1010633c6404510052f0605348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f20090117070131e628180f11030409030902328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0201906050c080800,575) else (0x2020020204a201036201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100f077d0502400103200402020202040301201f020231e8470204300103610104100f0202380701090400019e162ef002a36818180a15690a0161480c0305073507420f0f0b022d33d901d9020510080741090101e0100807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f78040201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af14350303019d31a9724e2e0504019d31c001a00907110f070a090330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a8040201972006022d33a95001a80711100f20090333ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c1261107051c080700,471))))) else (if page<17 then (if page<14 then (if page<12 then (0x22010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d0103860d01020203303008013598137e0e01070218160a260b01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136de1110080719060336ef1008070811060336ef1008071108060336ef10080712050401b7091f08090107071f09013192740c052a110719110902594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702379903041701020c070236fb1b0a170304080708012a060903020418060a09000180010132a91d4203021010020218010308084003012001031001b32d080709071101201e023e0d0120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083808090400,452) else (if page<13 then (0x33d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020503028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f00206018070020601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a0702038c0c41030436da113c030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a02010903050901019d17319e5b200838120213260302030e0101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b844230b0400,487) else (0x18060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111f180704423e601f060b0f0a080435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18380c0800,412))) else (if page<15 then (0x1c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f09182009025c59019d2f8602ce050f2020290f10070a160a2111014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0e0800,405) else (if page<16 then (0x30b61801a83f0a0806090f09010180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d040336eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d33201807050311080032af01032eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa081376050128105103012eef03aa083e4b05012c01b401f831a60304290713383e0b012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f030204380601019c2fd0402402019c06081010030c1110070b06483013012eef03aa085e2b0501500a262604022f8602f01b0f0869062a080104872f8603a9096127060132ae01801f0819480820080103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c020418100a00,580) else (0x40438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e3380061277050233cd01037131e67a030333ae4f02033392023b0303019d2f8603ad022b400602202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432914f02047032d63737040334ab0104019d339007092005015b5a01b42eef02d308171008180808191f11201002049d2eef038a2008191f0908031d0b0201f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a020330b801c03f0355050320200202200103101010030159019d5b2eab02d3780f1027090502e9019d5b31e61f0918160a07090f110d00,466)))) else (if page<20 then (if page<18 then (0x3a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070132d93303d7280b0617070236e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d129030320010310080202020638110400,499) else (if page<19 then (0x38010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e31804031130140700,457) else (0x2eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c01870602170900,464))) else (if page<21 then (0x8043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f0430180180500,470) else (if page<22 then (0x3c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e13040220043c190400,403) else (0x1f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401073040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060101b431db20251b07081041090230fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f021b0700,435)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x30b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a080130da0c0180052a11031d08022f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f020634c2550b1f09080f030608110b0240010320020202338f601f070a0729070330e201ef5a02019c0711072302041801021d0f003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c030306380601019c2f8502e33f1028070911340a0101e01c03030e050201e01c0309040301e01f020501fc03030608301c0700,512) else (0x1807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c0030532ac0107019d31910180403f05043191552b400f300a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c030130e31b03d1190202033b0801200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c060235af019b200a0711060140010302100202080810030120200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fa8018a01c32004170a780801338201be054a73050130b201bd06242108701e0800,515)) else (if page<26 then (0x4004020202021c03010180010340081803010180010340100202020e0202040c020208081021040001f831c010010608061103030b01a90c0102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050201f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a0201b543319742021c1f1108032d33e9601f030e07290801019e2f85028b5543283f070230a3028b5553180f30070231d702da063a191828172109010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a0801713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050231bc3702b7030732c4690282030e2a5030080302be30a102d31e0110301918070719110d020180403f030401c7041c18030e060232c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c0334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040810200800,592) else (if page<27 then (0x37040c04080703020c640a0136de0d07030403941503180425060135ba044045040434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101105022d3298019901f007080504180903200c0136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f8602ea054a0a264007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f030320200202432ead01b201f8073808182009010180010340021e03010180041c210400,431) else (0x3381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c090101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c01023808020204040201400202250400,321)))) else (if page<31 then (if page<29 then (0x30a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b26620801019d31d202040d0204010d1709300c0231c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c050330d002c42107171106033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132911868030202d231d70f222807123f08180a0131fa1076030232ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c030232a93d3112040133ad0704057b050233b8010432d7350e720e050101e301f72f8503a32f0809072011080b0132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a0204280600,503) else (if page<30 then (0x36d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a030333ae4f0203019d2f8603bb1f4005020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a0702019d32e002043291183737040302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211906022f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b10f012001a10501018731fa100302019d329007090189050133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a302040180280600,462) else (0x1cb2ed803ad70040201b430a302f210306b0602338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b377030334e57202032f34bd026b1005022d35b0020331d90187020334dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe010433df010535b20e79030434b9010634a90e7801070140070110010308023e030131d901870803030233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c20290400,427))) else (if page<32 then (0x32d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f03015a2e31ae01e0100f09011604330c0c01338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131ba021e740402018633d20c1f1108071f1909030c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d02027131e601bd03027131e030100183022c0700,425) else (if page<33 then (0x1f106080306050301f00f05030401ff030204040332f37c010e070218070201f00f050517050235af7c0f0903152007012d01e331ce01f0040635ad7e0f09040432ee08790f070218011f09012d01e331ce01f004067131e66b0f0918060301f00f0903150306022d33b101f00f091801021d090101f00f0622040233b301866a0e01051c071909011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f0402019c2f85028b5810200f08081101071f0d032f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e061c4e220e1208022f85028b0180401f20030e0801019e30b208565f0625160911063f050c0e0102bf30861b02cd7e06090918160a0202bf30a101bb0192060e29020f100f0901070f07020e0a070f150230e7019501fe01090711010e070a0201e55a30861b02eb06011305090807090f0901070f091810060a17012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a08024330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f0300339001802e0300,586) else (0x2bd019d2f8702e24f2810300801019d2f8603bb1f162a060102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f070101b4019e31e6101a060a100502121629170e012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c330603019d2f8603bb030402e05b1f0303019d32b810180403318e07090f20091916080332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070132bf3e090f090f0901182f0f0b010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b070133c43737030235b208061032301e20080201f831ce184f0403019d32e0020432ca010433c60105329118373007050230861b018b01c3310b090810210e022f06090f0101800103400808030134a217092048380a063109002d2e31d902d10e340e28510901019d3191581018080f0808110107500d0101f00f03020438060101ff0603073105015b33b301866a0708060433b301866a0906031e070201f00f03021c0502018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b0306052d33b101f0030731d001856b01020c060401862d31d32001c7090f110f120f010707080f040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f03061820300700,560))))) else (if page<40 then (if page<37 then (if page<35 then (0x31a501b1370810050409330707090711070331a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219080332ee08080511191107090f0a470a0d01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a0605012d33eb01800d02200e3b080401804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da01082fa002ba350a0e05052ee902e73f1107090712560901019c32904f030230a103a3020333ae18370302019d2f8602f04b0403019d2f8603902b1f0502019d018831b0030431fa1710101840060110023e03011004020202023c03011008020202060202040438310400,472) else (if page<36 then (0x34b96b020b013506032e35ab027c07050536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f0601101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060231d702e00310080720070431b601f803030f050401a33f070710050331b601f80303120d0603019d31d807080210171808080a0302b803152a040501cb38071704042e32d410111905061e21070704053f070304090712070201b718290601210f0702019b1c190703170502080a0a0201c0380728080502182006010512010908070a0201c038072e020502101a06010e10110151360a00,523) else (0x34b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c07022d33a901ff03052f33ab018d720819060334a20f31480f05040199070701071206035c2d33a901807818060434a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070201f83197220707070b020319070810110f0f022d33b17a7d0404111020380f10120e0e0234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e01350104370a00,578))) else (if page<38 then (0x2b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705032c5b32cf01f804065b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d060101990707080120060234860188056b07051c070301f807140d0f11060133ab01800e6a0f070210110f0a0134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06380a0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f08012d2f33cf081a025416092a0a0135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334ab08066a161221370800,507) else (if page<39 then (0x31b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050131a9018d01a6300a040c0f09011604330d0101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb40710302019e329118280f21030d060901019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d07012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a071020380900,524) else (0x33ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220203b0400,460)))) else (if page<43 then (if page<41 then (0x1df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f020501050c101d030e070302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a26190702010710090202ce040f0f1a18060301fd16290502110960080134a2070e221917060233cb0103019d5a2fdd01f9080502030306082b031e07080202a4161019070a15070302a515101905020a100502590b0101f72eac018b0284040f090405570a012e338f0818040230f301f9261907050501991629050202180f080232ee152a1810085107011001b0102f0501031018500a0132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e10040301b40101f62ecf019001cf290711480a0102e608080511190a0707090f0b03019c31d808060a071008180907080a0d022f8502ce040d0229050c080702d30e0a0711070a070802d306080a1807070307070907110d0330a126018d01980102050816011f0a0709070f05075d3004018d151019070208100502080901471201019d2fd502023801c003041f021e020711263a100101ff030204083006013291552b030101e25b019e2f8502d2073c1d190f0808210d0101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808303f0400,631) else (if page<42 then (0x34a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab01ff03020330070135b2047515040235af7c070e04022ff602cf7c0c092a0601463e7b122a0901060b10160711270e01021e0202041c020208180202101020030101fc03030618050235af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a060134c9070f020707190701019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab02072d33a901f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af01891214040201fc030903150f0c070134a2110f20411f060333d85101930418050233846e041f04032c5b32cf01f8071107071109022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f0302040870400800,514) else (0x18001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b22401830410800,370))) else (if page<44 then (0x1b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a502025b34e5220180040133a106122a6f05013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050101b5338310200a07090502120a0231f0018801b608330e21013f090132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c0701368b07280709050201b4025a2f6e2f8503b211080f0907190d01124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d5001261009090101e25b019d2f8602d2070a28171021071011080f013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800,413) else (if page<45 then (0x1e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd0273040335c04237030301e432f31f200a0709071101160b030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b97801070120060133c8160a08711f060110010308021e030110010308041c030101f708060a1805011010020231d101fb0735095706031808020233d4130186030334d001045b34ce1f030334e801045b34e60204348e010435b2010533cf0197070110050102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081808490400,374) else (0x10010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f060130e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc0816021306012ff13302ce05087016020702070c4c0d00,479))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x101002020e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070101f00e0105410206022d30b51b018301ce12100f4109030f050119040633bc06110416100f0901390a0130b71b018301e0100f41010d2c0a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012040404d0400,392) else (0x349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040030e1785028040432ae290186320807180a070f061b0c0101f00f030204050201f00f060318050101b42ef002d22d0c171013060f10110c010180601f0302040850080003af01804f0300,401)) else (if page<49 then (0x8100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200,363) else (if page<50 then (0x35a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202080810030130f73001c704041110010a041130270d0201e130a4018301cf2104070408090f2101260e0260200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eac03ad024104012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501349501042f3493067a06050130c7303001cf1f0d0420103804035a0d000180010108021e03010804020202021c590400,419) else (0x35ab027b0804020206020204041803012f010307280202071216030201b401b42eef02d3371810190f0902020e0202040c02020801035a5b30a3038a040601b501b42eef02d9240d28070501b501b42eef02d90a100c0b1810190708100e01048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b600400,518)))) else (if page<54 then (if page<52 then (0x80102041002010e01012d31ab01f00f0a06313310090208010201f62f85038a180907080a1609030c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c610400,354) else (if page<53 then (0x5935b702012d34e702022d34e502022d34e30180030131d101f80e081002200f310e0a0134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c020437090201e533930221070709071101160b022d35aa02032d35a8020334e57202032f34bd026b04030808080301100206030110040202020204030101e333cf0e790403038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c204710650900,434) else (0x3dd2ed803914604010801010401010273020035e1010101e134d50201358d01022d358b02022d35890180030102983f0402142404081e0901018901b532f3070810200a0709071101150e012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07002d35b602013481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b0200,409))) else (if page<55 then (0x18319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090134a301021211051e1b01230a0131993401fc0102241d2102210a0134a30e08120f12070721100a0134ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a390204780700018001010206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a2670301349e01032f33f10261730500,446) else (if page<56 then (0xf0707050b030806080205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f050507100106070232f6050a0e06010c20080602130c0101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050130fe02d20f0a05030b0409080f08190d0202d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d604027c047b0700,471) else (0x2202af11010f3f0603070708021021060502c9010802bd01081001b01020010e1007035b32af019f1f04052ed7019a01b807183a06040198019f07180406070708020707023808042f8501b301c01721050401cf0108019801a60208019f1802201805045b32af01b707231706041001c0020701a618022804061001b0300804063e010701af290a030701b6082c0308038606011b07050706010708121707030707090709030703021a040803020c0e021e1a070502840e1122040602d7021e0218050211080201e11707050c05025b30e11b018301ce120e020f380a0301e019060533050330e21b01833801a503100f2909040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a08031612170307071007052f8502d908121e0908070612120c0307070907080401c4230d130a1005020809031001d010080a0706032e070a0301a708120906330604029f380705041808050909020f05050f08071b08080806080c02319601f008071805042f8501b301d728080207070211190e07030601110803051b06011106061a080612200601060b060302b61e122104045602eb0e01091006040e080703020e08060101870a00,560))))) else (if page<63 then (if page<60 then (if page<58 then (0x1c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f0503200b020702b63707040507030503070a013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c080302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030802100f07032f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de02100803060401e01009020441060231a701de02100b04033e08025f010b019907070802100f11300902018801b608021f020f0f080301c0032e030401b728080a04045001a807210f11010e08030106120f28050401910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170101870c00,509) else (if page<59 then (0x1b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f09100f05053801ab0d0b04191007030f05230305190f20030419010702be0809090f05061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a20111006045b01f72f8502d20f41060502e12002062efd02cd2008040601b2019b1311190b060708052f8502df1f0c1103040705308a01c0200804030907080302ca3f070307100106080301d70a1a04040302ca460307110303070331e80e0209060f021d080401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e020801870400,517) else (0x19f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a61803065b33c7070f0907022f080402c9010602bd310e030431a2070f12280505101117030502bf0611020f0811070501e920020602d00902080810020f1108060502fa010602ee0106100f12030632fa081002170a06063801073f030703060c1217070307070704121e0307020509070301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a050212090130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07015b33ce040b020e113008030185019f07183a0504019f2237030407111335040407050a212907050d01870900,452))) else (if page<61 then (0x6024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba150901112706020c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0070909040402a7150a08060503110c0708043006025b319702bc0c0c02020f080401ff0a0e0a07052b0702019f180c142805025b31f72c68019f09060208090a0409270e0207080622081117070202d108061230050330ce041d0860019f09060a0204060704091710032d33d007080210210e08032d32fb01c038040432a101be2119040401cd01db070305070f211104060e10019f3b06010707080301f107030410050201f10707050b050201c807180139050301c901076001980711103806030185019f07180436071201870900,534) else (if page<62 then (0x31f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707031001b01028070907110801321404030a041007011801a83f05040107070504090f0c01050304030e1f060301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72402041f1a030201091504080302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336090231b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d1003041f110c0309040f070301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a0703301d100304050402f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d07020f29070806030b0101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e024001870400,530) else (0x40020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b0316070401c103111020040807042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c060102ac3f0901070106090802182703020c07050418090101d90801060509130701110c070804032d070232d801e00e0b06052b07025001af120620110710080201e3028d432ec70830025e019f0f21290c031b6b1801ce120703021303260b03028f432eac01b301c00505432eac23019001a61a2018071101880b00,508)))) else (if page<66 then (if page<64 then (0x19f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac0730030402ba29070908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0102bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c0301103002022010020238081001890400,458) else (if page<65 then (0x400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301cf18020601e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410f06018b0600,400) else (0x10010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e018d0400,356))) else (if page<67 then (0x10041c030107140d0f08180602400103019d31f62a0303100103019d329709080402071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb0105111f1d0304030d070232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e0100c03030604019008001e01030e0240030120043c018f0400,455) else (if page<68 then (0x3c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080120200202018731fa020301f72eac038a03033010020233ab070920040101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240041c01910400,369) else (0x1e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0106110a060111052b080101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102ca0106051c01110a04060c060a0d01241d020109120109080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e0101100101380801950300,398)))))) else (if page<81 then (if page<75 then (if page<72 then (if page<70 then (0x31d101f807050c0e410701349101031808020233d001045b33ce1f030302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060132d801e00e0a07052b070101fb04031520050201ff03052808280601210801ff0908080b080409270b0130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d2005025b319702b702030a0e0211120a02021e02010201f6020104180b150b1d0a0101e130a402ce040f0e130818090210010202ca0f0622190710070101c01f1907030d060102af281904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd04182024060201bb061f011e0502018b0201c03d0502040602110a0202a1030901033806090c0902400103200404030101e130a45201f9030409060a140308180d030f0131cd0401fb04110c1b26080201b90720030401c01907190602060101bb061f1f03010199070001e0180703023c01980700,456) else (if page<71 then (0x202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101fc03041e1f210601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b703040107094801990800,394) else (0x29d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac0102200202019d0400,420))) else (if page<73 then (0x2bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f03020418070104111017030e06020703021c1703020c0802018b01c1023c090503018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b35019f0600,431) else (if page<74 then (0x1f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c138040301a50500,339) else (0x2ab01070140050110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e070134e301032d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090102b0010732ab01f8070708122107020201020199070f1220010e0701291001ec030d170409100406090c016f31e04003020838020230100202019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e2001a80700,433)))) else (if page<78 then (if page<76 then (0x3e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe0109182005016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01014e0201fc0104142b0d08013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a171010050202a40a030f2005100701339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be0107014001a90600,392) else (if page<77 then (0x1f8060121040201f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301301001af0300,382) else (0x1f903031e032006014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e070301990707080207070220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e111108015b31cf01f906110e0217080201ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f503070e33050101f80601113001b60600,502))) else (if page<79 then (0x1fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc0201212001ba0600,418) else (if page<80 then (0x2020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a01c10500,320) else (0x101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a81003022d34b202032d34b002030808020201e333ce0f030334aa010502b70708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec0920030208180202101002021001030808080301200103100206030120010310040401c90400,318))))) else (if page<87 then (if page<84 then (if page<82 then (0x60201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b1401cd0700,320) else (if page<83 then (0x2021c0301020602020404180301020e0202040c020208081001e1040034f301011c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080201d70400,354) else (0x20802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034e301013381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d029132fa0c04025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e40500,307))) else (if page<85 then (0x1fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c01ef0400,296) else (if page<86 then (0x1d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d0200,276) else (0x1a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c70200,278)))) else (if page<90 then (if page<88 then (0x19c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a802e90200,278) else (if page<89 then (0x7701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a003890200,271) else (0x6101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c03a90200,218))) else (if page<91 then (0x3701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d10200,214) else (if page<92 then (0x18701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb0200,269) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200,30)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5894 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5894, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨472,0x3647a6ecdd092c1e40e806c030415209904001e40e2061,35,0x4a4c737138a2cda07607298cb4196633488af0e661bca32f000a03a81b9e0218040952c0d4e10d022500122db646d88041190139645308a303d82e0a454465d96ff⟩,
⟨472,0x1a6ecdd092c1f00c104c82000e2061,59,0x1fb87f887b91c7823001cb88eb108025286910c4d29bc5350a44149f28f407601cc0427196a373c043066f01025754ade152c2e0a36b4b7f8cb90e8e100421a09cb1a9c35b8a750cd20d4e11281ec115e22a20048b7896ec14522a6c7330de52db646d88a3114c197640208c80cbc⟩,
⟨920,0x37afa9dcdd03801980c105082640f206102f81740b4005,7,0x188c2d88be90bcc06685b096f2⟩,
⟨1025,0x1ac9cdd092c19a0c105082640c205f02e816809a03a,7,0x185831285b116e62db82f30b8a⟩,
⟨1063,0x1babdbf6c8f4859d112586d81f00c1054825810e08003881a80c205f02c013005c02c,17,0x134f1ba623745a08d9a1e4a30a03da88f11a4a250069f0d6e19a45788b828dad⟩,
⟨1558,0x3592266125836c0d606102f81740b404c,10,0x5f485e8175816b05d2862516c646d08c80d43⟩,
⟨3251,0x36fdb23d63e90b3a227e0d485e01fa0fa07c03c81d40e806f037019e0cd06503241780a604b022010e080035816006e006,25,0x9891b30254c9c9945125d0531c6a493d11d102e847d201d017803cfc9ff96fe2cf458f8b63963f2cd8590847d0dad⟩,
⟨3252,0x1ac9125836c0d606102f81740b404f,5,0x5e817d216b05d60621⟩,
⟨1025,0x66e84960f806c830415209904001c40c2031,82,0x4a314511966531c7f993d11d102e847d201d01e7e4ffc5d18cb41e4a4d08b6c08f10c2c109c20089b023684e284e711ad15e244908b4916a165a4544b7896ec14522a6c73300142dde57886390c7c073019b43360c2e0cde56f022506a71b5a5c14b78001219a04ab4b7b950b084610801ec163f2c9459e8b1f166c2c843c244498cbc2de45bb80ec0de52db646d88a3114c197640208c80cd2⟩,
⟨1063,0x35939ba060828413206102f81740b404f,5,0x5e817d216c45d60621⟩,
⟨1025,0x337424b07c03641820a904c82000e2061,35,0x23c44a00b631a82109842691b408022bc46b70cd2165a32f08c816ef2baa2e94213866d0cd830b86d696f719a019bcade17052de011281ec06a72de45bb80ec0cbb⟩,
⟨920,0x19ba12583e01820a904c82000e2061,48,0x16c6469c2130fe711264d087370e3d2cd459b472a0401255a33488af0e661bca542c5d293ff1746109c65e03980cda19b0617066f2b7811281ec06a71b5a5bdcb7917052de05bb80ec00122db646d88a3114c201046406680cbb⟩,
⟨472,0xcdd092c1f00c104c82000e2061,46,0x5a00dcf032a303c5f48c1e133830a04bb0d251a7c2f181cc0ba5084e19b43360c2e0cde36b4af115d52b785bdcb8296f22dde5bc0b7701d800245b6c8db1151228c45306b714ea19a41a9c65d844a07b033408041190⟩,
⟨920,0x6f5f6459d012583e01b20c906002841320800308140060011,30,0x6e989fe16c82d146e78119013c36b02da83a711e226540530651010218e83258a29002645bc8b694a32a585518abd066d2b781a9c6680c43⟩,
⟨920,0x1bd7d9169bb37424b07c03641920c005482841320800308140060011,38,0x1d401cc010200507928e4f2c804aa80090de52c6e58d0b1916db211023aca5091dc240a527c31c8aee148c5b941cc157a2a5833483538b2d089e3340804119022ae3f048b49124⟩,
⟨1025,0x6eab6459d012583e01b209904001c40c2030,20,0x1a7a34906bc06521b5836049168a291aa045bc626116d18ba528c66906a7197645a88b48cbc⟩,
⟨352,0x6c8b4dd9ba12583e01b20a904c82000e2061,35,0x26380b00995002434f46d616db1a3a5bd4b7a14a118b65bc457716ec148c3538b7284012e0a0e608b48c4319a432ec5968cbc089e11286681008232010d81ec01d8⟩,
⟨920,0x33a024b0b002000c2058028013404000f,7,0x16d41c785e60cda19b02b90cd0⟩,
⟨1025,0x364424b0b803e01d20c905482000e206a0308134074030010004401e005,10,0x3dd16ec0fc80e5cb78883e108002c8697044a⟩,
⟨436,0x37afbabda76c8b58fa6ece809f84cc24b07403601980c0054826410007103501840ba04d,57,0x1b4018223bc6890d1e0f8620d80e909ec148e3cfc6e98825174450c8b76038e07160e180548dcf17d017102da8b7316dc17982b916f70f60455c7e08cbc2ada55e8aea95f60cde379400a03a80730020400916db2db85b788041190086c54b0ade044a07b01a9c65d96f4⟩,
⟨436,0x1bd7dd5ed3b645ac7d3767404fc26612583a01b00cc06002a413208003881a80c204d,67,0x12a437389fe18f423bc0db01b01ba6264c523952e2a4250c818e00a203a40cec6748dcf0b6a3d001cf8b7716f20e3c60b0335067a19c033481b41b7650c42ae857219a0455c7e08cbc2a8c55b4acc8c4c294619bcade0de500280ea0040805600ba088c03906a7197610d8a96044a07b00048b6d96dc2dbc40208c816f4⟩,
⟨1062,0x67404fe24b0b002000c2050026808002200f,7,0x17982da8670070c0e9c5d28cd0⟩,
⟨436,0x6f5f757b22d63e9bb3a024b07c03601980c0054826410007803881a80c204d,44,0x1cac424ca628e4f1e7e3d0cb408e3d03a438f09a101b41a7a36aca848d6e19a4113c66811571f82528c6f2801407501098ade040101021128a9600122db65b70b6f100823202740aea843607b032f03538cbb⟩,
⟨1063,0x1a6cce8092c2800e806c02a414209904402000c2030,9,0x82c1452455c6f296db2db85b788041190⟩,
⟨1558,0x1babd7a6b235379d012583a01b00cd064826411006102e813402200f,18,0x729966b174445941c30dcf17fa16d45b98b6e0bcc3794b6d96dc2dbc40208c816f1⟩,
⟨436,0x1bd7dd5ec8b4dd9d012583e01b00c0054826410007803881a80c204d,66,0x36983961b341bec3e188ef1e2e07442f909931158291cb34166d063802880e90b7c0b6a3d00768838f18f8305833806690c2c06d0b7896ec084e10042b90cd02dee455c7e08cbc2a8c55b4abd15d513a03130a51866f2b78379400a03a80102015811180720d4e32ec21b152c08940f6000916db2db85b788041190⟩,
⟨1558,0x69b82e00c003881ac0c2011,3,0x291c21e8d4f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨436,0x37afb22d3767404960f806c030015209904001c40c204d,30,0xda0dac185e5bd0b7896ec084e10041cc0fc1197855e833795bc0c2c57544e8008100245b6cb6e16de201046403538cbb086c11281ec152c⟩,
⟨1618,0x1b22d6383e01d40e906482a40f006a,5,0xd3d256036aca8496f4⟩,
⟨1086,0xdebec8b3a024b07c03a41b00c0054826410007803881a80c2030,46,0x6c60cd419ca06c41c7032e055e1b2432887ba007c18e8325843e14525bb0b788652072e210095412a91a5c2cb465e044f0ae455e8aea89d00028020400916db2db85b7880411900d4e32ec22503d82a5834f86d80cd2⟩,
⟨1594,0xdebeb23537a6ece8092c1d00dc06c035419a0c906002e015209404402000c2050018007c02200f,26,0x92c0f8b21d2590c38516692cda291c729882517440e381c300a90ae41ec0a96157a1bca0048b6d96dc2dbc40208c813d0⟩,
⟨3014,0x1bd7dd5ebd3591a6ece8092c1d00d806683241800a9050826410006102f0140060011,33,0x147c1d8e373c893809e0c0a16d431d10fc17fa3004639066d0ce033408ab95462b78379404080122db65b70b6f100823201a9ca9616f12dd8109cabd0fc1⟩,
⟨3251,0xd7a6b1c1fa0cd06482e013209604381840ba01d,5,0xec728f82ff42f40c72⟩,
⟨3014,0xdebeeaf5e9ac8d3767404960e806c03241800a905082641000610280130060011,54,0x5a08dd30da62d90477934207280e580e907c31e8017c84c988ac148e305818e00a20cd232cc6e7912701be027803806050b6a0e9c1c78bc616c05bc4b7604270ae433408ab8fc12a8c55b4abd15bc1bca00501d4008100245b6cb6e16de20104640353952c⟩,
⟨3252,0xdebec8b58f9d012582000f2068030814004000f,14,0x2f40be80b6a30781c78c280cda19b0617857219a0578833795bc⟩,
⟨1086,0x6f5f6459d012583e01d20d806002a413208003881a80c2030,21,0x9950c9628a4b7616f1196810f8697157a01020048b6d96dc2dbc40208c806a7197611281ec152c⟩,
⟨436,0x1bd7d9169bb3a024b07c03601800a904c82000e2061,34,0x65a0dac1a3a5bd0b7896ec178c109c21f01b401020048b6d8c4c2db8528cb6f0cd22010464021b16f71f8232f0a96157a0cde56f022506a719761858aea83d8⟩,
⟨1086,0x33759771258470220061028013408203f0180080022005,6,0x2bb838e023202042b91190⟩,
⟨1086,0x37afa6ece8e6eb2ee24b06002000c205002680c0040011,19,0xff43dc857706960d2018601e2000010f8119919005fc54b0aa305930ca22918abd0572⟩,
⟨178,0xdebec8b4dd9ba12583e015209904001c40c204d,25,0xb210a000486f296db087c1a9c65d844a2010464021b11571f8232f0abd06162baa0f60b7896ec2dca06d00b001d8⟩,
⟨3253,0xdebec8b4dd9d107c036019a0c005482641140800388184074005,45,0x123a29ac4f449238de3299234f46e788501a3036ac6d606521ab0338832700c1065c030c09a00710fbc1ee41cb008119a411288ab8fc1197854b030b15d50ca22918abd043607b01a9c65d96f42a125bc4b7616e5⟩,
⟨3257,0xd7a6b1f4819fd125887035019a0b005001d00da06c03341920c005d02dc1520a104c82000c205002080fc03e011,22,0x874125827a03e2c5fe926a1802465c87d07fd0cda19c08c883fd0b1618b43538572232033408ab8fc1⟩,
⟨178,0x6f5f645a6ecdd092c1f00a904c82000e2061,77,0xdd31a3a4d5c4700840220420284048c161ed81ee4334912706cc0d44301857719720c304d78c4c03c44e34a5102332db84ab0b11961a2c845938b6d8de41bc4377c6f180120000004465a8b600164542447585932de218e441686512dd82918b7296e40368185833795d52b7855e8a960cd20d4e32ec2250cd005fc15c88041190086c0f600ec16f722ae3f0465e0160⟩,
⟨436,0x6eab645ac7d3767404960f806002000e206a0308134040011,36,0x8f62db802e95d017d000c041b0c20148e33a44ca899c091c04b84bc01381850026469e8d1d19a411282b90cd0086c0048b6d96dc2dbc40208c816f5185e36b0b7a0c5d⟩,
⟨436,0x3755b22d63e9bb3a024b07c03001000710308134040011,23,0x16d42ef1579014c2654aea0a470c2c353c0da0c2f1b585bd02250cd0086c317400916db2db85b788041190⟩,
⟨563,0x1baad9169b33a024b07c03a41920a904001c40c204d02080c0040011,20,0x1021004a9495d22aee192c4ca8dae1a784ac8669044a13a00048b6d96dc2dbc40208c80d50⟩,
⟨436,0x3755b22d3767404960f806c030015209904001c40c204d,26,0xaa081192aea1710416023314523540b7616f103681a9c65d844a086c0f608ab8fc11978379400916db2db85b788041190⟩,
⟨152,0x6eab645ac7d3767404960f806c030015209904001c40d4061,45,0x8cd117e3db087d11912c44467871e0ed0118023bc52389951b3426389580c280132026069e8d1d19a41a9c65d857219a010d81ec11571f8232f0a51938e1bca0048b6d96dc2dbc40208c816f5185e36b0b7a0c5d⟩,
⟨152,0x3755b22d63e9bb3a024b07c03601800a904c82000e2061,26,0x2ef05b52af202984ca95d4148e18586a78098185e36b0b7a06a719761128668043607b0317400916db2db85b788041190⟩,
⟨563,0xdd569b04960f807903a41b40c906002a4100071030816808203a0180080022005,33,0xa6183406c01cb8bea0102208442009722a525748aef15202aee55d8aba064b2560265469e8d821b5c532069e12a825524ac86970cd20894334000a0d50⟩,
⟨1025,0x37ac0f806e036819a0c905c026412c08703e01e00b4054,8,0x1d8e51f05ff8c4b1b9c36b06d89705⟩,
⟨152,0x1bd6d9169bb3a024b07c03601800a904c82000e2061,63,0x30783368c281a383068611031a132a100402c85e818e4449c11180a50c0a0674add15292bbc55042f100df00e017602f895782aee55d8aba95740b8820b0119922d14523540b760b622de202600da00121bca5b6cb6e0c5d13a0528cb6f06a71976113c2250cd02010464021b03d822ae3f0465e1705⟩,
⟨153,0x6d3b645ac712582000f207103401840b40380180080022005,5,0x99131c30bc2b90cd0⟩,
⟨436,0xd37674737424b07403601800a90508264110080030816c0a0030,11,0x21406f295792db656ec62e066f0d4e40208c81157⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨152,0x3645a6ecdd092c1f00a904c82000e2061,50,0x2fa02f61014273c30306390ca220f842016db2af25748ab700122bc2577caee0099131c06d095809951a7a36b068e96f51b105bd0b7896ec148c3538b7280982e0a02c80b00fc119a41a9c65d8cbc08940bf82b91008232010d81ec01d8⟩,
⟨153,0x1a3e08802a00a00300170080022005,6,0x111805400e21d203e196e7⟩,
⟨178,0x37afb4ed90e9bb3a024b06002a01000710340140040011,29,0xce903620cb809a0071071c1bf831d8651017e291c04c8397108015c84e800142ac055e8aea80812a5810d800916db2db85b788041190⟩,
⟨352,0xdd5ebd3591ac7d37674049614008e03241800a804c82000c2030014008002200f,26,0x6e78cb316c0027805101191da045682da8710071c18ec3288a472dce5bb03a407490ae4379400916db2db85b788041190⟩,
⟨178,0x37afac7d3767404960f807903a81800a804001c80e206a02800a4040011,14,0x69e8dab016402ec3cf043600245b6cb6e16de20104640ab016f4⟩,
⟨178,0x1bd7d916b1f4dd9d012583e01800a804c82000e2061,31,0x32d06d60d1d02c002c8a848d882de8334865e16f71898528c62e95462af40204a9606a7197610d822500122db65b70b6f100823201858aea83d8⟩,
⟨178,0xdebec8b4dd9d012583e01800a804c82000e2061,12,0xef4192c3a48a292dd85bc4059157a0d4e32ec21b03d8⟩,
⟨151,0x1baad63e9bb3a024b07c03001500710340184040011,17,0x16e7148e1d2038700970ae4334021b0c5d00245b6cb6e16de201046406d616f4⟩,
⟨151,0xdd56b1f4dd9d012583e01800a80388184040011,7,0x1c9c3d30d1d012e36b0b7a0cd2⟩,
⟨151,0x6c8b4dd9d012583e01800a804c82000e2061,21,0x7a002ba1d246a816ec2de2025cb8280b200245b6cb6e16de19a41a9c65d844f08940f608041190⟩,
⟨151,0x1b22d3766e84960f804c82000e2061,26,0x901172db65c142ca09cf05be08d43d502be0e8e291804b80980d4e32ec227844a19a00bf82b91008232010d81ec01d8⟩,
⟨152,0x3647af6d63892c1fa0f807982000e206f03501900c204c,9,0x8f11688252866f948828f435b866916ff⟩,
⟨178,0x1b23d7b6b1c1d40d9064826410007903781a80d0064,10,0x66a8d131b0030a08b4916a18865788b8296ff⟩,
⟨279,0x6f5f591ac7d4de9bb3a024b074036019a0c906002a414c0a104c82000f206102800c003e011,37,0x1d11da259b45f7063a1ca63cfc60d0c02232e43e85d1066d0b980e181c785d80ae433408ab8fc1189a528c33795bc1bca00501d4008100245b6cb6e16de20104640353952c⟩,
⟨563,0x1a3e074036017c0a904c822010e036,3,0x23004779157⟩,
⟨152,0x3647ac7d3767404960f806002a413208003881a00c2040,69,0x1b02a422ecc5f18cd508ec24dc47d0233233c17a018e06050b6a045c05912ad013001585b00dcf04461f9c3ef87e4018604d0038870a0f860e5c571883e1080334859696fe1b5a5518af106162baa1ec07e08cbc189a528c33795bc1bca005004080122db65b70b6f100823201a9c21b044a07b054b0b8296ff148e5bb05148cbb⟩,
⟨178,0x35edac706c8324132073,5,0xbee22d245a86058c22⟩,
⟨1025,0xdebeb2358fa9bd3768fb3a027e12583a01b00c906002a414209904001e80f206102800c003e011,24,0x268407486dd8f3f022e2e88385038601521ec08ab8fc11bca00501d4008100245b6cb6e16de20104640353952c⟩,
⟨1025,0xdebeb2358fa6ece8092c1d00d806483001520a104c82000f407903b01840a004d02000c8060011,41,0x1d21e7e1b4c5d10394072c0e203e185f2132608cc18e119e0bcc18142da840100ac088c21300722a8c55b4ade11571f82379400a03a801020048b6d96dc2dbc40208c806a72a58291cb760a29⟩,
⟨279,0x6f5f591ac7d4de9bb47d9d012583a01b00cd06483001520a104c82000f206102800c003e011,12,0xe14045c054952c0f60379400916db2db85b788041190⟩,
⟨152,0x1b23d63e9bb3a024b07c030015209904001c40c2040,65,0x1d21e7e1b4c5d10394072c0e203e185f208ec23e802c82330446467806f80700c0a16d408b8b60080202c84568d7e1afa338066a8cf41a1e34b804c16ec148e28a46690dad2ada1858aea91571f8232f062694a30cde56f06f280140750020400916db2db85b7880411900d4e32ec21b044a07b054b0b8296ff⟩,
⟨178,0x674049614006002000f206102080c004000f,6,0x2da838e0bbc19444ca8572⟩,
⟨152,0x6c8f4dd9d012583e01800a904c82000e2061,22,0xb7896ec013028a4059008100245b6cb6e16de0d4e32ec2251008232010d81ec0dad2a5855e8b8296ff⟩,
⟨279,0x1a6ece8e6e849614008803001000790388140040011,18,0x900812db60e582bb87b90bc41f782c986060c9c19444ca8a460ae440208c80436⟩,
⟨151,0xd3766e84960f804c82000e2061,28,0x1761e983a416e7148e02c804080122db65b7004c16de022e55e8ab0152c2e0a36b4b7f8097086c1a9c65d844a07b040208c801d8⟩,
⟨152,0x1af6d6488741b00c904c821c0ee05f,5,0xc171e2e30786cd0c7c⟩,
⟨178,0x1bd7d4e892c1b40d806482c015208703d01e40c205f02e816803e005,15,0x6689ff8f3117d22e8c9a106230c42189466812ad2dee3348a8596f2⟩,
⟨178,0x34df9d012582c015209904001e40e2061,46,0x8b28bfe16c217a02f305b50164350c6708cf41a1e30a004c16412c7c3c2466915e20cd819b46680c4d15e2528c5968cbc1b9e19b8617066f2b785c14b7916ee0d4e32ec22503d82de0379400916db2db85b788041190⟩,
⟨279,0x34df9d012583e010007103080c0040011,33,0xd25168034f81d383981a8202044268d6e19a45bbca9615d50cda33406e7866e185c19bcade17051b5a5bdcb7916ee08945bc000916db2db85b788041190⟩,
⟨178,0xce866e84960f804c82000e2061,24,0x25b21c1c3fe96e80e90268805904200832108c2178893022e4e384e806a719760f600ec0dad2dee5bc8b770097⟩,
⟨152,0xd37e74737424b06002a413208003c81c40c2031,48,0x2c7c02607cc8c281bca1ed47f20d2515e23134b6d893f1a7c27384e78a49141a1080211842b085e224c6b70b2d20104640b7795e20cda30b8337844a07b01a9c65d8cd02b785c14b7811571f824ab465e16f719a4542cb7916ee⟩,
⟨279,0x1babdbf6b2449608003c81c40de06102f81740b4058,22,0x5d91446174a2d906e78b6e1ba6303c5f48c78183c30a04788d25127e34f86a08d6e19a45bdcaf11705⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨151,0x66e84960f804c82000e2061,28,0xe32026020c842f109a045c059066d0cd830b83378dad2baa56f0b7b97052de45bbcb7816ee012e076066906a7197611281ec0cd0⟩,
⟨151,0x4960f804c82000e2061,68,0x22d646a87d7163f278c4d3c9ff8f992da259b46e994460f683f905a08b4016c2108021188931b9e2db84268c0f17d223c408b8c1e1b344ab47e0893f0cda19b0614074522bc30b869287970b1e19bc6d695e22baa56f0a8596f72e0a5bc8b7796f02ddc5b8c6a696e2012e35b866906a7197632f022503d80ae433408041190⟩,
⟨152,0xd3767404961700a0030010007203881a80d005002680c004000f,23,0x6c41c7063b0ca2336c52382f30f861f9041a02fe0ae4274000a00122db65b70b6f1008232020f81cb8840⟩,
⟨178,0x369dac8d4de8f82e00f906c03341920a9044021c100071034014006002e,16,0x2cd248dc9e8924729aa394c6778ba20fce20e43e192af2de85bc46ac083e⟩,
⟨279,0x1bd7d7a6b234dd9d012582a413208003901c40d0061,56,0xfa41f9c96c8ce90fe822c00d888c0071c18ec4168651148e02c869e96f5178c2d8004c0397107c2100669057222be26bc9c709d01bca0050040952c0d4e112800916db2db85b7880411900c2c5754b7a16f12dd8109cabd043622a20f608b88fc1255e32f004b8cbb⟩,
⟨472,0x1bd7d9169bb3a024b0548264100071030813408002d,53,0x4af11de306c0e90be81e7e2db85d10670070c0e3c1c5838e0be4264c45600c10fc815c8668115f2dee31746f280142ada0ea0b7896ec084e55e88b88fc1255e32f004b83982b780204a96043600245b6cb6e16de2010464022503d80d4e291c8a88cbb⟩,
⟨472,0xdebec8b4dd9d012582a4132080038818409a040,67,0x1b4c68809931158074838d023306383cfc679919e0bcc2e8842586050b6a0e201ca0397072c0e103e181d8148e2cb46da115f0f60379400a15462ada1858aea83a80102045c6c416f12dd8109cabd11711f824abc65e00971898528c62e96f700ac088c03906a7086c454465d952c08940f6000916db2db85b788041190⟩,
⟨472,0x6f5f645a6ece8092c15209904001c40c204d,22,0x2da838e023219440ec05722a8c55e8040952c0d4e10d88a88cbb08940f6000916db2db85b788041190⟩,
⟨1025,0xdebebd3591a6ece8092c1d00d806683241700a9050826410006102800c003e011,28,0x17fa18e8600919721f419b433805cc071e17602b90cd022a256f0040952c0d4e0048b6d96dc2dbc40208c816f12dd8109cabd0fc1⟩,
⟨1062,0x6bd358e0f9074033419209904381840ba01d,4,0x17fa3c4c2f40c72⟩,
⟨1423,0x1a6e0b804d81d00d806002f816c0a904c821c10007803901c40d206102000f403c00f,22,0x38d0d1019e61b4c4258394072e0e583e185f20466291c596844a0f603f0465e04360c2c0f604560993⟩,
⟨279,0x37afb22d3767404960a904c82000e2061,55,0x17882c781d21e80305818e0669084c467806f80700c0a16d42008b6003b0045c6c416f12dd80ea021380812baa56f0abd156d2a8c54b0353844a19a036d08af91712dee3f049578cbc012e10d88a88cbb07b03130a518c5d1bca005000916db2db85b788041190⟩,
⟨472,0x6bd358fa3ecd1092c2c014c0a504401d009904001c40c205a026811006001f,30,0x5fe8f13066e2db83f21197166819c03e185cc070c0e3c05485d8197815c866800971bca01c804086a7197611281ec00122db65b708041190⟩,
⟨48,0x1b4ed7a69bb3a024b0548264100071034018409a040,64,0x94c0e501cb01d20f863d002f90993115806d860b0233063819a48cf05e60c0a16d40ec03a8010254a8add15942a825634a9695672ba65740ae7805d00ac20d801800720aba1a9c2250cd022be45c47e092af1978025c62e843607b0379400a00122db65b70b6f10082320291c8a896f42de25bb05148cbb⟩,
⟨472,0x1b22d6383e41d40da06683241520a104e826c132087,16,0x27a23c4872d161f1ed83b44a350f131d88465c87d115f22e23f049579509⟩,
⟨1025,0x3753b4ed90e8f849611104001c80e206803081700b405001d00c004001e,16,0xbee19c033488391ba856e4ae995b205ea54a4a95152619a00bf82b90d4f⟩,
⟨178,0x369dac8d4de8f82e00f906c03341920a9044021c100071034014006000f,3,0xe5c0590840⟩,
⟨48,0x6c8b4dd9d012582a413208003881a00c2040,75,0x12980e90394072c3d003e181b6182c17c84c988ac0cd20c70add15412a5a559cae995d02b9e02c80408401046641d48cf0605084c037c03805d80b9807605b000300aba1a9c2250cd022be45c4b7b8fc1255e32f004b89d0086c0f6062614a318ba379400a00122db65b70b6f100823203620b7e16f41a7a5bd4b7896ec14525c1408b8d4f148e454465d8cd2⟩,
⟨178,0x6f5b645ac7d1f05c02c011e07c83d01c00a904c825010e08003881840ba05a02680c003e00e,46,0xa6f92631dac35746848f6c2d74212c41d8e5026e41f90a8b070a0f8637483048614046628181b504db0cda188c6e70be816e62db83538cbb08940f608af91710f603f049578cbc2a125bf0b7a0d3d2dea5c146a78cd2⟩,
⟨178,0x6f5b645ac7d1f67404960a904c82000e206102680c003e00e,43,0x2cd019a8621156c2fa0338066c0cd202c8adc95d32b285634aa395292a54549ca9300840d4e11286680c5d00e40f6000901d819763b1087d05cc0bb04abc04b94a31bca5b6cb6e16de2010464065e0cd2⟩,
⟨1025,0x4100b603b019807c03701700a002c006,4,0x95806f4ab41555⟩,
⟨1423,0x20906601b00b4050027013408800c,4,0x16680cdcac71594⟩,
⟨1573,0xb8033016c08003d81e00e407103601a80d205a028013809a04801f00dc06002e0140058018006,9,0xd5b0ff01004ae5058f15741c68425883b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨178,0x6f5b645a9bd1f67404960a904c82000e2069030813406001f,55,0x88c02e952a0b1e574cae806251b7623bc9a101d21e7e1f905d10ba50f860e181c2038b071c0ea005901d80b98176066906a719762cb422505721b68457c8b896f70f603f049578cbc012e528c62e8de50028353c6c416f100e40f6000916db2db85b788041190⟩,
⟨1594,0x9b02d80d206701c00dc064016,3,0x129c37a8d10⟩,
⟨1646,0xda76c8b5e9ac7d3767f02220e807003601920b8054826411c08704001e00d406903081700b405002000dc04001e00e8050018006,35,0x3e2c72d8f261a04342438d063a03a449147a00c0e0fa406d860b0be80be4264c4560669063856e4aa0952d2ace54a4a9395260aba334859687b01f825bd06c41509⟩,
⟨1806,0x1a6e038817009a04001800b404802000f007402800c,5,0x154406560c702f907e4⟩,
⟨2081,0x6f5b75224b07e833016c08003b01b80c205c02d014009c04d02200f806e02600f0060018006,13,0x1b60958241ca9715682be2374819d9432286236ec5d29342⟩,
⟨2081,0x37adb4ed90892c1f20e806c032418c0b6052022010007203881b80da06a03481840b805a028013809a04401f00dc05002600f0060018006,17,0x123a2cd84f445be082129aa34406e70cef0e342de46798d58165a36d0b7e1705⟩,
⟨178,0x6c8b4dd9d012582a4132080038818409a040,75,0xcd059a15942b1a5740ae7884b1042074879f8ba2248a0e201ca0397072c1f483e1870e00ba016411180810cdc08cc83a919e0bcc037c30285b5016401c82ae86a7089433406da115f22e25bdc3d80fc1255e32f004b843607b03130a518c5d1bca005000916db2db85b7880411902dce5bd06c40d3d2dea5bc4b760a292e0a045c6a78a4722a232ec6690030⟩,
⟨2081,0x1af4d63e9bb47c0e807003601920b8054826411c08704001e00e406903081700a004001d00dc06002e012008003c01d00a003c018006,31,0x7482560f400dea34402fa81b6182c1c685d806690ce033cc0d815b7065455b8a9695202ace5504aa19540063817c83e1855d165a1ec07e08d4f⟩,
⟨48,0x3645a6ece8092c15209904001c40c2040,78,0x97b148917363c9878b96a82cf40744a3516682cda3de072993ff1e7e2e881c408131042016411180810cdc08cc8939075233e4678302842601be01c02ec05cc03b02d8005900301a7a5bd46c416f12dce353cb760a47145235b866906a7089433406da115f22e25bdc7e092af1978025c4e8043622a232ec1ec0c4c294631746f2801400245b6cb6e16de20104640b828117⟩,
⟨178,0x33a024b0880330180080038818409a041018008003e011,25,0x2ee0fc835002c795752ae8209402e8386071c088c054808108940bf82b909d018ba01c800916db2db85b788041190⟩,
⟨1646,0x1a6e0888300100071030813408203a00f8044014005,13,0x3280fc804d03ef02f20c2c0ff4ae995782a54549c21b0072⟩,
⟨1476,0x1a6cce8092c1d00a904c81c40c201c,4,0xb88354022503d8⟩,
⟨178,0x3645a6ece8092c15209904001c40c201f,31,0x19b80590b6003b05bc4b7605c40b98176066906a705fc15c8b7b92af1978025ca5189d0086c454465d83d81bca0048b6d96dc2dbc40208c80030⟩,
⟨1476,0xce8092c180080030814009a041018008003c011,29,0xbb0036017d01cb06700c76194404095b72af054a4ab715202a825510aa195400bcc046466809d000280048b6d96dc2dbc40208c805b5⟩,
⟨2081,0x35e9ac8d63e74049611107c83241520a104c82000c204c02080c003a011,19,0x2d80b760426084e0288abc15412a54549c8b88fc1255e379400916db2db85b788041190⟩,
⟨2092,0x19d0125830010006102e0140082030010007802200f,25,0xbb00be806c01cb06700c761944adb95782adc5480aa095442a80028866809d000280048b6d96dc2dbc40208c805b5⟩,
⟨2081,0x1baad916b1f3a024b07c83241520a104c82000c205002080c003c011,50,0x79301cc2992393c8b416411a7a587cb0e961a1aa03db0b76147b21f82d805fe84260bd031c8416008110425bd4a8496f419a4457c8b896f71f824abc62614a318ba379400a00122db65b70b6f10080b6a41d48938605232017108a886a7⟩,
⟨48,0x1b22d3767404960a904c82000e2061,71,0x244c5d213721ca65448b5d166b1b9c5190a3396fc184a312c18d0bff1e2601642f40c72044602880ce95292a8257c047c95772aea55d0119842721125b5cb760b622de220842e2119e0bc4037c03805f10c0a16d405900302e0a045c0090de52db610d8b6e0c5d29464544b6f06a71976113c22503d8201046408af91711f824abc65e0097⟩,
⟨178,0x69bb3a224b04c81c40c2031,7,0x272c8a3114c085810d865d83d8⟩,
⟨279,0x92c1980b604001e00e407103601a80b4050027013409004401f00dc06002e0140058018006,7,0x189441f15d00b1e36ec5d29342⟩,
⟨2081,0x1b22d3767444961c907c83a81920c10548284132087,19,0x3b108841372271448743a516be1cdc59b0b3690082320457c8b887b0255e5bc4b7616e5⟩,
⟨2323,0x1ac8d3767444961c808802a413208704001c80e206102680dc03e005,38,0x8b81d21ca63cfc3f20ba200ba1ee41c3038b071c0ea011180a901021a9c65d8b2d089436d08af91710f603f049578cbc012e3538b7616e5016416342c511900ae4005003903d8⟩,
⟨2378,0x37adba9da76c844121c80b803e41d00e006c03301920c105c024011008704001c80e206a02d014009a03001680a0018005,25,0x10932d042cd4b5e8fa90b1e0cdc9b90f43157454489e20d090e34373841d884b107c0cc03f201341adc2cb46da1594⟩,
⟨2880,0x10281c40ce03e01b80c005e00e,3,0xdc8373880f⟩,
⟨2994,0x1bd6da769bb3a220910287202e00f907403801b00cc0648304170090044021c10007203881680a004d01d00dc06002800f8038018005,16,0x101a163c425818416ee33a45a006090f7225286a716f41af45bc4b7616e5⟩,
⟨2994,0x1bd6d6469bb3a220910287202e00f907403801b00c906082e012008804382000e407103081680a004d01d00dc06002800f8038018005,21,0x37f1a1c342431088331e862b605d10b7c1ca62ec8b7a159a1a7a5bd4b8296f12dd85b946a70cd2⟩,
⟨2251,0xd9169b84960c10548264100071030813403e005,54,0x729894a17441ee41c30384176434f4b7a95d32e0a54a8a9395262a58244c41088cb1bca5b6c8db114619a432ec227844a19a040208af91712dc45bdc3d80fc1255e32f004b8d4e2de854246bd0d882de25bb0b7280b2006018b42c6858a232015c803903d8⟩,
⟨2251,0x6c8b4dc24b0548264100071030813403e005,24,0xb855d43f207de0ca21ee41c70223015202043370a46119601c83538cbb08940f6017f00b2006016288c80572⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2323,0xda769bb3fd9d10d404401d00c005c02a411008003c01c40c204d02080e806002000f8058022007,30,0x25608eb24de304468486231024203c1b503722bac551cab38f8b2ae849141fe860a0fa21ee40f4834b04560c3022516f42de25bb0b7281ed⟩,
⟨2323,0x6d3b4dd9fece886a01d00c005c02a411008003c01c40c204d02080e806002000f8058022007,12,0x6501f901a586c913261ee430303fd2af054a8a938913⟩,
⟨2251,0x3645a6e12582a4132080038818409a01f,52,0x122634f4b7a84e02e0a3db021f10fa2dd0450851405ca0af44e34a5116232c345908b6d8de21bbe378c00900000022232c66906a7197611281ec02fe201036d08af91712dbe5b887e092af1978025c6a716f12dd85b9405900300bb016288c80572⟩,
⟨2323,0xd9169bb3a224b07c83241820a905082640c205002600c003e011,32,0x279e3ea47d28ad806fc549804083860c422e88729882100243794b6d91b6228c3348353900822e25b887e092af0c5a16342b9119016c05bb0b7296f7⟩,
⟨2378,0x34dd9d112585041000710308164098030010007c022005,23,0x17046008330026801c433807b9071e02a404095ba2a5256b4abc15772aea112866805d80b1a16288c80572⟩,
⟨2323,0x3645a6e12582a4132080038818403e005,51,0x32e4adc8c4c2a5215e89c694a20102588cb2116db11d60e386f10ddf1bc6379431c865110a0252805306a719a040208af91712dc43f0495796e42de217602c6858a232015c85b016ec2dca5bdc5230913119602c804b844a07b032f065d8030⟩,
⟨2251,0x1b22d37092c15209904001c40c201f,42,0x7d40f65226c51a88b38f6c232e43e82e514a22d0059a0b0d16db1bc4377c009001112262d8046585d81adc32ec22783d819a040208c8115f22e25b7cb7116f71f824abc65e00972de25bb0b728030⟩,
⟨2323,0x3591a6ece8892c39011007c8304152099038818409a01e,50,0x7c61640248a588896492932284469c8da0b912684074879f8ba20710204c3dc870e00b20ea011180810d4e11288af91711f824abc65e16ec2dca02c854d89cb06900f602f30de50028037c00916db236c45188a61008232016c465d96e2⟩,
⟨2323,0x3645a6e125830415209904001c40c204d,63,0x2e208dd1398272c469c8d4074a2d8e5a3073716bb2d7e4dc8607151227882f886e70669063e0278adc95412a52549ca93152c1226037c41080121bca5b6c2f303480bda46d82d89146229833483538cbb08940f6066810082320457c8b896e22dee1ec09578cbc012e35e86c416f12dd85b9401808cb⟩,
⟨2378,0x1a6ece8892c1f20cc06482a413208e04381e806c006,10,0x79f944603a436ec47588f122be45c47e092af⟩,
⟨2994,0x3753b4ed9085041f20f206d032415209904382000f4071034810407c03c01b80c8048014,19,0x4d8471e935e0da6243037a8d1019d233d46cc046b11f2457c8b88fc1255e55d4ab39574⟩,
⟨2099,0x6c8b4dc24b054826410e080038818409a005,66,0x4e5919e03b023004a508eb176420cc0d805980b2622ac4da880800ac01641d405760ae634f4111808102325bd4a9495d22a8254e8a9017052aee55d4aba157a10a033483538572232033408af8d4e2de854246bd0d882de25bb0b7288cb148c06d048992af22e2025c7e08cbc016400c0b71044a1976005003903d8⟩,
⟨2099,0x3645a6e12582a4132080038818409a005,43,0x4d58475946a26c218e487e11082af03db0aa211270232180c2bb94a22db85868b6d8de41bbe379441986a7197615c8804119022be45c4b710fc1255e32f004b95092de25bb0b7280b2119629184898030⟩,
⟨2323,0x6c8b58f9ba12583e41920a9050826403c004,32,0x26ac37dc938948628d43e2c7c6136121f844048840f6c224e180ca5116dc2c345908b1e16db1bc8377c6f18012002240208c8115f22e23f049579509⟩,
⟨1843,0xdd4e9bb3a20f907003601820b804402000e206102e014009e03c01800b4050024010007402800c,26,0x6e907331a302ec06e70cef19d234f433807eb0fce3560b7a95b706545c14aa095432a8c0c706690d4e2de85bc4b7616e5⟩,
⟨1804,0x6c8b4dc24b088030415209904382000e2061,72,0x288a4f147011061135a3b4071f16ad2c7c4d0873707090e182d8c9649293135e46d09c50c4c084c1ccc2f907ee0f7201641c403a8044602046b706a708943340804119022be1ec0a848d7a1b1002c854d89cb228c45302f680df00e016c41ec14461744394c4108cd222e23f049578b601066244c46596f12dc4025c65e0cbb2dee5bb0b728030⟩,
⟨1804,0x3645a6e125830415209904382000e2061,45,0x1142234e46d0b128b632d7e4d089b90e3e2a244f106e7009e2a82549ca96070c288c394c41085b119a41a9c1ec119022be45c47e092af2a1235e86c40b601066244c46596f12dc4025c65e0cbb2dd85b9401816f7⟩,
⟨1843,0xdd4e9bb3a224b0a083c81b40b6054826410e08003d01c40c204f026010407c03c019009002800f,24,0x74c2100a230bb2168a23ac9a10cbc08940f6004b96f401645748abb8d3d2dea5c14abd16f12dd85b946a70cd2⟩,
⟨2378,0x6ea74dd9d112585041e40da05f02a413208704001e80e2061027813008203e01e00c8012005,37,0xbb31a1221007a18bb203a42300399805600b2457c8b88fc1255e32f004b96f40028574869e96f52e0a55e8b7896ec2dca353866903a8010254a4abb86a7197602c822503d8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨472,0x3645a6e12582a413208704001c40c201c,72,0x176634244200f4317640748460073300ec01e4115094a233c272c0d801d80b30164c45589b5101015d82bb8573089e15c88c80cd02de854246bd0d8800282d8041996f7148c06d0a90153a2ae8574869e96f52e0a55e86a70cd207500204a94957710a01c30957915f1f8245c435380b208940f6048988cb2de25bb0b7280302dc4025c65e0cbb⟩,
⟨436,0x1b22d37092c15209904382000e2061,47,0x3d947298e4f2d0459a8b2016372c6a58d084412051898109805105f103b05504aba8850036829183860d6e19a4113c22503d819a0457c8b88fc1255e54240590b601066244c46596f12dc4025c65e0cbb2dd85b9401816f7⟩,
⟨48,0xd9169b84960a904c82000e2061,44,0x1f503d949fb946a256c43f08840f6c224e180ca5116dc2d0059a0b0d16be2db6377c6f18de503682d80419891311965bc4b7616e500604abc7e08d6e1976113c1ec0cd0201046408af9171012e32f0b7116f7⟩,
⟨349,0x34d99d012582a012008003881a00c2050,8,0x2ba1d2400916db2db85b788041190⟩,
⟨349,0x1b22d3767404960e904c82000e2061,40,0x132291c1cb82df1080058004095d52af45518a961705283a5bc4b76015d1a5c33483538cbc089e112817f0572012e5bdc018043622a232ec1ec0c4c2946317400916db2db85b788041190⟩,
⟨352,0x34dc24b0880300150080038818409a03a010007c022005,18,0xabb832a0ca21f903ef0a470dfc026402c82be071c02a41118081089415c821b0072⟩,
⟨436,0x358fa6e1258300150080038818409a03a010007c022005,20,0x106c1eac3a40d3d2dce1858b7a8a472ba65c14337152a2a580580669044a05fc15c821b16f4⟩,
⟨436,0x1b22d63e9bb3a024b06002a01000710308134040011,30,0x4c9831c00cc5504a941527045404cc15f07482dce353c52380df0bcc17102da81b41b10113c22509d0086c01c800916db2db85b788041190⟩,
⟨352,0x1b22d37674049609904001c40c204d,23,0x58033705c414525bb0b7881b40d4e112817f05720060274021b115119760f6000916db2db85b788041190⟩,
⟨436,0x6bd3591ac7d37092c2200f907403701920c0054026410e0800308140098030010007c022005,19,0x30043380bfd2b743c4cabc0b600ca20298b760a472dae02641c7838e015202042b90cd0⟩,
⟨472,0x6d3b64224b08882000e205001800a4022005,9,0x772016c06a03d58133057c0050aae1528⟩,
⟨436,0x3645ac7d37674049609904001c40c201f,54,0x338058b18022ff432880a61e26291c5b016e72dd81d203a481d81a7a1858b7a95b92ba655e0b8295292a5454b00da16f419a41a9c65e044a0ae4334004b96f7006010d88a883d81898528c62e8de500245b6cb6e100802ba05808cb85cc0bb05b7865d9190⟩,
⟨1646,0x34d99d012582a01420990400140060011,16,0x2af054a8325803e0ef40af83a48a290d4e113c00916db2db85b788041190⟩,
⟨1804,0x34dd9d012584401800a804001840b8050018008003c011,15,0x5b9c3a40a47057c20b0111808100e016d400916db2db85b788041190⟩,
⟨349,0xd9169bb3a024b04c82000e2061,46,0x3a416e703b0291c69e861601445bd4ae995412e0a54a8a93952c0e1810982da81b42de82d80b7896ec0cdc05800ae80121bca5b6c62604362db83174a5191512dbc33483538cbb197811281ec10082320025cb7b8030⟩,
⟨352,0xd63892c2220ea04001c40d405001800a4022005,6,0xb7a8d3d2e0a0760a9616f4⟩,
⟨436,0x34dd9d112584401820a104c81840a00300160070022005,7,0x2a43dc85b1139645188a616e2⟩,
⟨472,0x69bb3a2072038818408203a01800b0052024008803c014008,11,0x557c66d82e00f301e701ca02350f7211286a7077a⟩,
⟨352,0xd9169b849609904001c40c2005,37,0xbf0f30557066b15762ae819001348593136a07603bd0a46036801c40380223010205800998cd20d4e32ec22502fe0ae4353805902be0e8e00c01ec0d882de25bb0b72815d⟩,
⟨48,0x6c8b4dc24b04c82000e2061,32,0x19ac1e603ce1526051e08b851409cf2c465b6c6f10012002205806c416f1057c5bb03a380b21a9c5b940ae80300d4e32ec22503d80ae440208c816e2⟩,
⟨349,0xd1f05f829813607803a81d00e006d03601980c905c02a4132090047021c10007c03c01bc0d806602f01680b2054028013809a04401f00e80700320170058018006,27,0x7247680e3d25ee541c477823313521294af389f5183656443fc04f1037a2cd0ae515a72aaa0cdc2c7855d165a39983d80800⟩,
⟨352,0x6bdb5360f907403701b40cd064829813208e043815009c006,14,0x768946703a23e88b35966d1e7e394c5d10bfe1e26457c8b88e66⟩,
⟨349,0x37afa3e07403801b40d806602e015209904382000f007103081780b404e026811007c03a01800b802c005,30,0xae8993115820ec42580c10fc835b86690cbc089e55b4acc95d52bec00501d400812a5801c406187c3180219c0336844a07b01a9c65d95bc⟩,
⟨457,0x3593a6ece8092c15209904001c40c2040,36,0x14182b8c785950b19a42cb4b7f0c4d294619bcade044a0d4e5bc4b760427086c0f608b88e661bca5b6cb6e16de20104640abd17052dfe00c09578cbc012e291c8a88cbb⟩,
⟨349,0xdebea6f47d9a2125836815209904001c40c205902680e806001f,43,0x580600919702ba19c038505cc070c0e3c1c5838e015217602b90cd01b68457c8b88c4d0cde56f06f28014075002043d812af1978025c02e822a00e4113c3538cbb08940f60a9600122db65b708041190⟩,
⟨349,0x34dd9d012582a4132080038818409a040,64,0x3a43cfc3698ba210980e201cb0394072e264c45607c304660c70387119e0bcc18142da815d00ac0164115039800e43348227915f2a8c55b4ade15d52946274000a03a801020048353844a2a585bb0213843607b045c47330de52db65b70b6f1008232055e8b8296ff00604abc65e0097148e454465d81c9⟩,
⟨655,0x6f5f537a3ecd1092c1f20e806d03341920a104c82000c205001800a003e011,27,0x58060091970cda19c038505cc070c0e3c05485d80ae43340626866f2b78379400a03a801020048b6d96dc20104640353952c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨920,0x6eac4960fd07c83781b00be04001c40d0050027813006000f,10,0x5b21342288c4d341d30d5d10702100aea9705⟩,
⟨1806,0x23107403601700a9053026412c088,5,0x11011f163db0b21961f⟩,
⟨1843,0x34dda3e08e03e41e80f0070036819a0c9054826412c090043810005c02000f007402800c,20,0x28d23d0095a8f651ca65afcb42166d0e1c3b1c639031c0be41c283e1915f22e239983d812af⟩,
⟨349,0x1a6ece8092c15209904001c40c2040,79,0x6d8612953228c812b0ae40f782cd007487d107cc27fe394c79f8cf31744212c420084c07100e581ca03970fa81ccca8902331b9e449c8cf009e00e0037c30285b5051e2d800ae81c9148e15746b70cd2089e33408af95462ada5754a5180140750020400906a7089454b03d816ec084e10d88a883d822e239986f296db2db85b7880411902af45c14b7f8030255e32f004b8cbb⟩,
⟨349,0xd3767404960a904c82000e2061,77,0xf401eca51a47298f1316c0072095a832e2d7e5a10b3680590fa41c386e7822a25b231c8893809e00e01fd0458082c0b8818142da88c00fe20e581c7063b105a19440ae96ec084e4abc6b70cd2089e15c8668115f22e2025caa3157a29461858aea89af13a04e387330de5197800501d4008100245b6cb6e16de20104640353843622a232ec22503d82a585c14b7f8030⟩,
⟨153,0x1a3ece8092c2200a802800c0040011,15,0x1c011185b5057c0e103a400992dce020400916db2db85b788041190⟩,
⟨457,0xda96c8c1f20e906482000e206402800fc074036018007801e006,9,0x1b119cc2100a0b14181a5c5754b8296ff⟩,
⟨563,0x3647af6d6483e41e80ea06e032413209604401a80c8054,11,0x45a0b0f94c61ed8346087e0ce017fc542c8af9171⟩,
⟨655,0x3a01b00cf066832414c096047022010e006,4,0x2cd007307298f3f⟩,
⟨1063,0x1b2307903b01d40dc06d03581a80cd06482b013809003901a80c804c,10,0x5a810322cee59c4b03146727a233c069f0d79⟩,
⟨349,0x69bb3a024b04c82000e2061,101,0x1507084e30945f2158f165e2b0056a8bb019aa374c6bf0b6316c82d14a23028f1a3c0e600b00f1316c008cc0e48d58065c1fb879487fd065a1bf838807482a24016415f0dcf045417a06391127233e02782f100700be21c302e206050b6a23c41cb038e0c7620b43288a4701325bb0337015d0750020400a0e6600243794b6d89af189a185821b16dc271c2740a5191512dbc53a8669044f0ae440208c81171012e32f0a9615462af45680aea866f2b785c14b7f803008940f603538cbb⟩,
⟨352,0x6eaf4dd9d112583e41820a904c81c40c2005,48,0x1f163cb092b93e425ae4e609cb11a725081d28b3596c72d4639b8b2196bd2d765afc9b9151227344f106f28dcf2db602188db09cb228c45306b710082320457c8b896e20f603f049578cbc01021a9c65d80b208940f60a961705⟩,
⟨457,0xd37092c15209904001c40c2005,47,0x44047c58f6c24d4449c96686030fdc5b703dc961a2c845b6c4758396071c164c6ef8de31bca18e43288850148c058004086a7197611281ec0572201046408af91712dc454b0abd17052dfe00c0059015d1f824abc65e0097⟩,
⟨920,0x2280cc03e41e40da066832416e0a104e826c132088,8,0x28ce44948b38f6c232e43e88af9171⟩,
⟨457,0x69b84960a904c82000e2061,68,0x2a28374c470080922041ee47b60366224e17288db0398253423ac5b0043e0c7220b43288add03c4450851412b50464273ca50938d2c465868b5f164e2db637886ef8de30024000000881c9255e3f0466906a719762cb422503d805fc15c880411901b68457c8b8809719785b7cb71152c2af45c14b7f803001645bb0b72815d⟩,
⟨920,0xd376744496110060828413206102800c002200d,11,0x6d0038807000245b6c8db1146229840208c816e2⟩,
⟨48,0x34dc24b04c82000e2061,26,0x3ef07b90c800e582c9877a0ca229181cc022304560af83a381c901640574abd152c2e0a5bfc01806a7197611281ec0572⟩,
⟨349,0x1a40114089044221d0cc03e41e40e806d03001740b6054827813609904381c40c2031,36,0x20c610d48f2124529be537487112b6298051ec9ea14671f4a3b4476a0e841dac3db08cb10fa2322334865d83d81ccc59b4b5f8e6e112640208af917119785880b28132e⟩,
⟨349,0x1a40ce8092c15209904001c40c2031,89,0x1b6094e1fc437d9531132622b00e402f2063804702f40c001b3434087860bfe256c531887e11081b9e01c006f8e7c1ed806742da912720ea467c8df862d02ba5878b2016412c8458fcb1f16d52d7e3c2473704200846224c2ae8d6e089e334017f057222be5518ab6915113a04e38733001400243c2c8b88de52db65b70b6f100823205070a8596f72de45bb804b8cbc189a528c33795bc2e0a5bc0018044a07b01a9c65d8cd2⟩,
⟨457,0x38001620af054829407a02d,3,0x1f849459248⟩,
⟨457,0x1620af054829407a02d,4,0xfc4492494501c9⟩,
⟨279,0x19d012582a4132080038818408001f,114,0xe4846f1144438c7f313300fa456485ca92d916682cec3fa08ec09d62fec19b81170b1e20d05bb8d0a19c234486ae89f31ba650c802e805600b234f86e7822a1a862dcc0390dbb16c2306c7c3147b28e42fa45ff0f3f1802465c8cb10fa17462e9433686700b980e181c7838b071c02a42ec062d0aba2cb4227857219a036d08af8d862dde5664aea95f61ccc00503d813421e1645c46f2941c2a165bdcb7916ee012e32f062694a30cde56f066903a8010205744d1138e13a045443538cbb00245b6cb6e16de2010464022503d82a585c14b780030⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1063,0x1bd7d7b6b241f20f404c825811007103080b403a005,17,0x2330fce17a063900c1063817743f50cd20d4e32ec65e16f72a8c037c03803d8⟩,
⟨927,0x6a742980cc02f81700b4050026811007402e016003c01800a,6,0xac88b34073e0bc819a833f⟩,
⟨927,0x1af6d37892c1f20f0064830013208704001840a004d02200e805c02c010007401e00c,30,0x78796d42c3e59acb36166d1ca40e7c7a00c170cd219c02f30cd005fc15c88b896ef2b325070a8596f72de45bb8669066f2b785c14b780e66⟩,
⟨1086,0x35edac907c833419209904381840ba01d,8,0x17fc3c4c2f40c722838542cb7b8cd2⟩,
⟨927,0xd7b69bc4cc24b07e83e41e00c9060026410e080030814008803a01700b004001e00e803c018006,21,0x1b02a482ec01790dd31a862d905a283a70ce010f85b0839f19a00bf82b916f22ddc56f0b8296f0⟩,
⟨1259,0x3d01b00bc05d02e016c0a404c8258128088,5,0x10e2265c586cb0d0f6c⟩,
⟨1646,0x8a41fc0f0073037819e0ca06302b811c04e,4,0x17324bd8b3e96ab⟩,
⟨691,0x360c1620ad054829c10e02f008803c012005,5,0xf4700be3ca01599287⟩,
⟨691,0x1620ad054829c10e02f008803c012005,6,0x7a40f2700bc4a1815a02b3⟩,
⟨692,0x133092c3dc1ce0a603f41e00e606f033c1980c605702380b8050027013408800c,6,0x97b0b9916760cd4a190ba5⟩,
⟨692,0xd20652049614c09b04701fa0f407803b01d00e607283781b00cf06482e016c0a905382640ec061028013405e02000e804401e009,27,0x4f4415a16ad2cfe3f8c73702b311ca1b4c4c988ac063817989a103a801be01c002e801210260e501cb03881e7e37948041190⟩,
⟨279,0xce8092c15209904001c40c2040,81,0x12372cd24f447298b610568491c68c01c819e033846ac0cf31746212c420084c1a7c0e201cb8811073e109ca89005d1b9e08a8893919f013c01c030285b5022e0ea0040815d134435b8227915f2dde54b0aa3156d2b3257548a889d0271c399800a001226843c2c8b88de52db65b70b6f100823205070a8596f72de45bb804b8cbc189a528c33795bc2e0a5bc0018044a07b01a9c65d8cd2⟩,
⟨349,0x674049609904001c40c2041,35,0x10f85b0882c0b8816d41c700810ca210bc65e0572012e5bc8b77152c2af4454462694a30cde56f0b8296f0006011281ec06a71976379400916db2db85b788041190⟩,
⟨692,0x1a4005401c4062011,8,0x25b21ff438387480840106421196e8⟩,
⟨927,0x674049609904001c40c201f,98,0xe70ed0172a23b06ea04a50ff006f4795099311582cecae515551a14357406083370b1e20ec42587e40e0e4b6469f07fd0e4c1d2002e82be045401c85b08c1b1f0c51c85f48bfe1e7e30045d1866d0ce00e181c7838b071c02a48cb85cc0bb018b4227857219a05bbcab695992baa5070a8596f72de45bb804b8cd2189a528c33795bc1ccc379465e00142dd00ea004082b4022e26880ae938e13a045443538cbb00245b6cb6e16de2010464022503d82a585c14b780030⟩,
⟨1476,0x69033fa13607c83c01cc0e506f035c19e0c906302b811c07602f81680ac04e02580f80700320130078030006,14,0xb5e93540cdc23b06ea04a50bee06d8ad995322b1c564859a0b3b⟩,
⟨1804,0x3d01d80e8072836019e0cd0648290110087,4,0x246e59a49e88e53⟩,
⟨279,0x33a024b04c82000e2061,95,0x17104c988ac182e0cd418e06690ce017985b0870c249634606780ce11e7e35606798ba3109621004260388072c0e501cb87fd25b21c1c69f04270e4c1d20a89005d057c373c1151127233e027803800df0c0a16d41cf83a801020ad0b7401171344057400a0e6600243794b6d8c4d2db84e384e814a322a25b782ae8d6e089e3340804119022e25bbca9615462ada5664aea941c2a165bdcb7916ee012e334865e066f2b785c14b78003008940f603538cbb⟩,
⟨349,0x6eac2020f90700304100061028013404001f,9,0x67016e618a06e78dd327884f14ade1705⟩,
⟨927,0x1f808003e41e40ea07403601920b805802a410e044,3,0x49605501372⟩,
⟨1063,0x1a6f0fc07201f20e006c03241820b805802a411008704001c40c202000f804401c00c,26,0x5da837f15b02e8c7290e530c502d846e9815d278a0e7c02e821a089454b0ad017052de05070a8596f72de45bb86690011⟩,
⟨1476,0x6eaf53a24b0fe07e03900f9064830413208804382000c2050010007c02200f,21,0xb731b9e2d848a20e5318e42e8c3380386071e15c88c80cd022e256f0b82941c2a165bdcb790cd2⟩,
⟨927,0x24b054826410e080038818406201f,47,0x2ed41bf862815b02e8c6e98e521ca64f145b0839f00e401ec21385c42d965afcb368e6e0856224c3538cbb08940f60668100822be45c4ad017052de05070a8596f72de45bb8018009719a4045c7e08cbc002216288c80572⟩,
⟨1063,0x2e008003881ac0a0030,3,0x212c6a08d40⟩,
⟨1476,0xd4e89f84cc24b07c83a01b80d6064826410e04c,7,0x51ac8da0f1316c62d848c816f2⟩,
⟨927,0x12582a413208704001c40c201f,71,0x4bf84d107f211d812bc4c988ac01821f903db0a490ca245606e78b730b8834f82139342183630940e90be91e7e30046390ba3174a19b43380386071e0e2c1c703a8015202041cf858a0ae44640668115f22e25bbca96156d2af45754a0e150b2dee5bc8b77009719a419bcade17052de000c022503d80d4e32ecb7201171f8232f000a0011⟩,
⟨1476,0xdd583f018209904001c40c204d0188078036005,14,0x3dc05980b6231840520b7916e6373c65d95462e0a108c21003d8⟩,
⟨1843,0x7e01fa0f907403601820b8,3,0x4dc89e21512⟩,
⟨1476,0x24b06082a413208704001c40c2031,54,0x6e9859718ec54506cd10fc1f383e447b614c61e5a3b587a187b82dc639482d88b61014817106e78733197615c8aa315f62e0a5bc07e08011073e108c21003d82cda5afc73710082320457ca0e150b2dee45c404b961e2c843c244498cbc2de45bb80180cd2⟩,
⟨2017,0x6eac46010107e83e41e40e806d0324170080038818409e03e,8,0x13d636686e993612a2c5448afb1705⟩,
⟨2018,0x6eac1f808003d01c40c204d,4,0x18c22de45b98dcf⟩,
⟨1476,0x12582a413208704001c40c2031,48,0x1ca82d845af87e21b701f845c713421e164a7062685980b2627384e68a4508561710b6296bf2cda39b821788930ae440208c8115f22e25070a8596f72de45bb804b8cd20cde56f0b8296f0006011281ec06a71976045c7e08cbc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2017,0x6d434de24b07e83e41e00ea07003241820a904e026410e04d,16,0x1ca859ac5c311452d7a456039993c422be45c4a0e150b2dee5bc8b770fc1⟩,
⟨2017,0x24b06082a413208704001c40c204d,35,0x16603dc03970b62212c0520b7901861f886e787e11adc32f02b90cd0012e55181cf80810d4e0044a960d3e084e1710aea97052de011281ec0cd22dde00c08a30cbb⟩,
⟨2092,0x6d434de24b07e83e419a0c906082a413208704001840a0020,21,0xc760ce059aca1d8c722d7a45603998cd022be45c4ade17052de05070a8596f72de45bb86690fc1⟩,
⟨2099,0x36a1a9d0b803e41d00d8066832415208804382000e205001800bc02200f,16,0x24744f4492394d52cd833c07298d5819e62e8c425884007100e5cb7b96f2⟩,
⟨2017,0x125830415209904382000e2061,53,0xfe31ab04f44a6a883b19e033844ed05980e2e26d43dc08330b6202900618dcf10582d843f08572201046408af91712a8c57bca0e150b2dee5bc8b7700970f603f0465e039f01021a9c65d80112a5834f821385c42baa5c14b78044a07b03348b778030⟩,
⟨2092,0x1700a6033010007103601840b4050026811007403000f006c01e00c,9,0x153f2b2415cc59a03a00bcc0cdc19e884b⟩,
⟨2128,0xd4e892c29814007e83e41980c906002a413208704001a80c806102d014009a04401d00c005802000f007002200f,36,0x1da808cc0e40c4d16dc31c80e90576066a3cfc5228b34174619441c4039605e25640a9e857323200bf82b9115f22e25070a8596f72de433487e08014075001c80089512⟩,
⟨2128,0x92c1fa0cc054826410e080038818409a03a,70,0x4d111a711d82ce8369934203a43cfc5d1884c074e0e201cb0394072e264c45603350ce01ed818e05e6023221403f20b77105815c88c80cd022be45c4aa3156d2af45664a0e150b2dee5bc8b77009719a419bcade16e4022e3f0465e0014073e109caea83a801021f8402b005d044601c83538cbb0b8854b0b8296f0006011281ec0011⟩,
⟨2251,0x4960cd054826410e080038818409a02d,46,0xe48f8b1fd639b8b2185b42cd059b45228f261ca417743ef0d0a1ab4030441d884b0fc81fb8804119022be45c4a0e150b2dee5bc8b7700971f8232f0008839f1a7c109c2e215d52e0a5bc022503d819a45bbc01807e1⟩,
⟨2251,0x4960cd054826410e080038818409a03a,40,0xae60464a9f07b605e4232c41982fe0ae445c4aa3141c2a165bdcb7916ee012e19bcade01171f8232f01cf80810d4e32ec008952c1a7c109c2e215d52e0a5bc022503d819a45bbc01807e1⟩,
⟨2092,0x24b054826410e080038818409a03a,25,0xdcf16f2214041608cb0ae45664aea866f2b780e7c040805d044601c83538cbb0b8854b0b8296f0006011281ec0011⟩,
⟨456,0x24b06602a413208704001c40c204d,59,0x3b500e4023316ee2db863903370ce00e841d39446174a36ec66815991f82005021395d50750020402e822300e454b000895120fc416609a10f0b189a273852286510b2615c8abd05c40fc220b033795bc2e0a5bc022503d80d4e32ec8b8941c2a165bdcb7916ee0060025c65e0cd2⟩,
⟨563,0x69bc1fa0f9070036819a0c0054826410e08003881b00c2030,37,0x146d1e184594b6a16be24c6587cb35966c2cd259a0b368f261ca434286ad0d5d1076212c6b711712838542cb7b96f22ddc3f0465e0d3e084e5754b8296f008940f6066916ef⟩,
⟨456,0x12582a413208704001c40c204d,61,0x14891e2e48d86e98c1718f84f44923890b0cd219c06780ce116ec2ddc6ac023303901ed47858c4d139c54485228a490fc419442cc059310101f74416057219a045c4abd15f62838542cb7b96f22ddc025c65e066f2b781a9c65d81171a7c109c2e215d52e0a5bc022503d819a45bbc01807e1⟩,
⟨563,0x24b07e82a413208704001c40d8061,35,0x58dcb3690881ca447709028d5a0466212c65d844f19a045c4a0e150b2dee5bc804b8fc1197834f821385c42baa5c14b78044a07b03348b7787e116c20720b770030⟩,
⟨2092,0x3d01d80e8072836019a0c905c02a4110087,8,0x1f163cb0b21966c247648e89e89247⟩,
⟨563,0x12583f415209904382000e2061,47,0x4770a3590881da23b3c8b281d12c6e59acb368e521e4c3d0ca63082c1ab008cca89044f19a0457c8b8941c2a165bdcb79009719a43f0465e0014075002042e206a71976004422503d82a585c14b7807e116c20720b770030⟩,
⟨2017,0x35016807402e016007803801b,4,0x2a7c15cc17902fe⟩,
⟨456,0x92c15209904382000e2061,49,0xd581058535441d8cf019c227682cc09b50fc202900618dcf046620cc5b081c81a7c109c04085c4073e00442b9115f22e25bbca9615462baa57bca0e150b2dee5bc8b77009719a419bcade17052de000c022503d80d4e32ec7e08cbc⟩,
⟨563,0xd7b69bc4960fd07c83241520a104c824010c080030814009a01f,38,0x6f9913917fc3db05b7119721f419c084406280c5a1a9c66815bc2e0a3f04b0d16321bbe1ccc95b0dd32a2c4dc8a89141c2a165bdcb7916ee19a45af86f190082320457c8b896f0⟩,
⟨563,0x69bf37424b07e83e41920a9050826412008604001840a004d,46,0x6fb92711f183e2c9ab14862202305c7b60669224e1798301857704663134a50857219a0457c33795bc2e0a5bc03538fc12c785908b0d0ddf2db85b6c6f292b62a245070a8596f72de45bb866911712d7c378c8041190⟩,
⟨563,0x12583f415209904001c40c204d,35,0x51ac9fb916516f837685e102331976113c22503d819a03f046f116681bbe1ccc8af92b62a245070a8596f72de45bb80180cd222e232f0b5f0de3039040208c80097⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨563,0x92c1fa0a904c82000e2061,40,0x18ee19c0a358c4422ca37685b0823326e41ccca890cd022be45c4a0e150b2dee5bc8b77009719a419bcade17052de000c022503d80d4e32ec7e08cbc1bc45af86f196681bbe07208041190⟩,
⟨349,0x3757b50d91e5dc3f00f907003601820a9050826410006102f814009a01c,9,0xdd3257018a00ae86040b9445188a606a7⟩,
⟨349,0x92c15209904001c40c204d,76,0x284a2e645be13ea174637983168d0a1aba203440985771076212c2df07b6148a10ac0ae85e30fc0275c5298c0d17d231f069f06690ce016606a18b7916e61f88227857219a045c4b7795d52bde5070a8596f72de45bb804b8cd20cde56f0b82844a07b01a9c65d81171f8232f0b6d8de52d7c378cb340ddf2c1459ec6f016701bc2072080411901b9e08ccb780030⟩,
⟨927,0x19bb03880e8062011,3,0x1ee02100423⟩,
⟨1470,0x24b06082a413208003881980c202d,51,0x49ac7ca0fef1fce4e2862209d50fc01fb8af7941c2a16025c669066f2b785c1422503d80d4e3f0465e0de21bc25af8b210de32cd0377c6e782332de02d840ae8ce11a9a3428b7191b6228c5b6c6f281c8201046408a60cbb2dee5bc8b770030⟩,
⟨1470,0x125830415209904001c40d8061,41,0xfa827d42e8c40687b80b7c342841d884b089445c4aea97052de05070a8596f72de4025c6690fc1197859a06ef8b6102ba5bb801816e3073e46d84e511462db637940e410082320453065d83d8⟩,
⟨1470,0x92c1820a904c82000e2061,33,0x123a27a2491ca6a8cf019f235602df16e3236c45188a60cbb2838542cb7b96f2012e334865e0de32db637940e410082320373c11996f016c20574b770030⟩,
⟨349,0x4960a904c82000e2061,43,0x3ea07b29278298c3e2ca6a9258256c54509da129c1bb416f85b0815d04665b48b4016682c845af86ef8de303903f046b70cbb089e0f6066810082320457c8b8941c2a165bdcb7916ee0060025c6690cbc⟩,
⟨456,0x7e83e41e00e806c03041500a104d8264120040,13,0x11422350287cb63965b2c925894b5d96bf27344f10399915f⟩,
⟨563,0x1258304132080038818406201c,11,0x16282d8840f0e8a106465d83d80ae4464008b815d⟩,
⟨1470,0x69bf3a20a804001c40d805001d00c005800f,9,0x6fd072e1e88425883e084e5754b8296f0⟩,
⟨1476,0x1a6fce8892c1f80a804001c40c203a01800b8022005,10,0x20681350dfa030c6e784272baa5c14b78044a⟩,
⟨2099,0x69bf3460a804f02000e205001800bc02200f,10,0x3d107451080180c1cb8384084e5754b8296f0⟩,
⟨563,0x92c18209904001c40c2005,42,0x20681330e8a180c2c505c410660204213823301480674353844a0ae454b0aa315d52e0a045c8a611461b9e072054d815d2838542cb7b96f22ddc33488b88cbc012e464022783d8197635b8b780030⟩,
⟨563,0x4960c104c82000e2061,37,0x6c9051c10343d102be0e8a0e7c6a691b613945b6c009023303902a6c8a3114c1adc32ec22783d8201046408b895602e0a5bc0a0e150b2dee5bc8b770030012e334865e015d⟩,
⟨1037,0x33a20c005401c4062011,3,0x1c6420c842f⟩,
⟨2099,0x34df9d106002a0100071030816809a03a010006c022005,19,0x1f7806087e40fc20e581c701190ca22680aa3157a084e5754040840d089454b0b8296f0⟩,
⟨2128,0x674449614008803001500800308140074030010007c022005,10,0x1118071057c1ed838c8651071c02a42b90081⟩,
⟨2251,0x24b04c821c10007103080e805c01c,72,0x15800a3c56a8bb01e523b4042005f411da06c447c874019c219004d8032e0fbc19442da07190e8c1d1415f0b2f0360088cab915902a4601c43f7153e2a7a1f842b991712b405070a8596f72de4025c66904272baa399865e0014075002045b088330cde56f02b916ee10a01034119957a2a585c14b78003008940f603538cbb026a00440ae8117⟩,
⟨1016,0x125826410e080038818407402e,60,0x2cd43cf4b1a0b5f211046d090293d111e2313467808f9087c0cb81fc00a20dfa1c6415f022300e017c44658135089e464066811712a585518abd141c2a165bdcb790097197834f8213840d2baa3348b778b6110660044119815d022e19bcade17052de011282b903d80d4e32ecb770030⟩,
⟨1086,0x69bf3a20c005402000e205001800bc04000f,11,0x1c643d1065110800e581cb957a084e5754b8296f0⟩,
⟨1016,0x49609904382000e2061,58,0xb340f3c1ca453183da8b611ab43574681077200e421000d4828e044604cc3d102be0e32292432885930fba0fe021f00810028399800886a7197615c88b88d862a585580abd141c2a165bdcb7916ee012e32f069f0427081a08cc0ae81172baa5c14b78044a07b03348b778030⟩,
⟨2251,0x33a397712584401800a80280100074030017008003c011,9,0x223068e0af82bb87b60e3229142b91190⟩,
⟨2323,0xda869bc3901c607b83a01b00cd06482180e206a028010406002d0120080022005,19,0x4ffc6fd13f71f4c3e949e88d1805b633c06708223065c01c4b7b96f22ddc54b0b8296f0⟩,
⟨1086,0x1a6fce8892c1f20d806483001700a804302000e206101d0080022005,44,0x5be1e8837e891311964dc4a8901350b882d8421f08501066020417f05722a5855e8a0e150b2dee5bc8b77066f2b7834f8213840d2baa5c14b78044a19a45bbcb6d8de52d7c378cb340ddf2cc637808041190⟩,
⟨1476,0x33a397712584401800a802801000740300170080022007,5,0x22b03da0af84658719⟩,
⟨2099,0x3757ac912587e03400f907403601800b80508240100061028010407e01f,22,0xa3d937117fc54506268c0126e0477033686701ba642202c5861d0c5a33482b90cd00cde56f0b8286a7⟩,
⟨2128,0x33a3977125844015005002080e806002e010007802200e,8,0x6cc15dc37e8745057c08ac2b91190⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨680,0x34df9d112583e41d00d806002e01500a104302000e206101d00b8022007,33,0x77a0dfa19001a385e20aee088c15401e210a020cc32885c40d4e113c22505722de45bb8a9615602af45c14b78040d2db63794b5f0de32c64377c8041190⟩,
⟨151,0x49609904001c40c203a,59,0x44209b88f6c26bc449c6e988ed0c0620244d803fd0ca210909c687190e8c1d1415f02db045607b81540000087c1a9c65d844a05fc15c88af91712a5855e8b8296f02838542cb7b96f22ddc00c004b8cd219781034119815d022e0f60b5f0de32c34377cb6e16db1bca0fe08041190⟩,
⟨48,0x24b04c82000e2061,22,0x5228651139e164c04b96db1bca0fe0206823302ba045cabd17052de000c03538cbb07b015c88041190⟩,
⟨151,0x125830415209904381c40c2031,23,0x5af439991712c8250706d68f092a165bdc6e796f22de05bb8059089319a432f065b8cb60060455c8a88cbb⟩,
⟨279,0x1a6ed36892c2000ea06c83241820a9050826410e07c03c0140060011,32,0x2d8e58fc9dd0f33299239f01d400811a7a54b09498dab1b9e5c148da11b02714527c6d60ae7224845c43538b2d23205bd0b7896ec22ae00446a71151⟩,
⟨349,0x69b84960f806082a4132087038818405a01f,66,0x768870e28d41bec9c504a60e94264c45611651cdc0304b35966d0fc8394c5b2143211d64d080e90f3f17442e941c3038b071c15c880411900f60455c7e08014022e3760b7b86521b5a35388a88cbc19a4373c65b8dd3197055b41d400812a585c146d616f42de25bb05148a72196c00c03538cbb002211281ec0097⟩,
⟨349,0x34dc24b07c030415209904381c40c202d,41,0x82c29ac2d8067787e40fce356006085f202ba455c7e08011022e025c6ec044a07b05bdc3290cbc2e0a373c6d616f4196e34f46b98d882a1236b4b7896ec145229c865b00301a9c454465d8cd2⟩,
⟨349,0x1a6e12583e01820a904c821c0e2061,79,0x513088b146a09c036688d3938a094c1b4c3a5121c132622b08b28e6e063859acb3685e61ca62d90a1908eb2684074879f8ba2174a0e201cb03940f7206d00ae805604460ea01cc00812ada5518a960dd31b9e5c1432916f71b5836b43539008232032e0b7a16f12dd81ec08ab8fc1002800444e5914c228c35388a88117012e28a45390cb6196e3760018044a07b032f065d8cd2⟩,
⟨436,0x369dac8d4de9b84cc24b0e403c81e00ea07403801b00c906082a4142099048023810e04e,10,0xeb91b41ca62e445d10ba523203f0400a0011⟩,
⟨471,0x1bd7da76c8b4dc26612583e41e00d806483041520a104c821c0c205002000c005a011,40,0x16c646d0a230c4c1ca6109818e05ed16c017c82d8830d070c06d002b03a804460204aa3152c0d4e113c8c80cd01f825b884e5914c228c4abcb7b95092de25bb0514882122a233480388011⟩,
⟨471,0x3753b4ed9169b849610007c83c01b00c906082a414209904381f00c205002000c005a011,36,0x1f163cb092b93e425ae4e609ca91a70e945b1cb518e6e2c865aecb5f87332a244e686e701d70fdc40208c807b022ae20848a893421c7c5424b7896ec14524abc7e08cd2⟩,
⟨436,0x369dac8d4de9b84cc24b0e403c81e00ea07403801b00c906082a414209904380bc02200f,4,0x3680e201d4044f⟩,
⟨151,0xd37092c1820a904c821c0e2061,67,0x3e2c796125727c84b5c9cc1395234e4a103a516c72d4639b8b2196bb2d7e1ccca890dce2a5802040da07b90f94075c9a10e3e1a7a2084a8496f72df85bd4b7f8160255e057408b8d4e139635b866906a708940f6066810082320376065b8cb62de85bc4b760a2914e400c03d811571f8232f08a6114622a232ec0088097⟩,
⟨151,0x92c1820a904c821c0e2061,45,0xf8b1e58495c9f212d7273045808d38fe7250859acb6396a31cdc590cb5e16bd2d765afc9b8151222e250706d6939a2a165bdc6e98dcf2de45bc0b7700971adc334880411901bb032dc65b0cb80060455c7e08cbc⟩,
⟨151,0x4960c105482640e2061,34,0x6d112b71b5a4e68b7b8dd31b9e5bc8b7816ee2dc628a08db16232d945af8b6d8de41bc4378c6f2809722a245188a60cbb201046406ec0cb714e432d865c0030⟩,
⟨279,0x6c8b53624b07f83f41d00da06c03241520a604c823810e04e,18,0xa3511651da259ac1478e5328644d080e90f3f17442e94b7891571f82005000896f7⟩,
⟨349,0x1a6e12583e015209904381c40c202e,56,0x16c032cc3f2031c0182449c2f906050b6a0e1808b8056044601c438507c30d4e46403d8115715ce2cb4b7b86521a9e291c65e0cd2189836b4a518c5d1b9e32dc6e98cb82a8c0ea0042152c2e0a36b0b7a16f12dd828a465d8cb6148c29c80180011086c025c22503d8⟩,
⟨279,0xd37092c1f00a904c821c0e2061,50,0x416144229ac50c8a6493421e4c3c9408b8ba5071005741d400841a7a54b06b98dd31b9e5c1432915091b1036b06d68cd2089432dc65c16f42de25bb08ab8fc1002210d81ec0d4f148e2b9ca518a46012e32d85968cbc145229c80180cbb⟩,
⟨349,0x6c8b58e1f808003e41d00da06c02e00fc07c,6,0xa890dc626e44db46bd0d88⟩,
⟨352,0x1b22d37092c15209904381c40c202e,65,0xdce01824e503f212d316c04f649ff8f650392491c92892581f523e9476b0f8b2d0459acb6396a32cba1c3873716432d7a5aecb5f815d1af43620b7b8d6e089e0f6066810082320376065b8cb82de25bb08ab8fc100222b9ca518a46196c2cb45148cbb255e045c65e08000e141ec03f707c3148e29c80180097⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨352,0xd37092c15209904381c40c202e,44,0x29be498ca630fa2248e3b5897c8f8b0e1c39b8b2196ba2d7e4dc8a890dd31b9e5bfc0b0070a1000334880411901bb032dc65c07b022ae3f045238ae72946291804b8cb6165a28a4539003019764abc08b8cbc⟩,
⟨436,0xd916b1c2000f907803a81c00da06c03241800ad0548284136099048021c0fc07c,40,0x2912371878b9394233e46e8844146a1ca643e887e11081eca3db07968ed425c04b707c596822cd65b1cb460e6e2c6e590cb5e96bb2d745afc7280d7a02ba54246c4100822ae3f049579245⟩,
⟨279,0x69b84960a904c821c0e2061,54,0x159870e044639b889380702d7e18142da937201520210a89152c1b9e5c14b7f81b40fa41f500b012af022e2b9cb7394a3086c291c5230d6e19a41a9c596844f08940f6066810082320376065b8cb619705bc4b760a2914e400c065d91571f8232f004b8011⟩,
⟨352,0x364623110e83fc1f20f207803a81d00d806002c41520a604c8240110087,13,0x14df24c64be4a63108e1dac491c922870e1f16455cb219649⟩,
⟨279,0x4960a904c821c0e2061,53,0x11ba272846cc87d10fc22084f90a630e521ed83cb07930f2d1da80580b3596c72d1839b8b5e96bb2d745afc72813702a2445c4a0e0dad2a165bdc6e98dcf2de45bc0b7701171adc334822783d819a040208c80dd8196e32d865c003022ae3f0465e0097⟩,
⟨151,0x24b05482640e2061,31,0x5bc869d96ee1b4e28345230ae72dbc5284b6e16be2db6378c6f28117148a025c8ab8cd2165a32f080411901bb032d8b7896ec145229c80180cbb⟩,
⟨279,0x24b06c82640e2061,32,0x8001ea84e5874701645bb8b79170529445bdc8ee1205294636b06d68ae722e21a9c5968cbc089e11281ec0cb62de85bc4b760a2914e400c065d8097⟩,
⟨436,0x69bb3a024b08802640e2061,11,0x26421b0a4722a21a9c65d844a07b029c80180097⟩,
⟨436,0x34dc24b08802640e2061,14,0x11182be07301d1c0590a4603681a9c65d844a07b029c80180097⟩,
⟨436,0x34dc24b04c821c0e2061,64,0x22043db046e135e083c23bc37d877204dc09e83d58133057c593c3a416bf2dce34f49b90436148e185852315121ca007206e90dce283a457ca8496fc2dea36b0b7f95d32a6a5570b82952a2a5054b00da0d6e19a4113c1ec11901bb032dc65b0cb82de85bc4b760a2914e400c065d8097022e00447330cbc⟩,
⟨471,0x69bf3a024b0e403fc1fa0ea074036019209904b821c02200f,10,0x5d2838628644d083028e521da03b3c76b0e66⟩,
⟨471,0x33a024b04c821c0e2061,56,0x233e3c5ca44908828d643e887e0f6c03ae020415a09a2271c2740a5186a708943340008952c2e0a072053900971b9e32dc8c8044f07b032ec6b70e501ccc5ae8b1b96bf2cd65af49b8141c2a1632f06690dd81ba65bc065c115f1b5a5bdcb7916ee036832d80180117⟩,
⟨151,0x24b04c821c0e2061,53,0x144616c8394c4788b610ee401c813d022302661e8815f0a0d0e3210340eb966b2d7a07209b8115f283836b4ab0152c2a165bdc6e98dcf2e0a5bc8b7816ee036839980088d6e19a41a9c65d8cbc089e11281ec11901bb032dc5390cb6197000c004b8117⟩,
⟨151,0x12582640e2061,32,0x26e454488af941c1b5a542cb7b8dcf2de45bc0b770a282dbc5b70b1196be2db637886f18de5012e045c65b0a72196e376001810082320334865d8cbc⟩,
⟨136,0xce8038013c09c03881840b004101b8080022005,6,0x4400df0b981814b6f042f⟩,
⟨279,0xd916b1c1f00ea074832415208003501680b0037,9,0x17052dea578869e893b2560194869716f4⟩,
⟨436,0xdd5e9b81b20a904c821c0e2061,67,0x374c5d814a017444ee879f94c01b9e074073e0c72010c0ea0336866c0c6c0204ade157a2a585c142250a90085e449000a16f72a1258f8b210f941f825b2c7f0811718b62bb88b48b2d2de25bb0b7289401adc35380440011228c45301ec06a722e2310c4788a7219a439c07929342297045405460a4a276e025c65d8cbc⟩,
⟨436,0x69b81b20a904c821c0e2061,59,0x528032113a518f8374848789511b3419b4af100b01230245c68e8dac03685b447f08117294a316cb7a0d8815dc5bc44a016ec1a9c5b940440f25002239c06b70cd20d4e2cb42250a72151e2a30548042f07b045308a3134211f223c4a5c1150276e32ec5250097188645c48b48cbc⟩,
⟨136,0xd9167401c009e04e01c40c205802080dc040011,13,0x16db0024174430985cc2db8022030296de089429c821788f9⟩,
⟨436,0x34dc0d905482640e2061,38,0x7cc96421bc8378c80b8088022e316ca848aee2de22500b760d451bf806d08b49171188635b866906a7165a0f605390a8c149445308a308f1268452e08a813b71976025c7e08cbc⟩,
⟨456,0x674015209904381c40c200a,65,0x14d60fd833c495916f41a7837386d60d741b62306861107e70634017002c82ee0bd0088c054809c02f605e803800df1e0e00447380cd219782a30548115e26841814aba05e20b985b78aa095752a52109cae9157708940220b7f97052af4207c539042f11f223c4a5c1146229845409db8a4a012e0f603538cbb⟩,
⟨471,0x16007002000c205b028008003e01d,3,0x19c031305eb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨456,0x34dd9d005482640e2061,52,0x24de53247c68f9c1ae830bc0eb8d3d1b125bd4b7896ec1a7e37f06fe81c80110109cb7f95ba2ba45c14abc15772af41730302881f2dbc3348353844a14e42a30548042f07b045308a3134211f223c4a5c1150276e32ec52500971f8232f018501b4⟩,
⟨563,0x23106c02e016e0b00548264110087,6,0x8808f041ed8590cb0f8ed0⟩,
⟨680,0xdd5ec8b4dc0a904c821c0e2061,70,0xa1e8b60272a0c341a214a0174451f8a350f3f1b9e25580e90086075018d8040957a2a8c54b0b8286a7089429c8547042f07b023c4b710f071520005000896b92d965bdcb1f049422103db87928a8f299a396c87e0f6c2c3c59087680f99255808cc7e0915e19a42a305251342297045409db8cbb012e06d065e15092de25bb0b7281c8⟩,
⟨176,0x6c8b4dc0a904c821c0e2061,81,0x9cd05ea4b24813903301023a209f213cf07503d947d2895626ae3d007988bee18b630686010c2f016034746d602a81b34396c7b710fc22023db0b0f16052c8458f871e0f99255835e8a848d882df435b8353844f089429c85478a8e085e0f608a308f106143538b7a16f12dd85b940e400111da03c947838a9019a459b4b42023303683f0465e1342297045408af0a8c14944edc04b8cbb⟩,
⟨680,0x1b230fe04001fa0ea07483241780a904001c40a0030,10,0x9cc0d582a0e541441f12ad1a5c5754b8296ff⟩,
⟨134,0x34dc0a904c821c0e2061,75,0x50f45b01395061a0d10a500ba228fc44505f78f6e21f8442024a0f6c2c3c3cfc7a016422c7c07487ca02a81b9e39f004303a80c6c0204abd15462a5830686011705128036b4b7f80b02d965ae411980141e0e3c9476800111adc3348353844a14e42a3c5470a8c152010bc52503d822bc23c49a114b822a04edc65d80971f8232f0b7101b41a9c5bb0b7281c8⟩,
⟨134,0x1a6e05482640e2061,36,0x1f324ab0a8496ff2e0a55e840b96422db637906f18de5010c5bc4b7610172dca0720b710cd214e42a302178a4a07b045308a308f1268452e08a813b71976025c7e08cbc⟩,
⟨176,0xa904c821c0e2061,42,0x6ad01cc109a0ea0b1f0dad010200507848f071e4a3b4000886a715182a408af1342297045409db8cbb1f8232f0b7b96f22ddc54b069f04272baa5c14b78042f14e4292804b844a07b03348b778086⟩,
⟨436,0x1b2307803a81b20c904c82000d4037,3,0x25008b88c43⟩,
⟨456,0x1a42ce8e6e828011c088030415c0ac050826410006f030816c0a004101b80c0022005,12,0xfbc18f83e886130ffc180c1cb817901021a9c8a608f9⟩,
⟨134,0x5482640e2061,70,0x2d883f906de20140f707fe0fa20d680f60000039026c080b100f202240406f2883e2db621346928c2e122824fc6d081b4016034f8213881f0c6c0be8aea95bc2af45534aa3152c2a165bdcb8296f22dde5bc0b7700861f8235b866906a71978113c2250a72151e2a30548042f07b045308a3134211f223c4a5c1150276e32ec5250097⟩,
⟨176,0x3645a6e06c82640e2061,45,0x21303c8557400015df028e34f448b8dac2dea5c14b7a02df18b65bc43d50aee2dd81d1c6a716e5011045a48b88c4319a41a9c5968cbc089429c821783d82298451847c88f1297045409db8cbb1494025c043030a⟩,
⟨327,0x14108003601920c105e02e015006a03081640a004101c00c004001f00e8044014005,39,0x5b1cb5d93942a241ccca0e8dce1b5835e8b7a16f12dd8306861107491ab00c6802a032802683004639022305dc028804f007001be02a404e0cd22ae81788b82957a2a8255d4a949577⟩,
⟨136,0x3645a6ece802640e2061,38,0x11581ed03c81ca80000011028e109ca9495d22aee17300440605103e5b783538cbc089429c85470a90085e0f608af114c228c23e447894b822a04edc65d8a4a012e021818500b0⟩,
⟨176,0x34dd9d112503800e206803080a4022005,7,0x8d405e844a14e410bc5250054⟩,
⟨176,0x69bb3a224a07001c80e20610148080022005,22,0x3881d80c6c088c04095742a54335866d07980f3802c00998054089429c82178a4a11e252e01850d4e⟩,
⟨136,0x1b22d3702640e2061,36,0x45654a40f695770c06205cb6e16db03c8004800000b01b105bc4b760747202e5b9404406a7089429c82178a4a07b045308a308f1297045409db8cbb012e0218b71030a⟩,
⟨136,0xd3702640e2061,35,0x88c03880540f7200481ff96db0e8e405c40b881f0c6c55e8ab0152c2e0a5bfc04416e20d4e1128539042f07b045308a308f911e252e08a813b71976292804b8086⟩,
⟨176,0xf804c81c40c2005,45,0x63e0fbc184c37e8603072e05e43a2884d185c1df44a00dad1adc33488a600862dde5bdcb7916ee2a8c18d840f957a11f223c4a5c1150276e109caea8a7201021a9c65d952c2e0a5bc0044044a085e292804b83d8⟩,
⟨176,0x9904381c40c2005,66,0x5486fd0b621f9008c8b6127a248dc6ac0745107602e46851101221053007010f6c1ca03b40733115e010c5518ab00636103e55e847c8d3e2dde0ea004086a72a585ae8b5d935915204d08a0e00b00368109caea97052de010bc22503d82dee23c4a5c1150276e32ec5390a4a012e32f06690d6e2a165bc8b770088⟩,
⟨189,0xd3781c40d405002080a4040011,7,0xb7c3d102fa2a585c14b78042f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨134,0x2640e2061,31,0x2c00090de52db6205c39b8745017a109c40f95d52af45c14b780088010c23e447894b8228c45308a8042f14e44edc525009708940f603538cbb⟩,
⟨136,0x1b22ce8092c1d40d906082c01520a004c818006c031,22,0x88314691ed6520445f0e2d111e3b9c76808f02dd85bc464a1157294639946f2900823205b6cb6e16de⟩,
⟨136,0xd9167401d40c105802a413206002000d8062010,38,0xa2303dd21a832a87b096f11d045bb05180a1011e0385451796c22ca45814716961a1dd43a5827b0e36011015748ab94a3271c39946f2900823202928b6d83e507c25b70b6f08f1⟩,
⟨176,0x6c8b4dd9d012583ac1600a904c818006c010,18,0x1ed0caa2c225bc477316ec11d453d4a770e651bca40208c816db2db85b781f288f1⟩,
⟨136,0x3645a6ece802a413207102000d8062010,41,0x13e727f04fdc7ca0e9c118e38347790caa1928599cb0896f1117c3b9c7730f252dd823bc59689a3148e21d804400b0010c528c7328de520104640b6d83e514460f84b6e16de135e4e384e80a4a⟩,
⟨176,0xea06d03181820ba05c02d81600a004f0274132096048822010e040,11,0x38245180a252cb45870b0f161a1ee2464052511cc⟩,
⟨327,0xd7904d824c0ea06d03041740b605802a414009e04e8264122087024811c08003e01b80c402c006,12,0x37a1b982560ad3158e306076880b015b01ec08ab8e65⟩,
⟨456,0x34d99d007503801b20c806082dc1600a90500264080031,12,0x292e284c4478a181cca3794804119014945b6cb6e16de⟩,
⟨472,0x2400600200084030010,4,0xbb00ec41d68a4a⟩,
⟨565,0x1e40ea07083681b20c105d02c01520a004c824410e040,8,0x28ae3a5c517946928cc455c8ba1176⟩,
⟨762,0xd3608b044221d0d403f41ec0f206d03601820bf05e02c815209f04d8264122087,10,0xa32911a22a83cb492290a2234447b87679157⟩,
⟨781,0x37afb21d796b1b3a00f807903a81820b605802a414009e04c824410007203881a00b0050024810006e031,45,0x6141ba612bc43288ae13382f100c78cfa19d234f46b98dac15a62b1c49a8c181da213800580ad80310455ca51938e002439946f2900823205b6cb6e0d502dae5bb0b78956d2b185754af105cc0bb0181452516de⟩,
⟨920,0x1b2107c03c81d407203881a80d2049,4,0x1a7a35cc5940b23⟩,
⟨725,0xda76c8444a0f206d02c01520a004c825811c087024811c012006,9,0x2d51a12532479301cb2c8058708ab8e65⟩,
⟨945,0xda76b1832014807903a81c00da06403041740b0054828013e099048821c0e206802c0140080005,41,0xb99153c4bd86848f26234438005180a25248a4b8c96c93fb284a3d54b5516812cf859c0b2c02d5054205fc5b10f611ebe35b88ab91901cca0050657008615b0062057b16f1238229287678e80⟩,
⟨984,0xdebed3b5e5ac607903a81c00da06c83041740b0054828013e099048821c0e20680280100028005,20,0x17e80600026801c05aa58441d88137002832b8043018800f8563057b11722de2310c7678e80⟩,
⟨781,0x37afaf2d6367401f00f207503801b20c105802a414009904882000e4071028010006e031,33,0xc0c17e8260c49a88fa1ae634f41ec00df0b6a18b418695e229464e386f280122010464052516db2db85b7862181c807302bd88b90d502dd85bc46570086⟩,
⟨1016,0xda76c875e5ac6ce803a81820b605802a414009e04c824410007903881a00b0050024810006e031,44,0xd6401743fa8a1b009a20045030c18028e3b4476a04e0016017302ec060522ae528c4e8138e1cca379400a16d72dd85bc4aee95542ace5770ae9013715b00620ac495df125e0048804119014945b6cb6e16de⟩,
⟨781,0x1af2d6367401f00f207503801b20c105802a414009904882000e4071028010006e031,45,0xbf40300013400c82d501be58442da83b11d003b3c31683f8026e01f00c415892bbe24bc69e8dac1af05c14186839829464e386f28014002440208c80a4a2db65b70b6f0cae010c354062181c82dd82bd88b916f1⟩,
⟨781,0xd796b1b3a00f207503801b20c105802a414009904882000e4071028010006e031,21,0x1494146239107228f031de80c348ab94a3271c39946f2900823205b6cb6e16de2dae5bb0b788a4a⟩,
⟨781,0xd9167401d40e006082c01520a004c8244100071028010006e031,68,0x28ca3b448768e7b24b04f34a628f8a0e643c9082190fa23c4464417d1341296e3d407af8a3014204cb87220e071c923914b5c9661145e5b4cb2916222c0a5878b0d961a1dd038a47790eea1c4a3a5827b0e36061a5b5cb7616f1188a32a06430caa0aba35b804307b022ae528c62e938e1cca3794804119014945b6cb6e16de⟩,
⟨1016,0xce803c01d40e106c83041600a904c8100062010,29,0x13fe1c5e5a78b20161c2c220f689a1088f2a0e5418a6f14d422fa45c011a915729464e387328de52010464052516db07ca0f84b6e16de⟩,
⟨781,0x36459d007503041600a904c82000e205002000dc062010,27,0xf74a231342145e5b0874e0e2d1d2c13d871b03f8061a15746b7115729464e387328de52010464052516db07ca0f84b6e16de⟩,
⟨781,0xd9169bb3a00c105482641000710280100062010,34,0x4b48a30111e473074a8e8e277c3ba871b0caa19285bc4b760a2029ea0c340431157294639946f2900823205b6c1f28a2307c25b70b6f09af271c27405250088⟩,
⟨1062,0x3645ac7d1f08c01f00f006d03601980c805802a414009d04d8264122087,26,0x768946a1cee43b49ff125324ac49607ca0f8a1e484b3c821903821f45984b50961a1c603d407038ef21c66455ca848e65⟩,
⟨1086,0x1b22d63e74049619e07c03d01cc0e106c03181780b805b02c014809f04c8238110010,24,0x275e41749a012011e3c51a887e04eb07b44d0871995092d723894a5183e5271c3b3c6f2900823205b6cb6e16de⟩,
⟨781,0x6c8b4dd9d005482641000710280100062010,54,0x759043e29a0435c7930f2d1f18428882592451eaa46442130f611ea0381cb5083dc2c4458b87790e251c663a586550c941d30542459696f115d85bb04d209a3148e0c346b7008622ae528c7328de520104640b6d83e514460f84b6e16de135e4e384e80a4a⟩,
⟨1457,0x1b7ed91eb235379fc07c03a81600a904c824410e08003c81c80e20580280124062005,25,0x7d221421f686ac0dcf16c03c980c78190032e342866a899c15ae25b869f0c2803102f0c591958c2baa5788b8296ff⟩,
⟨1476,0x6c8c1e40ea06d03641920b00548280132087,7,0x38bcb21961f255a45b08ab8e65⟩,
⟨1457,0x36fdb23d63ea6f3f824b07c03a81c00b0054826412208704001c80e20580280124062005,4,0xb62321c6558086⟩,
⟨1618,0x36460f907903a81b40b00548280132087,6,0x7178e4925863bd08ab8e65⟩,
⟨1714,0xdbf6c8f58fa6e12583e01d40e006402d81600a904c824410e08003901c40b005001d00d8062005,8,0xb622bd0b7608f011605bc86558086⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2028,0x3647af4d63e9b81d40e006d03641820b0054828013209104382000e205002000e8062005,23,0x2c8c57a0bc31aa025003590a13190e19482e20d791b0e54206b70a4a1cca5754b8296ff2de432ac0430c43⟩,
⟨2081,0x1a6cce803a81c00d906082c01520a004c810006c031,12,0x390232047814a31bca40208c816db2db85b78b6b8a4a⟩,
⟨2022,0xd91e7f02000f307503681820ba05802a414c0a004e826412208003901c40d4050024811c080005,22,0x56b0cd50fcc06403e90dcf21444520b201657145e48446b7115714945754b8296ff2a0a4ce858e11cc⟩,
⟨176,0x36479fcce803e41d40c105b02c01520a004f026412208003901c40d4050024811c080037,34,0x2560ad70de833540c806141b9e374c9e213c50fcc3b5027000b00b9817603029157271c0048732956d2e0a5bfc3290de520104640b6d96dc2dbc528c5250ad8⟩,
⟨2022,0xdd5eb1b3a010007c83a818c0c105802a414009f04c82441000710340140080031,37,0xb791b9e2d8850a0f5f1ab0584c5e2165a100847c83850e45039c590051787b022ae528c9c70e6500280048aea97052dae5bb0b788ecf1d003794804119014945b6cb6e16de⟩,
⟨176,0x34dd9d007503801b20c105482641000710280100062010,61,0x1431174a3d7c561961319aa59080c80e441b9e52509e207e61d0002c056c01881638541c6c093420ca445d48bb81c815ec25000da08212dce5b5c6a816ec2de21fb06218d6e22ae00487328de520104640b6d83e514460f84b6e16de135e4e384e8158c2e0a5bfc1868c46010c3174a518a4a⟩,
⟨456,0x3647a6e12583a81c00da06c02d81600a9050026412208704001c40b405001d00d8062005,19,0x2f805828b0815e81ac86438d791dd019486c395082de25bb04781157188c5bc86558086⟩,
⟨1714,0x1b23d63892c3320fe07503801b40b0054828013209104382000e205a02800f806e031,27,0x27b05f00d1212e6252c43088fa1a7c254c4a00c871af219485e28d872a1035b88ab96fe2baa5788afb1705188c02186e996ff⟩,
⟨2022,0x6c8f58c2000e006402020fe07c03801980c105c02d81600a0048822010e08003881a00a004001f00e806e031,23,0x1b9836987f5115c2f104c8885512a223e8a5b8dad1adc55b4aea95e22e0a4d086e996ff2dae5bb0b788a4a⟩,
⟨176,0x1a6ece803a81c00c105482641000710280100062010,66,0x5e2033c174a2de4a18817f1b9e541c57b13c40ca44abc3f30d2e1c885bb05b116f10d6407201b20f501ebe3a085030a301c2a28409a11641145e5b4cb2916051c5a5874b0d0eea1d2c13d871b00b00aba455ca518c5d002439946f2900823205b6c1f28a2307c25b70b6f09af271c274052515992baa5c14b7f830d⟩,
⟨176,0xd3767401d40c105482641000710280100062010,30,0x1ee9446268428bcb610e9c1c5a3a5827b0e3607f002c02ae8d6e22ae528c7328de520104640b6d83e514460f84b6e16de135e4e384e80a4a⟩,
⟨456,0x19d012584041d60e006c83041600a90500264122071,27,0x52509ff0e2f2d3c59007aa8e061d1c2cb40d10ae11adc02188ab94a318ba00487328de520104640b6d96dc2dbc4bb8a6894db⟩,
⟨1714,0x19d008083c01d60d806082c01520a004c8244080031,33,0xe1b11e24ff84b48f941120223c7928e95274e28c08e616a11d1c3bc87750e251d2c38d88ab94a3271c39946f2900823202928b6d96dc2dbc5344a6d94ed⟩,
⟨176,0x69bb3a00c105482641000710280100062010,25,0x14691d2e45d88ba145703901ac851014ed016035b8a518de520104640b6d83e514460f84b6e16de135e4e384e80a4a⟩,
⟨2022,0x6c8f4db9fc12583a81c00da06c82c01520a004c824410e0800388140062005,13,0xaf40b62171062196f2195635e46428652194e0218b7896ec⟩,
⟨1457,0x6c8f4db9fc12583a81c00da05802a4140099048821c10007102d0140062005,18,0x5f00b05161016c457a0ee80fcc321c3290d792de4329c6428cab010c455cb7896ec⟩,
⟨2022,0x1b23d1f03c01d40e106d03641600a9050026410e080,9,0x1469117c3b9c477917622e825407328d4f⟩,
⟨2028,0x6d43647a9b0d403381980b805802a411007903901c40d405a02c812406e005,16,0x1f141bec92386da129833c066d019717cc2e885b00b0516222c20b8296ff⟩,
⟨2028,0x6c8f5eda6dd1f092c3500f2075038419c0cc06402d81600a9050026410e08003c81c40b4005,32,0x17fc3bf04b9899227c625306780ce0032e2d84b790af40fd83c286928d3e1af235f847d093f1b7623bc9a10d6e22ae3994af117052dfe353cb761446⟩,
⟨2028,0x3647a6dd1f092c1e40ea070836819c0cc05d02c01520a004c824410e08003c81c40b4005,18,0xa60125627f03c107cc8e0d0fd858687740ef21c60313471287e61adc46407329157⟩,
⟨2037,0x92c38c19007983a81c20d806602e81600a90500264122087,13,0xe7a27ce3a047068ee0268450c4a8394de29103994a230e9c⟩,
⟨176,0x34dd9d005482641000710280100062010,37,0xdad0fd819483fa8e9c07b8599cb088e251d2c1f982d896e71348268c52380b0061a35b88ab94a318ba00487328de520104640b6d83e514460f84b6e16de135e4e384e80a4a⟩,
⟨781,0xd9167401c00d906082c01520990388144080010,41,0x13a714600f44b2d16272c40584cb08160f143c38747038e4516c4384457c96d715ec5bb08bd116c2de232a06550d6e010c455ca518e652daa3a5c5ef83e51bca40208c80a4a2db60f84b6e16de⟩,
⟨977,0x36460ea03c81c80e206c0350198092005,6,0xc78cd51a0853a8b8296ff⟩,
⟨1457,0xdbf6c8f591a6dce809984960ea06403041600a9050026412207903901c40d8051,36,0x1fd63e1c74a124729ae33c068c0cf207a238bcb20161c1a7c5844b078d431c3a2d145b00ba515f22bec57a16ec22ae4e380090e651bca40208c816db2db85b785ef96f2⟩,
⟨2081,0xd91e9b33a00f807803a81c00d906082c01520a004c8200080031,4,0x128020846a80c43⟩,
⟨2081,0x1b23ce803e01d40e006c83041600a905002641220800388144080031,30,0x2d88d790b88329cb7896ec10424d084478d9a1afa30a06d68d6e29463794804119014945b6cb6e16de10f221e8655808618865788b8296ff⟩,
⟨2081,0x33a00ea07003641820b005482641000710288100062010,23,0x2c0c57b13422de2223c65395072a0c19488b88821061a0218a518de52010464052516db07ca0f84b6e16de⟩,
⟨2081,0xd3767401d40e006c82a41320800388100062010,37,0x8ef12803b983291611194e32507b096f11c0e5bb07088d4f1346291c4108c431adc02188ab94a31cca379480411902db60f9451183e12db85b784d7938e13a029285ef80b0⟩,
⟨2099,0x11203a81b40d005d02c01520a004d8244110087,7,0x3a047f68e791c205888b089008⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2081,0x34dd9d007502a41320800388100062010,30,0xb788c942dd81f984d18a4707f0208474b08331adc02188ab94a31cca379480411902db60f9451183e12db85b784d7938e13a029285ef80b0⟩,
⟨176,0x1a6ece802a41320800388100062010,27,0x51a48bb117403901ac851009a429da208474b8bdf016035b8a518de520104640b6d83e514460f84b6e16de135e4e384e80a4a⟩,
⟨327,0x6bcb58c230114889443a19007c03c81d40e006d033c1900c105d02c01520a004c824411c08703c01c80e206c03401680b005002000dc062005,46,0xa38a062aaa3f48399058f1da8138081c0acb05aa464419b82a103100ec4acc958c2ada34f4b828d731b581ec080411901494005065700861dcc38bcb2011572c383540b76162006c83d400bf8b621ebe399457b16f1⟩,
⟨1714,0x6c8444a1fc0f604001e40f007503a41b20d506602f01700b205481f00f207203601a809a049,12,0x19de34f435f0d7824ac1b406e70dcf24684a5c6bb8d3f⟩,
⟨136,0x1b22d3767401d40e006c83041520990388100062010,85,0xdc623ee4e5081b104c221046e88c88f581ed63dc4a3f8ed127f81ac86b50d6b028e2d889fd8f501ebe5a0cb0996a32d185880781965b2cb25968b2b96561456484450f0d771c8a34fcb6b8d5015ec5bb08b916f1188a32a06430caa011035b862e801210f822084420cae010c310cb4393301dcc381871796402c3828bc8ab8dd801600f94a518a2307c226bc9c709d01cca3794804119014945b6cb6e16de⟩,
⟨327,0x3647ac813303c81d40da06c83041740b0054828013209104382040e206c0340140080005,37,0xacb066e51185d2817f031001f06b60b6015e85bb07060a112426373c6e98d6a1ad636b495692c31adc464052516f2188638bcb20161c145e455c6ec0e652b185664b8296ff⟩,
⟨136,0xd3767401d40e006c83041520990388100062010,61,0xacb066e2e940bf943116c44fec7af818800f85a0cb098af62cb450149088a1e1c8a5b5cb7616f1194e541c0a395992b185c14b7f80881c5e3818b20161c111a28bc6b71157294600487328de520104640b6d83e514460f84b6e16de135e4e384e80a4a1bb021f04410884016032ac0430c43⟩,
⟨136,0x69bb3a00ea07003641520990388100062010,63,0x23bc4968dff1da230307419247182c2f805d10cf015b02b1c5618cf203105788ac603d115e834f8b828dab0b8819486bc96ff2dfc329c6428c942de25bb06a789a3148e02200090e651bca40208c816db07ca288c1f096dc2dbc26bc9c709d010f8220844200b0188c3174a518a4a2de432ac0430c43⟩,
⟨2081,0xd3704001d60a904c824408003a,2,0x51009a4⟩,
⟨136,0x1a6ece803801520990388100062010,71,0x4b3c9728f2427283e2863914d6248e0cf4a6b8cf002fe3460679036416c00f447a80f5f2b32373c57a0f0a1c0e34f8b828d6a1dd03bc86bc96ff190e329c6428caa2de25bb06a789a3148e28bcb6416111dda3a5804416f2195602188ab94a3002439946f2900823205b6c1f28a23135e4e3843e08841042376005803e12db85b784e80a4a⟩,
⟨1016,0x1a6ece803641520990388100062010,60,0x11de3b9849696111818387c5f70ba2158e2b0c0c415e22b180f44b828dad2dfe360064a0af42de25bc8b760d4f28d6268c523917622e845f48b803f8188635b80430c4d18ba528c0090e651bca40208c816db07ca288c4d7938e10f8220844208211bb002c01f096dc2dbc27405250088⟩,
⟨1062,0x6c8b58fa3ece8092c3500f807803841b00c805802a4132010,35,0x534021f13fe1e4c3cb47c610a220964914759104523221098b1716052c445a8471294a3271c0f707a80e071cca584474b0de520104640b6d915707c25b70b6f03e5⟩,
⟨136,0xd3767401520990388100062010,49,0x12fb1c583b809a10dd31ad835ac6d696ff084c5bc477916ec288c1fd44d18a471d380f706459667145e58447768e251d2c0fe004408211bb002c06b7008622ae528c7328de520104640b6d83e514460f84b6e16de135e4e384e80a4a⟩,
⟨176,0x3643a3e07c03c81d408003c01c80e206a034014009a030,6,0x41b15d51a7a5c146b98dac⟩,
⟨1016,0x6eaf58c26607003681b20c105c02c01520a0048822010e08003881a00a004902000e8060005,9,0x18815b0563041017051494310cb7616f1⟩,
⟨1086,0xd6367401f00f207503801b20c806082c01520a004c82441000720388140080030,38,0x35a813919fc060467d15dd19d224bc0b08d3d1b5835e01fc08ef26840e605091157294627409c700121cca379480411902db65b70b6f0cae010c310c57b0d502dae5bb0b788a4a⟩,
⟨1016,0xda86b1b3a00f207503801b20c806082c01520a004c82441000720388140080030,25,0x13421dce0fe0592117a1aea10f88ab94a313a04e380090e651bca40208c80a4a2db65b70b6f0cae010c5bb057b16f1⟩,
⟨725,0xd796b1846022911288743200f807903a81c00da06403041740b605802a4140099048823810e07803901c40b40580280100074005,51,0x10042c78813158e2b4c54e8a0613564b3c60c0fd20e6440e07688ed409c0464416a83b105420620ac60d3d2e0a35cc6d607b02010464000a0cae010c354047796d72dd829286970e2f2c80455cb0e162006c83d400bf8b621ebe399457b16f1⟩,
⟨945,0x3757a6c11284001f00f006d03641740b0054828013209104381f80f8040,6,0x5088dcf1ba62928732961c⟩,
⟨984,0xdd4ed3b5e5ac60e086601e40ea07003681b20d406883041740b00548280132091047021c0fc0710340140080005,21,0xdd223ee0f6081b11911eb03dc4a3f8ed101c251a45ff91901494596cb1016561ea0584cb2d0e65⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨725,0x1b22ce803a81c00d906082c01520990388100060010,69,0x9ab248a1ac891a03d81a7a35e01d88d6a1ad60b545b10f5f2c265a8c781965b2cb25968b2b96561456484450f0d2e1c8a38bc70313302c80587050c0a2f1bb00fe06bb8d3f2dae354057b16ec22e45be0b78830d188a32a06430caa1adc455ca5189d018ba4e380090e651bca40208c80a4a2db60f941f096dc2dbc32b80430c43⟩,
⟨781,0x34dd9d007903a81c00d906082a41320800388140080010,47,0x1f4874a0b600fce35600cb83d119aa32140b096f115e85bb045808f01b5a250050905c40ca435b8a5180121cca379480411902db60f94b790cab010c310c21395d52e0a5bfc16a808814460f84b6e16de135e4e384e80a4a⟩,
⟨984,0x1a6c07983a81600a9050026410e036,3,0x22f84780e65⟩,
⟨781,0x1a6ece803a81c00d906082a41320800388140080010,42,0x56b0ce60310210067d0b1c10622bd80da03d82dd85bc465394de29a8361418684271adc02186f2801220104640b6d83e52972310cac615d52e0a5bfc16a808814460f84b6e16de135e4e384e80a4a⟩,
⟨1016,0x1b7ed91eb234dda6dce8092c1f00ea06403041600a9050026412208003881600a2030,48,0x24ac33c07c387e71fd61f484580e941a7c25005b00d5810642be42d88af42dd835b84e816f22baa4d08773160f1ec238186be8c281b5a34b8717964022ae58704198bdf271c528c7328de520104640b6d96dc2dbc5788b8296ff⟩,
⟨1016,0x3647ac8d3767404960f207503641820b0054828013209104001c40a2030,32,0x128023c06a803f81af235f46140dad0b8819486b70c432bc45c14b7f8ee61a5c38bcb2011572c3820cc5ef938e294639946f2900823205b6cb6e16de⟩,
⟨781,0xd3767401d40e006c830415209904001c4080010,34,0x50a917115ec5bb0b788b03194e541c1fc13421dcc20cc5ef830d1adc528c7328de520104640b6d83e51956021816a808814460f84b6e16de135e4e384e80a4a⟩,
⟨327,0x6c8c1e40ea07003681b20c105d02c01520a004c824410e0810388140080005,44,0x153c33545d2819702fe32146b60b602de2383057a16ec241e4e681d88dd31b9e35ac6aa0d401b5a051c2e206521adc464052516f219560218621958c2e0a5bfc9a10ee61a5c38bcb20161c145e37608ab8e65⟩,
⟨327,0x6c8f3a00ea07003641820b0054828013209104081c40a0040,58,0x67d0cd5066e2a785658ba502fe4feca188b621ebe062003e16832c262bd8b2d14052422287872296d72dd85bc46a60ca72a0e36140a38d6e010c0048a5c8c432b185664b8296ff1c0c4d087730d2e1c5e5900b0e0a2f1bb0455c9c714a31cca3794804119014945b6cb6e16de⟩,
⟨327,0x69bb3a00ea07003641820a904c81c4080010,33,0xf871fe64944518965a2c26583c7b08bdf028e3818b0e0a2f1bb00c3416a9157294639946f2900823205b6c1f28a2307c25b70b6f09af271c27405250088⟩,
⟨725,0x3647a3e07c03c01d40e006d03641740b0054828013609904382000f2068,21,0x119123de43e896796221d7a23184668e2b1dcc366847788f1185025007328c431a9e5788b8296ff⟩,
⟨781,0x6c8f591a9b133092c1d40cc04081e40e40710350160092005,10,0x54f0cd5174a065c0bf8d6c16c05630b8296ff⟩,
⟨945,0x1b7ed91e8f844a0fd079036819a0ba05802a414009b04c824410e006,21,0xf5e29ae4b3c882123d1e4c3c907b581cb1d9e4644b10160f1eac3d7c7038e2f2c8058708ab8e65⟩,
⟨945,0xdbf6c8f47c0fd079036819a0ba05802a414009b04c824410e006,9,0x11911d00426c7af96282c4458441d88e65⟩,
⟨327,0x34dd9d007503801b20a904c81c4080010,57,0xac7030e2f80606092d19aa23c40cb830d16c00ec46e78d6a05aa3494af1158c15e834f8b828dab0b8819486bc96ff2dfc329c6428c942de25bb06a789a3148e051c6b714a318ba379400a001220104640b6d83e514460f84b6e16de135e4e384e80a4a2de432ac0430c43⟩,
⟨327,0x1a6ece803801b20a904c81c4080010,13,0x1c8104226900a383e514460f84b6e16de135e4e384e80a4a⟩,
⟨456,0x1b22125880037c19a0cc86402020fe07503801b40d806082fc1780ba05802a4140099048821c0e205a02800e8060005,50,0x970cef02681cc83e90f24207034f48f111911af00be841100b026825b9c1cc0e442dae3540a5b8af62dd839247740b622de232a06430caa1adc1ec065700862d7238948c811572c3658786ec132e2c345904b0e8f5f1ea03a087168e65⟩,
⟨725,0x3647a6d07c03a81c00cc06402000fe0710300140060005,17,0xd1219aa21000cb8c85163a2d80b788af42dd85bc865584272baa5c14b7f8dad⟩,
⟨725,0x1b230d403c81d40e006d03601980ba05b02c01520a004c821c10007f0388140060005,21,0xd121a0621004c88d2e11f4254472208f005aa36b47740652010c455c73295e2084e5754b8296ff⟩,
⟨456,0x19d007503801b00c105802a414009904881c4080030,54,0x58e083815ec2e94b788e1c2862329ca838d8505aa109caea8dd32e0a5bfc0e40f5f1d0428c09a116411c2a28406ec0e2d2c3a58685178e36010c274062e80121dd45844b0296222ca45b4c5ef88331d2c455c7328de520105b6cb6e16de271c528c8c80a4a⟩,
⟨456,0x1a6ece803a81c00a904c81c4080010,66,0x6b60ba5109a1b68407894c0e141bec47793421f143c109238cf019aa065c5b00f5f2baa2bd07038d3e2e0a36ac7740ef20ca435e4b7f96fe194e321465516f12dd8353c4d18a4703902f7c41987b02946004873280882de432ac04316111d2c051c51189af271c27406f2900823202928b6d83e507c25b70b6f1157⟩,
⟨725,0x1b23d6469033a024b0fe07a03200fe07583a41900c1058028012208804001c40d0030,22,0x5b00e1d15f22f7c4238d9e1b684ff857a0d6e1bca40208c816db2db85b78b7914d129b65bb0a7a96ff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨136,0xd3767401c00a904c81c4080010,61,0x6151b5a23c45d103e31c36386416a8f941a4c3c94afb0dd31d2a5c149d396ff146016d465511cc0be25bc47470dd82dd83bc87498821134853d4a7692ee03905a84b6416111dd4389474b0147195652e40431157294639946f2900823205b6c1f28a2307c25b70b6f09af271c27405250088⟩,
⟨327,0x44a0f807983c01900b00548280132087,9,0x13fe1c5e5a78b20161c22ae3994a6a14de⟩,
⟨456,0x1e00ea07083681b20c105d02c01520a004c824410e040,11,0x515c5178833028e08d48ab9190149439948b8117d⟩,
⟨565,0x6c8f537a3e12583c81d40da06b03501740b0054828013209104382040f20720388160092005,13,0x30d26840ec47738d7928d2464000a146b1a9e373c6b516ff⟩,
⟨456,0x1a6ece803a81b20a904c81c4080010,54,0x7151395268451541ed08332d9058440a395072a0a08d46e78d6a1bb01f986d696ff1b003250b788af42dd8268c52381c81adc02186268c5d002439946f2900823205b6c1f28a2307c25b70b6f09af271c2740621917022fa5bc8a359176294629288ba0088⟩,
⟨456,0xd3767401b20a904c81c4080010,23,0x3a5ca2b9469104253b40e4117622e8528c6f2900823205b6c1f28a2307c25b70b6f09af271c27405250088⟩,
⟨565,0x33a00ea07083601820b00548264080010,26,0x9a103dd1c5228bcb6114461d381fd41ee16111d2c599c71294a31cca455c1f083e51bca40208c816db2db85b789c70a4a⟩,
⟨565,0xd3767401d40a904c81c4080010,50,0x97d8e2c1dc04d086e98d6c1ad61fb06d696ff084c5bc4b7609a3148e08d47248ef21c6043383fa88331adc317400916671c4a528c1ee0e65288c3a70b088e9603900f948ab80881bca40208c816db14460f84b6e16de135e4e384e80a4a⟩,
⟨136,0x69bb3a00a904c81c4080010,54,0x64c8ea32086435c9ff0e721f283c1079291c126843a389de03da1de43a4c41089a429dc53b4a6d94d125dc08d474e16a12cda5984b4c16932c5058447128e960390022051183e107ca35b80431157294639946f2900823205b6cb6e16de135e4e384e80a4a⟩,
⟨456,0x36420f807903a810007803901c40d40580280124060008,8,0x107c0a5caea8d3d2e0a35cc6d60398⟩,
⟨565,0xdeb82000f206a03401980b4058028012406e008,7,0x2ae44c1893505425788ac608fa⟩,
⟨663,0x6c881f00f207503801900b604001c40c005a02c00e8022005,22,0xac495df00a025bc63e9705046a058447d01c80730015422108f0085a354057b16ec2de232186550cae⟩,
⟨725,0xd91e9b41d40e006402000f20710300160022005,20,0x15ae33546140bc3190a01400c40b2300aa1108b788af42dd85bc8655958c2baa5788b8296ff⟩,
⟨663,0x1f00f207503801900b604001c40c005a02c00e8022005,7,0x25004780d5005aa36b414b8d6e⟩,
⟨762,0x3643af207c03c81d407803901c40d406802c0124022005,11,0x6005fa00ce009a563069e97051ae636b02210055⟩,
⟨781,0xdd5899849607e03e01a00b005002480c0022005,14,0x1cf1446174a086c5b2007c03100340ac6152c1b9e374cb828055⟩,
⟨945,0x369db21d7905200e206802c0124022005,6,0x5fa0180009a03382210055⟩,
⟨989,0x369db21d7908942f00f206d02a4140099047021c0f2068033016006e006,11,0x30607688939039625e87930ce91a12455c73288fa⟩,
⟨1016,0x1b4ed90ebcb3a024b11285e02200f2054828013207903401600a004d02480dc060011,21,0x92d0d9e0f7404f83a80b6a086c10e817f00e415c8a518de500280154009100823205b6cb6e16de⟩,
⟨1025,0x6683300da067830417409b04c823c110087,4,0x23223dc47430e84⟩,
⟨762,0x36459d012588941f00f207503801900c105b02c01520a004c81c40b0011,70,0x37d87320da833bc5d98ac3129833c81ee8401288c2e945b203f82bc054ac6e70dd22b14562cac3158c076234f46bc030d1ad435ac17d16202cac48446bb8e451a7e1108478042d2dae354057b16ec2de231146430caa0f60528c9c70014195c4d086ec0297002431744e800861a5c38bcb2011572c3839946f2900823205b6cb6e16de⟩,
⟨945,0x69b44cc24b0a403fc1fa0e006401c40d006002d0160022005,14,0x5610be0174a06005b20188019c034022116f115e85bb0b790cab⟩,
⟨989,0xdd5899849607e03e01c40d005802480c0022005,2,0x1868442⟩,
⟨1016,0xda86c8f5e9ac711083a81b20bc05c02c815207903501a00c8037,14,0x5fe8c0c24662608923894c19e033544c088fa18865788b8296ff⟩,
⟨762,0x67401f00f207503801b20c806082c01520a004c81c4080011,68,0x3963b442008c16288c3c9849c8b64298a25e80cb8d0207f05bc457b03dd1a7c35e44c088fa11e010b46a803b12c40596cb2b965624264e686e78dd32bc456306b50d6b2e0a36b4b7f82fa1a5c38bc99816402c3828bc6ec0297268428488ab89d0271c39946f28014002440208c816db2db85b78623008618ba528c5250c43⟩,
⟨945,0xf907903a81b40d906082e81600a9050026410e040,10,0xa4a0a2f1c5e51987248ef422ea45dc8ab8e65⟩,
⟨762,0x19d007903a81c00d906082c01520a004c81c4080011,16,0x188a17108b902fa07620218a518c5d271c3794804119014945b6cb6e16de⟩,
⟨945,0x3e01e60ea07003681820ba05802a41400990388160080037,28,0x23744520b460dcc272a595c51592132734373c6e98dd81ad435ac4a00dad1adc455c525147a2a0a541c99d16ff1a9832a004314b9⟩,
⟨762,0xce803a81c00d906082c01520a004c81c4080011,42,0x5638bf019aa06000c08188019c2c982210af622e20ec41ec158c2dd85c14b788d4c2dfe329c65414de29a852206c2947a05f44e386f2801220104640b6d96dc2dbc52e4623008618ba528c5250c43⟩,
⟨725,0x69bb3a00ea07003641600a905002640e2040,45,0xac717c033540c000500310033802a84422b18348416a8af42e0a35cc2e206522dfe5bf86538c8519285bc4b760d4f1346291c17d14a313a031749c70de5002440208c80a4a2db65b70b6f00882de432ac0430c43⟩,
⟨762,0x29011003881a00b00490180080022005,4,0x44601f002a8442⟩,
⟨945,0x36a1b2307903681b20c905802a4132087,4,0x2c863cd08b61157⟩,
⟨725,0x34dd9d007503801b20b005482640e2040,36,0x5f42c7057a03b12b1854b069f17051af25bfc6538c851928353cb788436148e5bb08a88a290d4e0b54a518de5002440208c80a4a2db65b70b6f00882de432ac0430c43⟩,
⟨945,0x34d80ba0588100074028,2,0x38a8a41⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1016,0xd36e9001d40e006d03641820ba05882a413208a0388168022005,32,0x158e2f8066a818000a0062006700550884349457a0dad22d845e87f80d3e25084a206a416f21956310c6bc8c85194e5630b8296ff19285bc4b760086⟩,
⟨1025,0xd91eb1c1d40e003881a80c005a02c0124022005,13,0xac717c033540c001810310033858e0442190a5630b8296ff⟩,
⟨725,0x1a6ece803a81c00d905482640e2040,34,0x6000bfd182c45a48b50af40802353c52383f819285bc4b7603b105aa1ec0009100823205b6cb6e16de135e4e384e80088188c3174a518a4a2de432ac0430c43⟩,
⟨725,0xd3767401c00d905482640e2040,37,0xac717c033780c0018103100338ac617051af22c98b7f8c8519285bc422116ec15c253d4a7694db29a2352c16a8c43010c528c62e80122010464052516db2db85b7804414b9⟩,
⟨1016,0xd36e7401d40e006c03041600a904c81c4080011,35,0x2f805840b05052e37605178af41b5a587077406521c5238d88a891572946274062e938e002439946f2900823202928b6d96dc2dbc5bc86558caa194e5bc4b760086⟩,
⟨1062,0x6b1c1c007903001680b2049,3,0x2f805840b05⟩,
⟨1086,0xd63e8f81d40e006d03601600a904c821c0e205a02480c0022005,27,0x1f0c11880711bb0088c9b606a71e14194869d0dad084c100458e00550884455ca9617052dfe32a869f0d4f1af232146538086⟩,
⟨1457,0x11088744001f80e807201f20f207803a01c00da06c03341920c004c8240110087,5,0xf4028c83d948b08e53⟩,
⟨1476,0x6c8f5e9ac7ce8092c4481f80e406602020f907903a81c00d806783281920a904c815c02200f,27,0xe185ca86052a28537476794c6256c3db07d5947b21f82ff46128c0022ae528c73292ad07503cfc6f2900823205b6cb6e16de⟩,
⟨1618,0x6d43647af4d63e7404960f907903c01d40e006c03241800b0054826402200f,50,0x7f690271e4844109f2124703a03db072c8ed1182c17108220fa51e7e424ca1285b126d84e3800a0012089e3ba0a51963e2c805984b3996842d7e5b54b02163f2c3c590879a0e582cda39b88ab92ad1cca379480411902db65b70b6f03a8⟩,
⟨152,0x6dfb647ac8d4de9bb47d9d012587201d40e806c032418008804001e40e407102800c004000f,24,0x176633545d107e71ca61f0c5b00397013020f84268de520104640b6d96dc2dbc55e8aea97052dfe349469f0d4f⟩,
⟨1714,0x6d43647ac8d4d88a039019807e83a01b00d506482e013208804381e40e2005,11,0x4f506780fa5032e3b585b00f6c22ca43f0b8296ff⟩,
⟨1016,0x34dda6dce803a81c00b005482640e2040,70,0x9ca11ba27c84f4487d11041f4a3db0a6b0f401da2396ca3206b21b9e35a86ec00981b5a19480408bdf1cb05878b6596902cda5904b21163e1cdc1a9c79a12ad1dd02bd021f0d3e1a9e10d852383f82a585c146bc96ff194e321465516f12dd835b88ab80121cca379480411902db65b70b6f0088188c3174a518a4a2de432ac04302d5⟩,
⟨176,0x1b21d1f09984960fe07e83e01e40ea04001e00e407103501a00a0030,14,0x3f38ce90f862d104090840107c575469e8dd32e0a02c06b98dac⟩,
⟨176,0x1b22d1f092c40019908083f81d40e006d036016c0b0054828013208703881a80d005a01d00c0022005,24,0x17e82c2058280b0088452dc14b8af61c923ba0b788c45195032186550d6e22ae399465700862c8258749a10dd8⟩,
⟨1086,0xd91e9b04cc24b07f03a81000710340140074030,15,0x1f9c66a87c31a2420486bf0840107c208c6a816d71ba65754b8296ff⟩,
⟨663,0x36fa17809b03f81f00f207503801900b604001e40e2068030016809003e01d00dc022005,11,0x12bc26d88ae17c026444b98953052e5bc457b08fa⟩,
⟨176,0x1a6ece803a81c00b005482640e2040,57,0xee8052e34e87248d7e2a0e11302268442087c5788ab697052dfe5bf80580a06146028946970dd81c8a39104779342145e5904716961c2c3a5b5471b0eea1c4a10b4b6b8a41145235401fc008622ae528c4e80c5d271c00487328de52010464052516db2db85b7804402d5⟩,
⟨663,0xce8092c1d40d806082c4152099,12,0x2c383f9c71b1151271c39946f2900823205b6cb6e16de⟩,
⟨1016,0xda86c8f5e9ac711483e41d80e805481a00b20570280124010005,13,0x1239248e33c00c08abf28f60a745fe8ad118005630b8296ff⟩,
⟨1016,0x36a1ac707503a01c00da06c02e81520a004d826410e07103401680b205002480c0010005,35,0x499ca430f261a142b5856c029d030030585f003f81aba356042008311bb04ae4b0f161d2d7e3bc471291571cca31186428ca72b185754b8296ff1b5a10986550086⟩,
⟨1016,0x1ac7d1f67404960ea07003601520990388124060011,36,0x7081f0c2da807100e008a804086a707f034e821304011638015422114a318ba4e386f2801220104640b6d96dc2dbc113ca9617052dfe32a869f0d4f1af2329c6428086⟩,
⟨822,0x1b50d91ebd358fa3e12586a01d40e806783301920c505c02a411008703c81c80e205002680dc018005,31,0x2b2c19b0ba518021b646b60982101e25cc606070a0df62ff49a10f8b27a83938923894c19e033540cb88fa1a4a1ec0acc95e22e0a5bfc6a78abf⟩,
⟨1025,0x6c8c1d408003f81c80e206a034014009a030,7,0x344866a884010685754b8296ff⟩,
⟨1618,0x6d435e9ac7cfe07d83601a807f03dc1d00e006483141800b805b02c415208804381c40d206002d0150022005,19,0x3040e487d2211c49147c58cf31e4c33c099f13d4184a2ff45f00d6e089e5c14b7f8caa⟩,
⟨1813,0x1b50d91e8f835019907c83dc1e40f007503681b00d406783281920c605c02a411008703480dc060011,23,0x1038403066e0e143a1c79206f51f1634289239484290c3968a3207b02e0a5868b0e8dd32a28394095696ff⟩,
⟨2028,0x6a6f47c24b07503801b40d806483001740b105482801320870388168022005,54,0x9ad94c60ca44f5060707150802374ca8a12b61bb039747280dad066c01c85b01425279e2f7c7b28fa52c8e396072788bf2c3a5afcb5c96842ce659b47790ef11c4a35b88ab91901cca113c6558c4611265bfcb738d3e1a9e35e464292ad194e32a8b788086⟩,
⟨152,0xdbf6c8f591a9bd3768fb3a024b07503a01b00c906002e015208804001e40e407102800c004000f,25,0x124719e03e2c3f396430e141f0cb368397107c026042687b01bca40208c816db2db85b78aea97052dfe349469f0d4f⟩,
⟨2037,0x36a1af4d6386a03300e8070036015209904381e40d006002d01600a8037,17,0xf8b248e3b506780f6c12f443f049c8bfd17c0455c73295e22e0a5bfc65508fa⟩,
⟨2037,0x36a1af4d6388c435019807403801b00a904c821c0f206803001680b0037,17,0xf261a141c384a60ed1130430586060c000fea455c73295e22e0a5bfc65508fa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2080,0xd63e8fb3a024b0cc03fc1fa0e006c02e016c09904401d80e205902a00e002200f,35,0x1f9006088ac16c81f0c2578ba507080e381c306051d9e3db087e04db17fa2f802b90de5002440208c816db2db85b786230c5d294655b4b8296ff195402189a108ef⟩,
⟨2080,0xda86b1f47d9d012588c435019807403801b00b105482641020790388140040011,44,0x44601c015992cf0b981c2879210fa0e1c3db07688c161800208062107f50f60311862e94a31a4a0204009152c2e0a224c6e98d6b1b9e35a8b7f8caa010c23e84778e3b22ae39946f2900823205b6cb6e16de⟩,
⟨2080,0x3537a3ece8092c35019807503801b00c905882a413208103c81c40a0011,40,0x66c01c85b00e531eca3e9472796842cda20804778e3b1adc455c732844f1956311869f0d4f1af232149568ca719545bc404306a70fd80a5c0090de520104640b6d96dc2dbc4e3862e94a3⟩,
⟨1714,0x1a9bd1f674049619807503801b00c905882a413208103c81c40a0011,49,0x139423744f909e790fa22083e947b614d61e803b4472d94691cb01ac8b3616c72d18590cb2096422c7e20808ab80121cca379480411902db65b70b6f0cab188c3174a518d3e1a9e35e464292ad194e37606e78d6a2dfe32a8b788086⟩,
⟨152,0xd4de9bb47d9d012583a81c00d806482c415209903c81c40a0011,49,0x33600e42d809e78f651f4a396072796822cd6590445f961f2c3a1ac804c00811adc455c732844f19563118449952c2e0a5bfc69f0d4f1af232149568ca719545bc404306a70fd80a5c0090de520104640b6d96dc2dbc4e3862e94a3⟩,
⟨822,0xd7a6b1c4500e006c033419209904001e40d006002d01640a8038,7,0x26488b28c1b17fa2f80b7f8caa⟩,
⟨152,0x6a6f4dda3ece8092c1d40e006c03241620a904c81e40e2011,54,0x88d0ed112a43668a320973181c0cd86b487f511f4113022688ef268438f4b21961f1e7e59acb34166d16c02e8872c044708922f7c04c0d2522ae39946f2900823205b6cb6e16de1956311862e94a32bc45c14b7f8d3e1a9e35e464292ad194e32a8b788086⟩,
⟨822,0x6d43647a3e0d403a01700a9044021c100071034014006000f,13,0x124719e03e2c3f3870a0f860e5c420083e0f605754b8296ff⟩,
⟨1573,0x1b50d91eb23537a3ece8092c35019a0cc03a01b00d506482a414209904001e00e40710280120060011,49,0x62519e62d800388dbb19e03c4c3e18ba5248e465c1c2038e070c3e2c8c886051da83b3c2700f6c21f81ec02b914a318ba4e3800a15d51a9e36b49a108ef1c760cd804086a7002454b0b8296ff1cca379480411902db65b70b6f1157⟩,
⟨1714,0x1b50d91ebd3591a9bd1f67404962310d406601d00d806482c41520a104c82000f00720388140090011,33,0x22300e00acc96785cc0e143c9087d070e1ed83b4460b0c0017fa1894b1287b022ae39946f296f101021a9c009100823205b6cb6e16de2a585c14b7f8893⟩,
⟨1573,0xda86a6f47d9d012586a03300e807003601920c506002c41520a104c82000f007102a0140090011,40,0xca4591ca8a162326c21894a3d8bfd194e5b9c71d833601021a9c009152c2e0a5bfc4498e651bca40208c816db2db85b788ab96b925725afc3590c85195636b465516f1188c021862e94a3⟩,
⟨1573,0x3537a3ece8092c35019807503801b00c905882a413208003c01c40a0011,53,0x2b3259e1c287920f8b248e4f606070625045401c85b013cf1f4a3960727966d2cc21ac83d811571cca113c6558c461a7c353c6bc8c8507f04ab465380810d4e1fb014b8de5271c3174a51801220104640b6d96dc2dbc54b0b8296ff19545bc40430893⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<91 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0035006800cc0190031005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a60acc029005100a0013c027004d0098012c02500490090011c02300450088010c0210041) else (if page<3 then 0x7ba0c3406200c30184030406000bf017c02f005d80ba017202e005b80b6016a02d005982fa016202bc05700ad015802ac05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d0096012a0250049809201220240047808e011a0230045808a0112021c0428084010602080408080 else (if page<4 then 0x204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d30fd8034832900d101a0033c06700cd0198032c06500c90190031c06300c5 else 0x28605080a08140027e04f809e813c027604e809c8138026e04d809a8134026604c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022c045408a011302240444088010f021c0434086010b021404240840107020c04140820103))) else (if page<8 then (if page<6 then 0x30c06140c20183030406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840af815e02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a50149029005180a28144 else (if page<7 then 0x38c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c9819203220f440c8018f031c06340c6018b031406240c40187 else 0x41208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207580ea81d403a6074814781d103a0073c0e701cd0398072c0e501c7)) else (if page<9 then 0x49609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238046e08d811a0232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a else (if page<10 then 0x5160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c else 0x59c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415902b105600abc15702ad05580aac15502a9054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c823505300a5814a81c805280a4c149029105200a38146828c)))) else (if page<16 then (if page<13 then (if page<12 then 0x6220c40187830e06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a02d305a40b4416802cf else 0x6a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf02c7833b06740ce419c0337066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c501898312) else (if page<14 then 0x71e0e381c6838c071617101c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037916800de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a98352 else (if page<15 then 0x79e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec80ec03b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073c0e741ce039b07340e6419b0397072c0e542df039407260e481c88390 else 0x8241044208040f081c1030205840a081210202038406080a10102018402013202f420003ff07fc0ff41fe03fb07f40fe41fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07b80f6c1ed03d907ae0f581ea83d407a60f4804403d0))) else (if page<19 then (if page<17 then 0xc2c1138226844c0896112831284490890111c22304450888110c2210441088010fc21e843c087610e821c8438086e10d821a82b4081a10d02198432086210c0217842e085a10b01cf842b085410a421403f8084a1c54212042308441084210041f083c107420e041b0834106420c0417082c105420a0413 else (if page<18 then 0x91a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a211402278098 else 0x998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b10c7412c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e)) else (if page<20 then 0xa1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd else (if page<21 then 0xa9a15302a5854a0a9215202a385460a8a15102a185420a82150029f853e0a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e0a3a147028d851a0a32146028b85160a2a145028985120a221440287850e else 0xb18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc3f085720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb9e075c2e705cd0b98172c2e505c90b90171c2e305c50b8617082e085c00b7e16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7058d else 0xc1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d0) else (if page<25 then 0xca61944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c48188c31106210c40187c30f061d0c38186c30d06190c30185c30a86140c2618483088610 else (if page<26 then 0xd281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a8654 else 0xdaa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b0695))) else (if page<30 then (if page<28 then 0xe2e1c5838a07130e240ec438887100e1e1c34385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d6 else (if page<29 then 0xeb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c8718 else 0xf301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad0759)) else (if page<31 then 0xfb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd0799 else (if page<32 then 0x1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f40fe61fc83f887f00fde1fb83f687eb0fd41fa43f407e70fca1f903f181c90fc01f7c3ef07dd0fb81f6c3ed07d9 else 0x10c0217c42f085d10b8216c42d085910b0215c42b085410a62148428884f109c0aa0426884c1096109c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835080220d04190831106020bc417082d105620a84148828104e20984128824087c207c40f081d)))) else (if page<39 then (if page<36 then (if page<34 then 0x1142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a2210441888211022200059087f10fc21f443e087b10f421e443c087710ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610c8218c4310861 else (if page<35 then 0x11c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc119423241ec08c7118c231446208c31184230446008bf117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a2 else 0x124c2494492092312442484490091f123c247448e091b1234246448b8916122a24484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e4)) else (if page<37 then 0x12ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225400da094f129c25344a6094b129225204a38946128a25104a189421282250049f893e127a24f008b893b127424e449c0937126c24d449a0933126424c4498092f125c24b4496092b125424a44940927 else (if page<38 then 0x134e26984d289a4134626884d0899f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12da25b04b5896a12d225a04b38966 else 0x13d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826a84d489a8))) else (if page<42 then (if page<40 then 0x145c28b45160a2b145428a45140a27144c28945120a231444288450f8a1e143a287050d8a1a1432286050b8a16141e0b540580a0e141a282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e9 else (if page<41 then 0x14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f else 0x15602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f)) else (if page<43 then 0x15e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae215c22b8056f8ade15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab1 else (if page<44 then 0x16622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c8c5910b2116402c7c58f0b1d16380e6058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c30585842616142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af3 else 0x16e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d0459f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b32)))))) else (if page<68 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then 0x17622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b960cdc2e545ca0b9317242e445c80b8f171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb87e216ec2dd45ba0b73 else 0x17ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc417862f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb3) else (if page<48 then 0x186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf6 else (if page<49 then 0x18f031d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146218c421882310061f8c3e187a30f061d8c3a187230e061b8c36 else 0x10c32e80180cb8196e32d86590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c79))) else (if page<53 then (if page<51 then 0x19f833ec67c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8097 else (if page<52 then 0x1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946918d221a42348068f8d1e1a3a346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd else 0x1b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d741ae635c86b88d701ade35b86b68d6c1ad635a86b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f)) else (if page<54 then 0x1b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d81 else (if page<55 then 0x1c0638087008dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df21be237c06f78dee1bda37b06f58dea1bd237a06f38de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ec8dd81bae37586ea87e61ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e3015d1b8a37106e18dc2 else 0x1c861c307210e411c8038fc71e8e3c1c7608cc71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101066383c7070e0b1c1438242d881601c10381c7028e04)))) else (if page<62 then (if page<59 then (if page<57 then 0x1d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039d873a8e741ce639c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca43944728082c1c9e39387268e4c1c9639287248e481c8e39187228e44 else (if page<58 then 0x1d923b207638ec61d8a3b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d2e3a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e85 else 0x1e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed028e3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca)) else (if page<60 then 0x1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e603cbc7970f2d1e583cac7950f291e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e223c407878f0e1e1a3c2c7850f09 else (if page<61 then 0x1f203e3c7c70f8c1f163e287c48f881f0e3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc070e1eee3dd87ba8f741ee63dc87b80f6f1edc3db47b604eb1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d747ae0f5b1eb43d647ac0f571eaa3d507a98f521ea23d407a78f4e else 0x1fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f91))) else (if page<65 then (if page<63 then 0x20244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd1 else (if page<64 then 0x20a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a1013 else 0x21244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a1053)) else (if page<66 then 0x21a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a421464288850109f213c427484e109b2134426484c1097212c425484a1093 else (if page<67 then 0x222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d4 else 0x22aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114))))) else (if page<79 then (if page<73 then (if page<70 then (if page<69 then 0x232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b2455c14b9156 else 0x23aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196) else (if page<71 then 0x242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d6 else (if page<72 then 0x24aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216 else 0x25324a6094b9296252a4a50949929225224a40947928e251a4a309449288250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b9256))) else (if page<76 then (if page<74 then 0x25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a else (if page<75 then 0x26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da else 0x26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a)) else (if page<77 then 0x27304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b113610e664d809af935e26ba4d709ad935a else (if page<78 then 0x27b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd1399 else 0x2830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d9)))) else (if page<85 then (if page<82 then (if page<80 then 0x28b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d1419 else (if page<81 then 0x2930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d1459 else 0x29b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d1499)) else (if page<83 then 0x2a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d9 else (if page<84 then 0x2ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d1519 else 0x2b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad1559))) else (if page<88 then (if page<86 then 0x2bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd1599 else (if page<87 then 0x2c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d9 else 0x2cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d1619)) else (if page<89 then 0x2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d0259fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d1659 else (if page<90 then 0x2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a else 0x5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 43, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5803) : wantedMask i=outRhs i := by
  by_cases hh45 : i<2880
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
      · by_cases hh39 : i<2496
        · by_cases hh36 : i<2304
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
        · by_cases hh42 : i<2688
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
          · by_cases hh43 : i<2752
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · by_cases hh44 : i<2816
              · have h := outPg2752 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := outPg2816 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
  · by_cases hh68 : i<4352
    · by_cases hh56 : i<3584
      · by_cases hh50 : i<3200
        · by_cases hh47 : i<3008
          · by_cases hh46 : i<2944
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := outPg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases hh48 : i<3072
            · have h := outPg3008 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · by_cases hh49 : i<3136
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
        · by_cases hh53 : i<3392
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
          · by_cases hh54 : i<3456
            · have h := outPg3392 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · by_cases hh55 : i<3520
              · have h := outPg3456 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := outPg3520 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
      · by_cases hh62 : i<3968
        · by_cases hh59 : i<3776
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · by_cases hh58 : i<3712
              · have h := outPg3648 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := outPg3712 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
          · by_cases hh60 : i<3840
            · have h := outPg3776 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · by_cases hh61 : i<3904
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := outPg3904 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
        · by_cases hh65 : i<4160
          · by_cases hh63 : i<4032
            · have h := outPg3968 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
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
    · by_cases hh79 : i<5056
      · by_cases hh73 : i<4672
        · by_cases hh70 : i<4480
          · by_cases hh69 : i<4416
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := outPg4416 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
          · by_cases hh71 : i<4544
            · have h := outPg4480 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases hh72 : i<4608
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := outPg4608 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
        · by_cases hh76 : i<4864
          · by_cases hh74 : i<4736
            · have h := outPg4672 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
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
      · by_cases hh85 : i<5440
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
        · by_cases hh88 : i<5632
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
          · by_cases hh89 : i<5696
            · have h := outPg5632 ⟨i-5632,by omega⟩
              rw [show 5632+(i-5632)=i by omega] at h
              exact h
            · by_cases hh90 : i<5760
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5894, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank28448) j)) : ∀ i<5803, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
