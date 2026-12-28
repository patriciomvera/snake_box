import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<91 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907031b02bb019609021f20011e09033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b012eef03aa080f7a05021001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,545) else (0x8042511070504030c09030425040c030309070133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040220581e020608020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a033383224f1329100421080201af143c031e03050700,499)) else (if page<3 then (0x32c51b03cd020b09100f080432c51b03cd02140507359919780f0702100807191f0b0236da0c44030336da0c35030436e605300f1c050232c542021c570729070401c027020431c61b213807180818080334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0338019f09100f050501c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f0309050800,575) else (if page<4 then (0x71412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09015d2ff302e10a06020f0906090809071216174911022f30871b028301804e121001460a025c2d01cb3086460801aa070f08170405080205082101160809060643190201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907033192743b18191f0c050800,649) else (0x31a93001873a07010624080130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e06020708090315031d0c080202850804032d080705080201c01f190703021f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc260918060430b501b1100f091206071909034331d9021c1f061a0a07100a02318a018040200f050334e9447c0f2808030e08045c02fd31d9780f0910170a0707090c02328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040332a55940241b091803180901039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f10701061014050700,606)))) else (if page<8 then (if page<6 then (0x1e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f1805032d33a402840838410e010207180b04030c090315050407080a0f080719070232c62f08060201a0060433c6280f062208112b080132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201da071f030403050202021b06045b30fc02cd027c071f020f090401d60305021008071908035623018703045b34b8020634a83d01a2030501c01f0811040303860d01020712060711080a030187029032d57a3a050401872f34bb026407082416070724050d00,578) else (if page<7 then (0x1e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0132ac2a56402a15090810090a0201c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e010702041420080501910f09181a0607051c09023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f06111108182201820901018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a18040849090136de080c030336da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807030c1217780e0234b97107010502041d080236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341050800,601) else (0x3e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d21920070413060302de06231005090603019b01ad02082908080806080a0302e30f020710120e010e100b07041009020423050602eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e010080741060600,392))) else (if page<9 then (0x34a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b6231820071806022d31d301b81f09100f3a08670a03019d5a2eac02bb01c0160a10080336d701086001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b0101e019040205050707010a290609060516070201c020100f0306060130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e32201801060f07022d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080820070400,551) else (if page<10 then (0x32ff01b808030421060101c0300807031e0601329702a8040201972006022d33a95001a80711100f20090333ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300811040401c001060f03020430050501c1010633c6404510052f0605348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f20090117070131e628180f11030409030902328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b050c080c00,578) else (0x40010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201036201032018020230010310100202018d333f03033001031008080301400103200206030120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238070109040061480c0305073507420f0f0b022d33d901d9020510080741090101e0100807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020734b96a0e030834a906086a0806010712090536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af14350303019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d0742070721080900,418))))) else (if page<16 then (if page<13 then (if page<12 then (0x33ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc0309090401040101020b020001cb30f7010b091102013c1f0437370d0103860d01020203303008013598137e0e01070218160a260b01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136de1110080719060336ef1008070811060336ef1008071108060336ef10080712050401b7091f08090107071f09013192740c052a110719110902594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702379903041701020c070236fb1b0a170304080708012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030134ef71370301048220020238082003011e1ab802031e1ab7021e090500,452) else (0x40010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a0702038c0c41030436da113c030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513050c0900,462)) else (if page<14 then (0x40010320010302040c03012008020204040803012f2d01f72f85272c303001970807080a08090501201042461502202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111f180704423e601f060b0f0a080435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c060e0d0800,454) else (if page<15 then (0x500a262604022f8602f01b0f0869062a080104872f8603a9096127060132ae01801f0819480820080103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c0301018001032001031001030208020204043803012fda1b01db01856b05062d01e5319601c0300f2101070f091820210e0140010210010202200201019e32a9280f051c160a041d0a01081802011030020220200202081802022010100f0400,456) else (0x33f8482a0186040433f801ee03070403180701433740030332a93737090917060136f018110e01091507012f850104432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a020330b801c03f035505032020020220010310101003016e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f09010180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b0602348f69671d040336eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d33201807050311080032af01032eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f030204380601019e32a71028313006012eef03aa085e2b100600,530)))) else (if page<19 then (if page<17 then (0x31fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030310104003015d6e2f8501a31001ae0a080f180810190807213f110120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e3380061277050233cd01037131e67a030333ae4f02033392023b030333980104329118370303019d2f8603ad022b400602202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390070920050101896e2f8502e10a082f1028280a0301f00f05051e1906022d01e531960f01a002050206100204050501030e0f21011e3216034330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d0707050202060202040418110400,453) else (if page<18 then (0x35ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070132d93303d7280b0617070236e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca0501018001012d306e2f8502e10a080f180810200860110f00,506) else (0x8100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124150200,458))) else (if page<20 then (0x40010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a31708611006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040201800103401010170400,469) else (if page<21 then (0x32d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c00206190600,457) else (0x2ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b20501990140190600,398)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x200202020180601f060b300603338f601f070a0729070330e201ef5a02019c0711072302041801021d0f003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b7018024040131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231d9401073040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b050901403c041b0400,475) else (0x36da22020601091b1d02010913080132ee10317f050c060235af019b200a0711060140010302100202080810030120200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fa8018a01c32004170a780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a080130da0c0180052a11031d08022f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f020634c2550b1f09080f030608110b024002021d0400,490)) else (if page<25 then (0x32c4690282030e2a50301109020180403f030401c7041c18030e060232c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c0334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f05043191552b400f300a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c090101ff0608221805024001030208020235ab027c040b0a0623080335ad01840c171907060201ff0216062604181f0800,524) else (if page<26 then (0x20100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f030320200202432ead01b201f8073808182009010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040001f831c010010608061103030b01a90c0102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a0201b543319742021c1f1108032d33e9601f030e07290801019e2f85028b5543283f070230a3028b5553180f30070231d702da063a191828172109010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a0801713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050231bc3702b70e2a50301110200a00,528) else (0x3970106038f08060121200601018040380305339301c11b011b0601050c090101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f8602ea054a0a264007010180010320023e0301018001032001032f8501cd01ff140a04060202023c0301018001032008020202060202040438030101801030210400,406)))) else (if page<30 then (if page<28 then (0x31fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b8010432d7350e720e050132cf3010018304022e319601c01f19290603339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b0806012120260700,375) else (if page<29 then (0x2f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b10f012001a10501018731fa100302019d329007090189050133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c050330d002c42107171106033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132911868030202d231d70f222807123f0818280b00,462) else (0x8043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a030333ae4f0203019d2f8603bb1f4005020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a0702019d32e002043291183737040302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211907290800,464))) else (if page<31 then (0x2c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad70040201b430a302f210306b0602338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b377030334e57202032f34bd026b1005022d35b0020331d90187020334dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe010433df010535b20e79030434b9010634a90e7801070140070110010308023e030131d901870803030233d70a027a01033d080110043c290400,442) else (if page<32 then (0x48931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a08024330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c01023010042d0400,384) else (0x18001034004020202020c03011001ec030a03340b070133c43737030235b208061032301e20080201f831ce184f0403019d32e0020432ca010433c6010532911837300709060101800103400808030134a217092048380a063109002d2e31d902d10e340e2851090101f00f03020438060101ff06030731050132a701fc031301200d13290f210b025b33b301866a0708060433b301866a0906031e070201f00f03021c050201f00f061b0402018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b0306052d33b101f0030731d001856b01020c060401862d31d32001c7090f110f120f010707080f040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050301f00f05030401ff030204040332f37c010e070218070201f00f050517050235af7c0f0903152007012d01e331ce01f0040635ad7e0f09040432ee08790f070218011f09012d01e331ce01f004067131e66b0f09050434b96a010d01070218080301f00f090315031d070101f00f0622040233b301866a0e01051c071909011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f04022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e061c4e220e1208022f85028b0180401f20030e0801019e30b208565f0625160911063f050c0e0101b730861b02cd146a0f0918160a0b012f86028a019f08191f29070230e201a404183f0504018041023c030608300800,588))))) else (if page<39 then (if page<36 then (if page<34 then (0x3da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a0605012d33eb01800d02200e3b080401804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da01082fa002ba350a0e05052ee902e73f1107090712560901019c32904f030230a103a3020333ae18370302019d2f8602f04b0403019d2f8603902b1f0502019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603b2030402bd019d2f8702e24f2810300801019d2f8603bb1f162a060102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c330603019d2f8603bb030402e05b1f0303019d32b810180403318e07090f20091916080332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007010180010340010301e332bb0e161a020e070134b96b06030507012b0d310a00,477) else (if page<35 then (0x1c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f0601101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060231d702e00310080720070431b601f803030f050401a33f070710050331b601f80303120d060302b803152a040501cb380717040432f9093a03061e21070704053f070304090712070201b718290601210f0702019b1c190703170502080a0a0201c0380728080502182006010512010908070a0201c038072e020502101a06010e050531a501b137081011060331a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219080332ee08080511191107090f0a470a0d01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df0403330400,536) else (0x2f85028b01c0031c041c07022d33a901ff03052f33ab018d720819060334a20f31480f05040199070701071206035c2d33a901807818060434a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e050534b96b020b013506032e35ab027c07050536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276360600,511))) else (if page<37 then (0x2a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840050434b306111030191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334ab08066a16050334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b33cf0e01202029161009035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d0a370800,496) else (if page<38 then (0x1807f06081320060101b432ca02022013060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d07012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705032c5b32cf01f804065b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d060101990707080120060234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06380a0003af01023808020206020180030140010308047c370400,505) else (0x18001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121203a0600,488)))) else (if page<42 then (if page<40 then (0x6051c170a050426019a26190702010710090202ce040f0f1a18060301fd16290502110960080134a2070e221917060233cb0103019d5a2fdd01f9080502030306082b031e07080202a4161019070a15070302a515101905020a100502590b0101f72eac018b0284040f090405570a012e338f0818040230f301f9261907050501991629050202180f5109011001b0102f0501031018500a0132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e10040301b40101f62ecf019001cf290711480a0102e608080511190a0707090f0a470d01019d2fd502023801c003041f021e020711263a1001019e31f007300404019e31e60a3007102831080101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101823d0600,560) else (if page<41 then (0x389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a060134c9070f020707190701019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab02072d33a901f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af01891214040201fc030903150f0c070134a2110f20411f060333d85101930418050233846e041f04032c5b32cf01f8071107071109022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f020501050c101d030e070302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a41610190702081060400a00,533) else (0x1c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab01ff03020330070135b2047515040235af7c070e04022ff602cf7c0c092a0601463e7b122a0901060b10160711270e01021e0202041c020208180202101020030101fc03030618050235af7c0d17040201fc030908101b410700,405))) else (if page<43 then (0x33a106122a6f05013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050101b5338310200a07090502120a0231f0018801b608330e21013f090132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c0701368b07280709190601124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c0408450400,386) else (if page<44 then (0x101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd0273040335c0423703030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b9010634a906087801070120080133c8160a08711f060110010308021e030110010308041c030101f708060a1805011010020231d101fb0735095706031808020233d4130186030334d001045b34ce1f030334e801045b34e60204348e010435b2010533cf019707030333e76719060110060102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a502025b34e5220180480500,359) else (0x5b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f060130e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301602002027010024b0400,470))))))) else (if page<68 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then (0x101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070101f00e0105410206022d30b51b018301ce12100f4109030f050119040633bc06110416100f0901390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c04104d0400,408) else (0x388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208184f0400,360)) else (if page<48 then (0x1c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d04031110540600,365) else (if page<49 then (0x80810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eac03ad024104012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f0403081808030101800103200206590400,374) else (0x280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c030104041803010210105f0400,498)))) else (if page<53 then (if page<51 then (0x2d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b22810610400,352) else (if page<52 then (0x2d34e702022d34e502022d34e30180030131d101f80e081002200f310e0a0134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c020437090201e533930221070709071101160b022d35aa020334e57202032f34bd026b04030808080301100206030110040202020204030101e333cf0e7907016907006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e650200,427) else (0x2f33f10261040103dd2ed803914604010801010401010273020035e1010101e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07002d35b602013481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b76a0300,396))) else (if page<54 then (0x240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090134a301021211051e1b01230a0134a30e08120f12070721100a0134ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a390204780700018001010206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a2670301349e0261730400,438) else (if page<55 then (0x12200601060b060302b61e122104045602eb0e01091006040f0707050b030806080205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e28080101e532ce0609070129070907120701800d0001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020201807b0400,472) else (0x1f10703042105020804030d09020425080301c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e060402d9200107071006035b32af019f1f04052ed7019a01b807183a06040198019f07180406070708020707023808042f8501b301c01721050401cf0108019801a60208019f1802201805045b32af01b707231706041001c0020701a618022804061001b0300804063e010701af290a030701b6082c07040706010708121707030707090709030703021a040803020c0e021e1a070502840e1122040602d7021e0218050211080201e11707050c05025b30e11b018301ce120e020f380a0301e019060533050330e21b01833801a503100f2909040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d060502ba100a160a0709050a09031612170307071007052f8502d908121e09080907080a031001d010080a0706032e070a0301a708120906330604029f38070504180805090902041d08280801cf0702080806020b040927100431f214029e060702060210180f08030d090f030f05050f08071b08080806080c02319601f00807180207070211190e07030601110803051b06011106061a01060b060101870e00,597))))) else (if page<62 then (if page<59 then (if page<57 then (0x801023e010301c03f05042505031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f0503200b05070305030708013801a81b04050330070301c020020501af18191004041c140c0309040f070302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030802100f07032f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de02100803060401e01009020441060231a701de02100b04033e08025f010b019907070802100f113009020804030d0b04110704018801b608021f020f0f080301c0032e030401b728080a04045001a807210f11010e08030106120f28050401910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807210101870900,478) else (if page<58 then (0x1f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f09100f05053801ab0d0b04191007030f05230305190f20030419010702be0809090f05061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e120070305308a01c0200804030907080302ca3f070307100106080301d70a1a04040302ca460307110303070331e80e0209060f021d080401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c0380601052306022020020218010230010310100801870400,529) else (0x1cd01db070305070f211104060e10019f3b06010707080301f107030410050201f10707050b050201c807180139050301c901076001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a61803065b33c7070f0907022f080402c9010602bd310e030431a2070f1228050502ad050328180505101117030502bf0611020f0811070501e920020602d00902080810020f1108060502fa010602ee0106100f12030632fa081002170a06063801073f030703060c1217070307070704121e0307020509070301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a050212090130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509130f01870800,444))) else (if page<60 then (0x210612060e050201c0300f03035b59338d07020f29070806030b0101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f12050433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba150901112706020c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805025b31f72c68019f09060208090a0409270e0207080622081117070202d10806123005032d33d007080210210e08032d32fb01c038040432a101be211907101201870800,506) else (if page<61 then (0x61b0f190404040309040b0316070401c103111020040807031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0901070106090802182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af120620110710080201e3028d432ec70830025e019f0f21290c031b6b1801ce120703021303260b03028f432eac01b301c00505432eac23019001a61a060531f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707031001b01028070907110801321404030a041007011801a83f05040107070504090f0c01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e100706031f1a030201091504080302e9600301030e060138060107070310010d090101c020180705050201c0201f03041c1c020202120b070401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336090231b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c03090303020401880a00,591) else (0x2d02df041a0103060804018a0a0010100202080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d2807031e01880800,412)))) else (if page<65 then (if page<63 then (0x105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac0730030402ba29070908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0102bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102d908180810070807080102ca0711101a011d01090804018a0c00,477) else (if page<64 then (0x20023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301cf18020601e0070907080302018c080033e10101019d32c6020132b0010101fc020170040160010140018b0200,371) else (0x1e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440018d0400,401))) else (if page<66 then (0x2001031004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080120200202018731fa020301f72eac038a03033010020233ab070920040101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d329709080402071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c01900700,423) else (if page<67 then (0x1c0380601050c0602080708012b07050903100a0102b30428070e03010f080102ca0106051c01110a04060c060a0d01241d020109120109080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e01910400,400) else (0x1c01f1907030d060102af281904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd04182024060201bb061f011e0502018b0201c03d0502040602110a0202a1030901033806090c0902400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0106110a060111052b080101050418060111082809014201b607031e1a07070302c30402160601111001960900,393)))))) else (if page<79 then (if page<73 then (if page<70 then (if page<69 then (0x3c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e410701349101031808020233d001045b33ce1f030302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060132d801e00e0a07052b070101fb04031520050201ff03052808280601210801ff0908080b080409270b0130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d2005025b319702b702030a0e0211120a02021e02010201f6020104180b150b1d0a011001022f8502e112171008060202ca0f062219071001990800,406) else (0x1fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101fc03041e1f210601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402019b0400,406)) else (if page<71 then (0x4111017030e06020703021c1703020c0802018b01c1023c090503018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838019d0400,442) else (if page<72 then (0x20010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f0302041801a00800,367) else (0x201020199070f1220010e0701291001ec030d170409100406090c016f31e04003020838020230100202019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f03020736060240010310020603014001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb0101500101080102044001a50300,397)))) else (if page<76 then (if page<74 then (0x201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a171010050202a40a030f2005100701339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e070134e301032d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090102b0010732ab01f807070812210e01a90900,421) else (if page<75 then (0x1f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110010302083803011001030220020208182003013001023e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe0109182005016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01014e0201fc0104142b0d08013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080301ad0900,393) else (0x32ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805053701b00700,390))) else (if page<77 then (0x1fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc020121040201f903031e032006014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e070301990707080207070220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101fb04111004035b31cf01f906110e0217080201ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711102101b70800,496) else (if page<78 then (0x1e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e030201fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd0400,371) else (0x10010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e007110701c50500,308))))) else (if page<85 then (if page<82 then (if page<80 then (0x2020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a81003022d34b202032d34b002030808020201e333ce0f030334aa010502b70708030302be010502ab0107012001c90600,338) else (if page<81 then (0x30f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e030120040c01d10400,322) else (0x60201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d029132fa0c04025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e1040034f301011c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc02012101da0600,337))) else (if page<83 then (0x2840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034e301013381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080201e70400,316) else (if page<84 then (0x1ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028802890200,278) else (0x1cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f202a70200,278)))) else (if page<88 then (if page<86 then (0x196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a02cd0200,280) else (if page<87 then (0x1910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019902f70200,278) else (0x6301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a03970200,250))) else (if page<89 then (0x4701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016703c10200,216) else (if page<90 then (0x152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c03e10200,224) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005901012b35c902002d01b602015901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200,198)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5803 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5803, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨890,0x6d43647af4d646a6f47d9d012586a43300f907903c01d40e006c03241620a904c8140040011,49,0x5224ea1bd076c81c31d0e2f80110037a1de201c89e61040165a371470a967a2cc658a4b0996152626579caf415e92bcc57943cb9102289438886d2001408825a5c8809253073002040090fb522745a04b41168429a65aa8b520871⟩,
⟨5803,0xd646a6f47d97611887403901c408803e41e00e807003601ae0d106482c41520990450140040011,26,0x110005200e449d459686f41db237f89c591f128f83c547aa0f281c2c3bc87438797220438886d2044101020048b408871⟩,
⟨890,0xd4de8fb3a024b0cc03a81c00d806482c415209903c01c40a0011,69,0x129f0fc62d9c9e6119506e60dd49bb0dc40bea3c547aa0e8a1d0a3a3078e90a828165aac70a96282c245810b1b96212c2a598cb3096602cca497c6cc043906f434b88810e22088231c86078cff1a2034e0626125318dc35ac1cc00810d24033c8808da4266a3098a2500121f6a44e8b4096822d08534cb5516a418e25a5c63f8871⟩,
⟨205,0x6a6f47d9d012583a81c00d806482c415209903c01c40a0011,67,0x2f6020900cd279852ec1c48f151ea807286e293081b30382cb3c96642c505848af715e82cb4585470d0e0d11385718ae195c52b885708ae0837a0730020469711021c4400502208c0f10e2534cb5516a42d1a33fc6880d381898494c6370692019e44040090da41f6a44e8b4096822d084cd4613144a1ad631c4b4b8c7f⟩,
⟨205,0xd3767401d40e005482640e2040,54,0xa05910b1d8a59e8b3215c62c24584cb08160f2c282cb470a8436175203346b5844024a62b0420a0cff1a2028608808d3818dc313063896972d241be843889e51a5c1e5c4d393351c4436907da913a2d025a08b4203c1181e3098a250a1b2d3031c863f89e6⟩,
⟨207,0xdbf6c8f4801fc07c83ac1820710340124022005,21,0x7f20fc020703dc8ca21a2a02f00c488251aba4d9c6b90d0c28f0109495612942af85aa8b520431⟩,
⟨890,0x69003f80eb07003040e206002d0124022005,27,0x2a585d50ca202f2013c0c080c915b035ac0678af400aa10c4a300d0c28f0520869c0c4c292854ccb5516a418e25a5cb49149c⟩,
⟨905,0x1b7eda96c8f591a4011806641d60da06c03241820a9050026410e0780388140022005,51,0x2dc01fd8e100dbe1fa45968ca2115c2d1c65b92c61056339c76d0e860fea4b906c9082526d836609840e78284442a03f014100f72386405e125526ce35746b591021c443430a3c14822928109495612942d245270b0a165f2ce255f0b5516a4⟩,
⟨1042,0x1b7ed91e9001c80ae05601e40e206f03681a809a005,8,0xfc01fc83dc8ca20f940644b5516a4⟩,
⟨1044,0xdbf6c8c4961c007203041700b005001c40de06d03500b4022005,9,0xd9219aa46f46510d8e0f9802f0b5516a4⟩,
⟨1044,0x6dfb647a4012587001c80c105c02c015c0ac05002000e206a0340140022005,15,0x46f440c8d9219441fd43f907e00f72105040f881d084a55f0b5516a4⟩,
⟨1044,0x6dfb647a400e003901820b805802b81580a003c81c40d40680280100022005,8,0x268236385010d2a1b30105050d96a4⟩,
⟨1081,0xdbf6c8f4800e406082c40e206f03681a809e028,5,0x7cc0dda32883f80b80⟩,
⟨1088,0x6dfb647af4d646a6f4801ce0e606301f40ee07603901940c906082c415c0ac048021c10007903881a80d006002800c0050005,23,0x2f1c4a61377125823585918b6f119a4e987788b0f16e02dcc21c8b2d0824207c40e96972af85624b5516a4⟩,
⟨2222,0x6381a20ae04f024011e04f,2,0x5c19019⟩,
⟨905,0x36fdb52d91ebd3591a400cc83ac1b40d806483041740a9050026410e0710280100022005,62,0x90c01c31c3222b87a90b7326fe34b08bf92e822763bc874392f5234250408e01338268236386c90d2a1a563660220041419c80e2463f879700281104686147829045248a49949527aa109495612942d24527075514942c105850b1016262ce2378489d0a1b1c444408ad815c72b8256acae116a4⟩,
⟨205,0x69bb3a00e005482640e2040,76,0x129834ac46b0d92125a35ac9f9925519de50405e38b6f1c243bc49bb88cd165a2dc0591843d086c10e05d4838915820de8ac496aa1a705a90b5195ab2ce25898b101614189831c4ae10de12d2e37c487d969212f852709ea949529265248a4a1294019a2798b4c0c0f18e4518063f9102289430980090e221b483ed489d16812d045a104c31335134e286c22083c1⟩,
⟨890,0x1bab07f03ac1c20da06082e81700a004d826411008704001e40d0037,14,0xb3893661bc2355c606936412d4245c493892b11ac5624b550d92⟩,
⟨905,0x6c8f4819d012583f81d60e9070830415209904001e00e2011,37,0xc5d16e22cb85608436087010c4ae388262b8259046ae8df11bc237889b1912724aa35ac63f910228944cd47110da41f6a44e8b4096822d0843f4a4e042525584a5067796a4⟩,
⟨905,0x3647a40ce8092c1fc0eb07483841820a904c82000e2011,34,0x3e507b9161e1f805b987f5102e207c40e843d119a0de81c48d9218fe4408a2513351c4436907da913a2d025a08b4210fd292a1094956129419de55f0b5516a4⟩,
⟨1044,0x3647a4012583ac1c20da06082f81520a004c821c0f207103781b40a004d0088038014005,21,0xeaa1560470414e0d381b1c08442090b4700e431fc8810d0c28f0525021292ac2528534cb5516a4⟩,
⟨1044,0x3647a6ed20092c1fe0eb07083681820ba054828013208704001e40e206801b0044014005,39,0x30346f08bf22cee34f09a58d3827ec10e49f68b73161e105074c038a103e207497a843d118c233463f8797220444e87110d0c28f05250a499495084a4ab094a157c2b125aa8b521365⟩,
⟨1081,0xda96c8f4800eb03881bc0da04f,10,0x3dc87cc0fc032a83f80b8025284ab0a3c1482⟩,
⟨1088,0x36fdb2308003e81d80e406082f816e0a004001e40e206f03681a80d004001c00b4022005,11,0x25a86ab8cd6141632886c707cc01785624b5516a4⟩,
⟨1088,0x1b23d2003fc1d60e106d03041520a004c821c10007903881a00a004c02000e0022005,39,0x3aa860691c112b820646638caa0fe41bb42200e9825ea4ba05878b730872207c40e8c7f0f2e440850d8d0c28f05208a491495084a4ab094a157c26ca34e869c09692b125aa8b521494⟩,
⟨2533,0x2f010007f83ac1b40be05d02e014009b04c822010e08003c81d00d0038,9,0x16771bc24d346068d5912b825a8a499495⟩,
⟨2533,0x375610007f83ac1b40c105f02e81700a004c822010e08003c81a0080038,11,0x36384fc0d521aae279489d0a1b29245254ac496aa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1044,0x1b23d3769001fe0eb07083681820ba054828013208704001e40e20680200044014005,27,0x1048220081f103a10f497412f513ca34e04b488d60828440850d8e221a1851e0a4a1495084a4ab094a157c2b125aa8b521365⟩,
⟨905,0x3647a6ece803ac1d20a904c82000e2040,48,0x16e62c3c3f80b47103e207421e87e025d01ee497c80bc2cee35746f08de2224e35ac20a03892af85aa8b520c7f22040bd8a2500121c4436907da913a2d025a08b4210fd019a52544be04252558261899a89a714360f0494a0cef⟩,
⟨1044,0x35902660f006682000eb07083681b00ba050026c0c004c,7,0x31749f68b2d161e5254b49149c⟩,
⟨1088,0x24b0fe07003340ff07e83ac1c20da06082e81700a0,5,0x113b234245e08e0913a⟩,
⟨2533,0xdd583f0100071034014009a030,5,0x81d168e55f06c716aa⟩,
⟨2534,0x36a1b22d2067404960eb04001f40e20680280134092011,40,0xbb216981910bb204262c0811600ca29a254bca9d9534195255e8abc15772aec056c5a388270ac83098a3c1482084a4ab094a169a2d2e5a48a4e007200aa05e00090fb522745a04b411684⟩,
⟨1044,0xd9169033a0266125878033410007e03ac1d20e106c02a414008003c01c40c0011,37,0x38a042255f0a698d8d13cc015456092552d4c35a8b4d89e500e4105021e944a266a00487da913a2d025a08b421495084a4ab094a169a19de5a60b4e8d391a8e5a5cb49149c⟩,
⟨2552,0x4961fe0cd03fc1f40ee07083681b00c105d02dc132087,8,0x236044ec9a590b525ea3a1889d1365⟩,
⟨1088,0x34dd9d007f83ac1d20a904c82000e2040,66,0x7f113a71fa23194a0f9418212247c00b51176214c44ec8d092e2274a35c820a12d425d027e022013651a5c00484c3133508820f04a3c14822926525475514942c82591cb3896771e604408ae295c72b8256acae715c21be2316c1c48c7f28945a5cb49149c12f8269c87e80cd1c4436907da913a14365a04b411684⟩,
⟨1044,0x1b22d2067404cc24b0fe078033410007c83ac1d20e106c03041520a004001c40c0011,3,0x10509b38d72⟩,
⟨2736,0x4cc24b07d03841a20c9,4,0x27da4f609d493a7⟩,
⟨3524,0x133092c3901c407583741b00d00660324110087,7,0x3bc49f68f5227b04e00a3c1495⟩,
⟨1044,0xd9169033a026612588c033410007583a41c20d806082a414008804001c40c0011,29,0x11ab282044ec9f0917d1b8831946330ab0274a1050697144a266a36907da913a2d025a08b42147829045250a4a96082c285904b239671⟩,
⟨3525,0x99846021d08083f81f40f207483841ba0da06c034019a0c906082e814009b04c822010e060,18,0x9f68b0f1d9e46745a892e71ea43b30779141022764f848be944f2c28597cae995c7⟩,
⟨3781,0x24b11806301d60e106f83701b40d0066832413e090,11,0x4ddc7ec14101fbe46ac8b59294292852489ea9620⟩,
⟨4363,0x7803bc1c807083701b00d506803341920a004f022010e060,4,0x1ea43bc49bb8c60⟩,
⟨3525,0x99849623010e867031810107f03ac1d20e106d036019a0c906082e8140099048022010e060,23,0x2c3c5a593ed1ea44fc8779141022163f388bb10a622763b146320dc522745250b0a163b2c82571c5581495⟩,
⟨1044,0x6c8b4819d0133092c1fc0eb07483841820a904c82000e2011,50,0x7e71176215044eca0811a727e431909f68dc427b03f886e28ab0274a4d8c20a0d2e266a1104a3c148229285254b0416142c82591c79811022b8e5704ad595ce2b8437c462d8c7f28945a5cb49149c21fa38886d20fb522745a04b411684⟩,
⟨3525,0x6701b80c1050027413208c,3,0x3f388bb10a6⟩,
⟨4479,0x4601b60ce06681fc0f807903a41cc0e106e03681b00d006483041740b70530280136099046022010e060,15,0x42649b912e1215c50406df8ed0204846ac89d8dc528ae3190b20965f⟩,
⟨4479,0x11806d833c19c0cd04041fc0f207483981c80e106d03601a00cc06483041740b70530280136099046022010e060,14,0x71d119d22764600a080e451de43d489c0144f22fe5820b0a1363⟩,
⟨4479,0x6b2334423011486d833c19c0cd06302020fe07583a41c20da06c03301820ba05b82a414009b04c82000e407101d00c0036011,60,0x135c2d1c6a915911b1a55dcabe081f170032a409500590ae215c810880810b760e606e28b70039650009d4939322fe5a986b5169b05ca279403904361fc42cb463f82f61c44005000904411a185250b4d0cef1a725a5cb49149c1db436907da96812d044d909d2936328f05208b238d2e⟩,
⟨5803,0x4521e00c703841b80d806b834015c0a6050026412c090044021c0c0006,3,0x73062a0c64⟩,
⟨4479,0x6bd3591a40cd1099c46022911086d833c19a0c704041fc0eb07483841b40d806082e81520a004d826410007203880e8036011,64,0x104655e46c68d912b0c56244a608d61ad4205c21c0b701d9e250c6ac913b216e45f4a2796ab28202f1c9b9137716464e9c5ac117f274a4d8c9b20d2e18fe388800a0012088251e0a41149429244f5421292ac25285a686778d392d2e5a48a4e16202c82591cad595ce119a3a1876d12e81b483ed4b409682⟩,
⟨5803,0x2300cd04001e40e106e83681b00cd05d0280136060,8,0x2356504089d8c6627c245f49ee9641⟩,
⟨5804,0x1c607303841be0d8064029814009f04d8264110087,3,0x36fc81211a3⟩,
⟨5805,0x4602290cd06382000fe07583841b40d806682e814c0a004d826412c090044021c0c0006,14,0x8c901cc2d584e9c6328c692d563174956148229285838b1d9641⟩,
⟨5806,0x11487803a019c0cd04001d20e106e03681b00cc06082e816e0a9050026c132090046021c0e2006,12,0x3964e4c812103d22764fb86e28c6518d234b863f8e22⟩,
⟨5807,0x3ec1dc0e8070036c19e08003f81e00e907303841ba0da06883301820b805b82a414009f04b024010e040,15,0x5094a0c90bf24aa459496e903d23822834767919d22d6286c76d13ff⟩,
⟨5808,0x3539a6dce808c022010007f03c81e00e907303841ba0d806883301820b705482640a004001b80c002200c,37,0xecc1582250ca08029c216a4600109913b0bea5abc9ff910205ec159099a84411d545128b1516362cbe574caf895c72b8237c487e8e221d0c36907da913a14365a04b411684⟩,
⟨5809,0x4602290cd06381d60e106f83741b40ba0530278136096048022010e006,6,0xa081180039844ec9561494⟩,
⟨905,0x1a6ece803ac1d20a904c82000e2040,82,0x85f945725ba495450696ac22985ac463316b02d5c0b9403904361fc42cb4b56917f1db43a1897408cd08281100ae715ab2b8e56c0af895d32b885708ae0965f2c8258a8b070d391be23aa8b4c0f301a8e316c60a969d071234b863f910205ec1590a250c261c44369000a00121f6a44e8b4096822d08110487e80cd1a185208a4a097c084a4ab04c31335134e286c1e092942d2e5a48a4e0cef⟩,
⟨1044,0x7d838c1c00db04001f40e907303841be0d806603041520a004f826410e040,19,0x515c85f925525d05ab09ec12dd24304fb45068a08234e45308d80e85220444e850d8e22⟩,
⟨1088,0x69b84521b60cd06382000eb07483841be0dd06d03601980c105d02a4140099048021c080005,20,0x1d0e5ac4a081218230005a889d841400285208a4a8eaa29285838b2f8de12274286c7111102⟩,
⟨4479,0xc703841ae0d106482b814c0a004f0264120087,3,0x406471c13a9⟩,
⟨4479,0x34dc2300e006f833418e08003c01d60e907083781ba0da06883301820ba054828013c099048021c080005,23,0x42e077b1190207a4e948bf8e87282048608e0118002d445d889d91022274286c956147829045250b151647⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨5806,0x12587f03d01dc0e003c01d60e907083741b40d706603041700a6050027c132087,11,0x38e081193a523824d9c8b29419227451e0a41116b⟩,
⟨5807,0x3801b60cf06682000fa07803b81d20e607083741b40d806883301820ba05b82a414009f04c824010e040,12,0x2d5e27e0b1516362cbe59dc6f0913a143638888810e85⟩,
⟨1088,0x69bb3a00eb07483741b00cc05482640e2040,63,0x4b90987141922ca46849b3900a17064e949f68b7315604f6097416af1d0a45ac8bf8c66088057dcae395b02be2574cae215c12ce25994b2f96472c8258d86f88eaa1bc234b863f910228944cd40090e221b483ed489d16812d045a1022083c121fa0334a3c14822928524ca4a897c134e286c6cc0389⟩,
⟨4479,0x3c01d60e907083681b2099,8,0x2c844e948911127223451e0a411494⟩,
⟨1044,0x1a6ece803ac1d20cc05482640e2040,43,0x371489d8fe2082831a42200c7f08820f04a4114951b300e2475514942c1c5904b2f8de1266a4408af895c72b8256acae715c21be245fca250d2e12f8269c87e80cd1c4436907da913a14365a04b411684⟩,
⟨1088,0x69b845219c0cd06382000eb07483841b40d806683041740a905002741320900438180080005,25,0x16ad13f03a189740b0f24302d3c0b51176214c0050a4994952cee4fb462e8c652d565250b208de12274286c7111102⟩,
⟨905,0xd3767401d60e905482640e2040,47,0x486050416ac229844ec22013a718ca31a4b5584142b9c571cad815c42b845704b20960e1be23aa86f0917f1b300e246970c7f2204512899a80121c4436907da913a2d025a08b420441078243f40669482292825f04d38a1b⟩,
⟨1044,0xcd04001f40f207403981c20da06c03341820ba054828013e0990438180080006,26,0x9c3109925d042c09a201ca271c504050693a7204846ac8a60c6518d24fb4b558c5d1d545838b208de12274286c7111102⟩,
⟨1088,0x27e12588c04420fe07c03d01d60de06e03681b00d106302d812c094,10,0xa08109521964e1897312e829045250a4a965f⟩,
⟨4479,0x13f092c4602210db06a033c0fe07c03ac1d00de06e03681b00d1066832017c0b8054828013e096046022010e037,22,0x9ba9419163a50945ac10bf12881100856920223f03cec7228e42201451e0a4114922c105868b10165f⟩,
⟨1088,0x24b118088436c19e08083ac1d00e106d03601a20cd06082a414009f04c823010e037,20,0x88042b49010ed41d444674963117f27da4f68a009400274e44087110ea929283a149b29363⟩,
⟨2534,0x69033a024b11806301f80f807583841b80d8068033414009f04001c40c0011,45,0xd8d00a0279856f005515825a60b53169d1ad4305cb4d96a413ca33a421b0ec516443190a250c2600243ed489d16812d045a10a3c148229244f5421292ac2d4a5274b4d16972d245270b1016411fbe45ac94a0441⟩,
⟨1044,0x34dd9d0075836019a0a904f82640e2040,66,0x963100a1d44391486592e612882d6058d13751c32502c9f0944f13cc11009b1936526c8366020a0fdf11363a148b58c7f002800484c3044107824a50a3c148229285248a4a93d507125820b0a16202cbe3784a2513352204574caf895c72b8256acae10df112f8269c87e80cd1c4436907da913a14365a04b411684⟩,
⟨1088,0xd9169b41fc0c804001c40d406801d00c003e01b0088030014005,11,0x84c172805508622b0469c96981a8e5a74b4b9692⟩,
⟨890,0x348024b08083f01d60e106d03201820ba05c028013208804381c407401f0088030014005,20,0x87a2334413037a1b1c35acb52044019d2159089d0d0c292a527021292ac252836609b29363⟩,
⟨1088,0x3c01de0e406641e40e807203841b80da06c03341920a004f022010e060,5,0x110b274e502c70c95c1⟩,
⟨1044,0x1a6ece803ac1b00cd05482640e2040,61,0x16ad13f03b6874312e8161e2d3c9f68c6518ba0de822003521b8a45f48bc1176214c44ec2fa841418fe0bd800a0012130c11041e094782928524ca4a83892c2858ecb2096712cee3784a25133522045710ad815c72b825738ae10df112f8269c87e80cd1c4436907da913a14365a04b411684⟩,
⟨1088,0x92c1f40f707403601a20cf066031817e0b7054826410e006,8,0x27b02dcc4668b83128607288810e22⟩,
⟨1088,0x92c44221d0e803f01e00eb07403841ba0d806b83501a20cc06402fc1780ba05882a413c09904a024010e006,22,0x45701c316e647989ec0f1c25d01100a0a9190218c3bd881e93ff220438889561478292a56c0afb8e87⟩,
⟨1088,0x69b845222110e84001d60e807083681b00cc06403041740a9050027813209004381c4080005,36,0x23183b68a1516b118cc11008e0016a1a5c31fc00a12ac1d5458a8b2095b02bee42988bb11782ce2378471111021d0e502c8c00dc51fc456acae7113b2b8e44e850d9494⟩,
⟨890,0x1a6ece803ac1b00a904f02640e2040,62,0x4130d8e08625a90560969d165c2cb40390ce906f44d8c9b28d9808803864a0591801b8a45e089d85f505ec0048a3c1494084a4ab04c312942d2452701c496142ce23784a25133522045710ae395c12b9c3f8820a0441078256acae10df112f8269c87e80cd1c4436907da913a14365a04b411684⟩,
⟨1088,0x22910e87d83c01dc0e803f81f80f807303841b40d806b83301900a9050027c138099048021c0e2006,14,0x97310c603963bd8720903d18c845948d594191a5c31fc7110e85⟩,
⟨2534,0x24b0d406782020fa07403841980c105c02a41480a004f8258110087,10,0x8d393ed20144f6072112e8258c3cec6fe8f3c⟩,
⟨2552,0xe706782020ee07403781b00d006783281820a9050027c132087,6,0x75112c6202a40287208e85⟩,
⟨1088,0x92c46022911088742020fa07903b81d00e607203841b40d806603281900c1054828013e099048021c0e2006,34,0x85f919d1db44ba09ec13ed13f0513ca00109521505094a08044026e85820b13162a2c6c5904b2f95f122d64d909b2936323f048084f30e852ba63aa47111102⟩,
⟨1088,0x12588c033210107d03c81dc0e807303901c20da06c03301940c1054828013e099048021c0e2006,25,0x10bf233a3b6897413d8284a4fb470c8eca088047e04f3136326ca44087110ea92c28597cae115c42ba657c4ae08e85⟩,
⟨2534,0x1c00d404001d00c105c02dc1520a004f822010e040,4,0x141a47ec8ce8dfd⟩,
⟨2552,0x24b0e004001820b8054829c14a09f,3,0x46708f311fb⟩,
⟨3095,0x11083741aa0bc05c02c8148099,3,0x4238a0f90a8⟩,
⟨890,0xd3767401d60d805482640e2040,66,0x9731307218c4594a058c1725883cf04fc0dbf23422e188050c6918cc39048d393ed16e64f6096a12e813cc1100742916b06f41050ae995c22b825994b2f96412c6c37c47548eaa1bc231fc881144a266a38886d2001400243ed489d16812d045a1022083c121fa0334a3c14822928524ca4a93d512f8269c50d8389⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨890,0x69bb3a00eb05482640e2040,54,0x69508cf11ac02f82189589123823189740ac12d5434e875316981ad65a906081410282433a462d9120223c449c88d0c0d06f40e24b4b9692084a5270a4a148228f04ab094a0c7f289430986d200121f6a44e8b4096822d08261899a89a714360f0487e80cd⟩,
⟨905,0xd7b69b84cc22407c03a81b40d906b03501900ba05882a413207102000e8022005,27,0x2f86950d2b1ad65a9057602891a7e316c688005508625a5c50c0ac12d243e5437d087118fe1e5c7da913a14363034b4c1412⟩,
⟨1044,0x1a9cd3709984480f807503681b20c805d02e01600a004c82040e206802000e8022005,17,0xbe1a5434ac6b596a418b610c4b4b8ac12d2425ec2130a001b3031fc50d8c0d⟩,
⟨1088,0x1b23d7b092c1d40e106d03641600a9050026410e08003881a0022005,30,0x54b0bb819322e3c0c08d3c02f205e8218969717e4032456096922b1255f0a99967d2d5435ac6ca16a41a5c303488d11272d30504888f1120⟩,
⟨648,0x69b84620f207503841b40d905d02d81520a004c821c0e205a02000e8022005,48,0x195a056c67f0d8d1a6e0a3049093641a6c056850002881a00015421888cc083628486888ac32d245a5c6a00c5b182a110020a0cef1bd40e249740c7f2204286c60b0e22181a44688938c1422505a60a0915c62bd4503488f1120⟩,
⟨648,0x1a6ecd108c41e40ea07083681b20ba054828013207102d0100074011,51,0xe6071d0211233c46c0a698d922d5434ac14496a419f634fc62d80701a2001542189697227616ec50c0ac12d2442987ca86fa10e23e0874e8ea60510503463f8797182c36900090fb52274286cb409682181a4468b4c1412223c4480aec15cc⟩,
⟨1044,0x35eda6e13308901f00ea06d03641ac0d406402e81520a004c82040e206802000e8022005,5,0x41407124408b4c1412⟩,
⟨1044,0x6bdb4dc23107c03cc1d40e906d03641ac0d406402e81520a004c821c10207102000e8022005,34,0x6c9091c1ad65a90a58119e2d2e44ecb4910a613d43e088600eda1d0c4ba046684141b3044087da913a14363888a488c0d2b9833bcb211644274a51eca428d2e⟩,
⟨2428,0x1a6e11888901e60f007503841b20ba05b82a4140099043820008003a,20,0x125452c0688169714305a487ca86fa11703a7476d0e860f2e44087da913a143657d8a5692e0⟩,
⟨2552,0x69b33a024b088030417e0ac02800c0022008,14,0x10980710bea1ee48cc056400243ed489d16812d045a10b46967d⟩,
⟨905,0x1a6ece808c41d20d905482640e2040,77,0x37704222dac0380ee0204616ec79d129c231843cc3d091ef24fe1f484fc02e5140250dc9b28e011400015420d967d1424344456196922d2e316c220043d07124ba04be04142c9c5910b2113a519de34b863f910205ec30580090e221b483ed489d16812d044468893911e224057f0af516021a8851eca4294ae296e0a201bd10fd019a0f0499a8c26134e512850d9684⟩,
⟨191,0xd3767404620d905482640e2040,52,0x17e34a869582891ad63434b5214b000aa5a5c6750ac12d2410f437d087125d037a87530389295c351014415ea2b8c1e5c88109a7184c4cd40090e221b483ed489d16812d045a101e090fd29220de8606911a224e5a60a09111e2894286c89000cd⟩,
⟨648,0x1af6d4e69b41f00f307503581a80c80388160022005,20,0x152c2ee06518179009e060406495332d5435ac68696a429600154218969719d42b04b491491⟩,
⟨905,0xdd584041f00f3075038418207103501a00b005002480dc060008,9,0xcff195835b8143881912425aa86cc1364⟩,
⟨905,0x1b2108083e01e60ea07083040e206a03401600a004901b80c0010005,16,0x2b63634656005002b433fc6b696a9071251eca4294b719fc52d86cc1364⟩,
⟨905,0xd9084041f00f3075038418207103501600a004901b80c0010005,7,0x33fc6560d6e15ca2bc85738389⟩,
⟨191,0x69bb3a00d905482640e2040,48,0x71201542188ac32d2e316c4950d9814003a8c45286fa083628486888288282002fcb4c14121828448088f1127223444a06068d2e18fe1e5c88109a7266a3058613144a1b4800487da913a14365a04b411684078243f4066837a⟩,
⟨905,0xd3667401d00d80548280132040,18,0xaf415c41c0037c437d0a120f2e44084d393351c4436907da913a14365a04b411684⟩,
⟨648,0x1a6ece803e01e60a904c81c4092040,39,0x2ee056a8ad21ad652c0b4b82882d240e24b4c13a529645214a3d942f284234b860b0c2600240f041bd16471bc202fca250e221b483ed489d16812d045a1087e80cd266a286c8810afb⟩,
⟨1044,0x45821d0d403d01d40e807282e81700a904a0228110087,9,0x12821f32424476c92d41e763cf070511f1⟩,
⟨1088,0x8901f80c005e82e816209c,2,0x8b19282⟩,
⟨2428,0xcf037816e0b1057828013e087,3,0x38e8813929d⟩,
⟨3476,0x3755ac707c01680b2049,4,0x15bc35a8b52169a⟩,
⟨2428,0x1a6ece806642e011007e03d01d20e605882a414809c04c82500fa0710340140092040,43,0x345440e081f071008443f1897c1e381100b560a1824304404438837a2c1c378405f8e2221fa03348810afb00aa570cae980700b7600481e08e8522764cd4ae395c1289436907da913a14365a04b411684⟩,
⟨2428,0x1babd3767401e40e606a82a41320710340140092040,57,0xd151038207c1c402110de8109850c0fa01db23c7079d0ebb12f836387428070227616ec8c00eb3212a4e2820a142023e251b03cb837a00aa0f040090ea92b845714ae395c11d50378405f944a1c4436907da913a2d025a08b4210fd019a4cd450d910229a655f0b5510a8⟩,
⟨3747,0xd806302bc14c0a004f8264110087,2,0x7200dbf⟩,
⟨2156,0x6b1f4dd9d012588b035019c0cd03e01d40e707083601aa0b005482640e206802c8140092011,62,0x447086c124e35ac3dc93641764103421314561b302a801098c6418ca0a441a90ffc23fa2a387e71099230044ec2fa8ea31f3a47bc8fd920229024e7c79d0f4318fe15904d396082c823784a250e2221fa4cd48810afb00aa0048a6995332d5436506130bd821503b6c6d20fb522745a04b411684⟩,
⟨4479,0x33f99d012586702200e106a82c414009d04a0140022008,17,0x12820f723f380388352042616988c005e10ac800487da913a2d025a08b420871⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2156,0x1a6ed36e7401f00d505482640e206a02c8140092040,66,0x9f08b2d21323290901017802f42a3879d8291273e2a9c0e3039804223a14038113b0b7645fcb468a18220221c44360edb19b625f0854001400aa0f040090ea92b885714ae395c12b9c570875402881bc202fca250e221b483ed489d16812d045a1087e80cd266a4408576037a29a654ccb550d942d2e5a486130a1b⟩,
⟨4479,0x43a1a8075039c1bc0d806b82e81520a004f8264114087,11,0x3cec8f794811f3243187518ef81db644087110e87⟩,
⟨4544,0x1a9bd37674029011007903a81bc0d806a02a414c0a004f82640d0050024810002200c,44,0x16e02f201bb81790fc60a4494e8ef6154e40280e303981430084488088711e743058613001400aa0048ae215d31d0e47c4a36117f282057047540ea91bc251287110da41f6a44e8b4096822d084cd450d9102⟩,
⟨4479,0xd4de9bb3a014808803e01e40ea07083601a80a904e02640d00600280124080011,47,0x45949ee929318d231989ab135725cc40287cc90c61db4390876c8ee0238051b08bf91ab00e044ec2dd80122c6c5904b2f96711d52574cae395c11d503a1ca080de11c4443f499a9102289436907da913a14365a04b411684⟩,
⟨4544,0x1ac907c01680b2049,3,0x35ac56f969d⟩,
⟨5805,0xd3705202200f207503841b40d805d02a414009d04c825810e071034014009a049020007c022005,30,0xe30ed9205043cc500936522ec37945000aa7084c21c4148821302f001c82b2001400aa3aa8ae215c32bee57047540de12274286c7111102⟩,
⟨5807,0x1a6e0e006a033811006e02e015e0a9053028013a09404782200e2050020007c022008,11,0x84c1a904261f9c28048fd8f3a2050409c2b20a1b⟩,
⟨2156,0xd3769b73a00f805482640e206a02c8140092040,63,0x21c479d021323e201eca3602911df02a9c0e316af1db23e74846117d165a5ab42d310a60bc245fc743941010d854cca6996aa1b285a5c576169218fe159000a037a00aa0f040090eaa1d525710ae295ce2b843aa01440de1017e51287110da41f6a44e8b4096822d0843f40669335220447006130a1b⟩,
⟨5805,0x6eac4cc0fe07e03e810007103401800a0030,4,0x161e2dcc4f28817⟩,
⟨5807,0x6eab4d99d0125870037c1a80ce03f81f80e1066830417e0b605802a413a0990388140022008,33,0xd8d2d420c789018130299c534c1a90f3a0f7227e06e28ed9211845f487990a6266a004887e841b134e5a34700967d220438886d20fb522745a04b411684⟩,
⟨5808,0x3755ac6d3667404960fe07e03d81e40e106c030417e0b605802a41320710280130022008,40,0x1da6504077013e11e7431908f7914c233044ecb5793da27da2c3c5978c7f2c823aa875495c72bee5704ae715c21d504ba0993966b1bc251287110da41f6a44e8b4096822d0843f499a9102⟩,
⟨4504,0x1baad3667404960fe07e03d81e40ea070836019a0c105f82c01520990388140022008,39,0x425460b90a827065080a08146c1da63b6c7700f3a23de466089d96af1d54571cafb95ce2b843804b3e8ea925a83a68ae08ea81bc251287110da41f6a44e8b4096822d0843f499a9102⟩,
⟨5807,0x3d80fc07803b41d20cc,2,0x9eb9475⟩,
⟨5810,0x24b116070037c18c07f03b01980c105e02e816c0b005682a4132090,5,0xfe01fac43cc8f7927f⟩,
⟨2156,0x69bb3a00f805482640e206a02c8140092040,68,0x103a55e83e514d10f7227e0b5916af23305ac06ca16ad14024c9c6cc12e825ce33bc700968d26ca4d905000e9a07121be820d967d142421b06970c7f0f2e269c613044106f45934b2f966b00aa0f040090eaa1d525714ae195f72b8256acae10ea80510378405f944a1c4436907da913a2d025a08b4210fd019a4cd450d9102⟩,
⟨189,0x69bb4d99d007c02a41320710350140092040,60,0x2d645abc4fc1198017a5ab450093271b304ba09738cef1c024d949b20a001d340e2437d041b2cfa28486970c7f0f2e269c220837a2c9a597cb358055078200487550ea92b8a570cafb95c12b56570875402881bc202fca250e221b483ed489d16812d045a1087e80cd266a286c881086c⟩,
⟨3738,0x37adbaadbded3b643a6ece808242f00f806082a41320710340160092040,35,0x32b466d012e1aa804d05f90d911b1a36609b2936414004404009037a2b863aa01440de1017e51287110da41f6a44e8b4096822d0843f4066933514364408b508d6a⟩,
⟨4504,0x1b4ed90e8f84962050bc05c010007903901c40d406802d01600a004901d00c0014005,14,0x4c00b12197a0b985b98cad119a207c40e8818102a0568484158a⟩,
⟨5808,0xce8092c33811007e83841320500180070022008,11,0x3f381a911772310429810985bb0b4c5a102b210fd⟩,
⟨3738,0x6eab4dd9d007c02a41320710350140092040,79,0x2dcc1bb93d925d01f8c9f2919e233631a4805039823603a14108913b00e01784b580d911b1a34ac6950d982330109850c0e9a2af4561ca6915312a6454b8a969533009c33f86b516a11a905a6c63f82f6134e3098b20805507820048ae995c72b825738ae10ea80510378405f944a1c4436907da913a2d025a08b4210fd019a4cd450d910210d82bb01bd0d002d345a5cb4900bd⟩,
⟨2428,0x6eaf537a6ece803e018c0a904c81c40d0050024810006000c,31,0x25f08bf8edb0bc236fc2fa85a60730084c1088c7f0ac838886d210fd019a0de805f8055078200487da913a14365a04b4116840510534ca9996aa⟩,
⟨189,0x34dd9d007c02a41320710350140092040,51,0x49fc3dc87d8111c24846f28a00081a1040213087112f835a45538cfe00f8060402715332d543a68b4b8aec2d2402f443615c31d500a206130986134e0de86f080bf289438886d210fd019a4cd48810055078200487da913a14365a04b411684⟩,
⟨648,0x19d012583e41d40e106c0304152099,10,0x7521363220236907da913a2d025a08b4210fd⟩,
⟨2156,0xd6387e02000f907503841b40d80548280132087,6,0x9348ea71be44c6c8810e22⟩,
⟨2428,0x3647a3e07f03f01d408003881a80a004901b80c0022005,13,0xaeb139c207c3fa87e90f5402f0ace957c1b243638b5516a4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3557,0x6b1f47c1a807f03f01f40ea07402e015208804382000e206a03481800a004901b80c0022005,29,0x37716e60d8458792e80dca2d1c6fe8f3b105647bc3fa87e90f721ea805e15761b243638b550c9c19342bc45728ae71a5c5a346a3897c⟩,
⟨3738,0x6eaf47c0fe07e02000e206802800c0022005,8,0xfea1ea840f80bc2af836486c716aa⟩,
⟨2069,0x1b4ed646a6f47c23010e86a02e00fa07c83c81d40a9044021c10007103401800a0030,17,0x120d26023bdca360e0a1db44ba05878b7016e6347840c0815103e5a68b4b9268⟩,
⟨1044,0xd4de8f81fc0fc07c83c81d40da06c03001740a9050026c13208704001c40d405002480c0022005,45,0xdc0227650ac7210ee0214c4b9079d84141bc638288f8947c28e832cc0ad8d8d2af8205467f169b1d34379469c8d472d3a25f044e12682b8e5714ae08e051d523aa063f8fb52cbe5a68b4b93272cd637847111102⟩,
⟨189,0x1a6ece802a41320710350140092040,38,0xb520e9a296033a820a146528c8366043616972d2425ec2130a18051002f457d89a700240f04a48837a2cca378405f944a1c4436907da913a2d025a08b4210fd019a4cd450d9102⟩,
⟨1044,0x6eab3a00f907503841b00a904c81a8090040,46,0x88292e828004e187ac0f5427da382c9260eca1c3433e875487001bea52c06a416a40f2e58506b9169a264e5194a32086c2d2e5a484bd8288134e5994b358de1289438886d20fb522745a04b41168421fa4cd450d9102⟩,
⟨1044,0x1a6ece803e415209903881a80a0040,63,0xddc5b98365161e1fa497406e5168e22706fe8f3b105638147548ea823de1fd492d87b90f5433bc05e157c1d3436486c716aa08284c9ca3294641b3021b0b4b96922d1a25ec2130a18051031fc4d3801207820de8b32966b1bc202fca250e221b483ed489d16812d045a1087e80cd266a286c88100bd⟩,
⟨1792,0x33a024b07503a01b00c10548290140099,13,0x15e82b883b506f89101220438886d20fb522745a04b411684⟩,
⟨2069,0x36a5ac707c03cc0e2069,5,0xd6b19c852c0a42947b⟩,
⟨2072,0xd91e9b44cc24b0fd07201f80f807503841b40d806302e811007103501a40c8048,11,0x2ac07ac0d76158234f4b4c0c99194833486b58cef⟩,
⟨2428,0xd36e74049610107e03e01d40e106c02b415209903881a80d2048,48,0x29782ac085b8f5824962b04b4c169d10303314a3612e81db63b8074512861bfa3cec79e145626ba1c008f78d2e2c2859acb3d8cef1d525708ae28ea8102a5a5cb4914911bc251287110da41f6a44e8b4096822d0843f499a9102⟩,
⟨2428,0x69bb3a010107e02a413207103501a40a0040,41,0x110114303d0cb468ed90f723e744be00bc1b1c00481e080bd2d54337c75495c51d502054b4b9692071233bc20a149106f4378405f944a1c4436907da913a2d025a08b4210fd019a4cd450d9102⟩,
⟨3557,0x6f5f4db9fc11808b03500f207503841b00ba05c02a414c08a044021c0e206a0348120022005,22,0x9d38f581c162b04b4c0b2d19481f2865b8cdb01741f20a3607b91f3a47c48f78f3b1e8658506779692⟩,
⟨2428,0x34dd9d008082a413207103501a40a0040,57,0x113b1da64298a08109121fc51f494591ef25cc51b096a0f991db63b6876c8ee01bca5a3450c146626c825f0ae395c52b823aa475408152d54337cb4b9692071233bc00903c129220de8b2f8de1017e51287110da41f6a44e8b4096822d0843f406693351436440805e8414⟩,
⟨3557,0x1babd3687202020ea07403841b009904381c40d4068028012006002f,16,0x1d942b045b8169819482064a330d920fe41fd43f8081f2af85aa86cc1692⟩,
⟨3748,0x69bb3a010107402a414e09903881a80a0040,66,0xac2894c2af02f1c40f924b124a1fc85608ccc28d85a6046b0cfe29603054b4e8d6a2d365a906f286f4250c22702130a181e781c008f795e81f325714ae215c11e4c3b6c76c8e8a0f2e30981e0837a2c283784a250e221b483ed489d16812d045a1099a8a1b220402f420a0d9812f85a68b4b9692071202fc87e80cd⟩,
⟨2082,0x6eab4db9d012583e01d40e807083601520a604c82000e206a0340140090030,40,0x38c40988f795ee10443d607058f3b2b882b048808ea91d505a6067f0ab929605a746b5169b2d4834b800a00122c283784a250e221b483ed489d16812d045a1087e933522045a68b4b9692⟩,
⟨2082,0x69b747d9d012584041f00ea07403841b00a905302640e206a0340140090011,36,0x1d942b045b816981948335440b8d9228cc36383e600bc103e20743d5157c1bca5aa84110428002458506f0944a1c4436907da913a2d025a08b4210fd266a44086cc1692⟩,
⟨2082,0x34dd9d008083a015209903881a80a0040,25,0x15e82b883d0c6f891011430208875203891c4436907da913a14365a04b411684078243f4066837a017e02f420a097c⟩,
⟨3557,0x1a6ed36e74049610107c03a81c20d806082a414c09903881a0090011,32,0xf7247bc44700bc1e74249c6c716aa2bd035acb5215c415724d949b20de81be24404881144a134e4cd40090e221b483ed489d16812d045a1087e8d98⟩,
⟨3748,0xd36e8f84600ea07482a40fe07103781b40d4048,11,0x2b04b4c12521948328c3e607aa19aa1fd4b4b9692⟩,
⟨3751,0x1babd36e8f846010107503a41c20a903881a80d005002400c0022005,20,0x15825a609290ca419461fc83d500bc10323638a330d921d48207c40e957c2d543660b4b9692⟩,
⟨4357,0x6c8b4da23007503a4152048,7,0x2b04929169829605a74b4b9692⟩,
⟨3751,0x69b747c23008083a81d20e105481c40d40680280120022005,4,0x1d4e10a0b521105⟩,
⟨3751,0x34dda6dce8040415209903881a80a0040,45,0x16ad08204ba03ec09271bd037c476c93271bca4d949b2110114303a9c6b596a4220a31fc0090986134e0f041bd166b1bc202fca250e221b483ed489d16812d045a1087e80cd266a286c88100bd082836604be0822⟩,
⟨4479,0x100071034014009e03e01800bc04c011,5,0x157b06c8207c1bb87f0⟩,
⟨4504,0x6c8b3f823010e86a01fc0f607503841b40d805f82f01740b605802a413609904382000e206802800c005e011,28,0x1e385080854146c282252c05b5917f25383b4c76d8ee00dca3ce8811914c1d0a47bc8c607b90fec1eec69711021c44594cafb89dd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2552,0x1baad916c8758fa6cce8092c46021d07f03a81c80c105f82c01580a904e826411c08003c81c40d406802800e005a011,32,0x2b0c1a844a68be00f98330402e8e87196627e071b0cfe05ca51b0b4d8d4729600bd86d2041b134e3054613144a026000487da913a2d025a08b4216a1⟩,
⟨3638,0xdd485c41f807101800b404800c,4,0x63c3634abb957c⟩,
⟨2051,0x1a6ece8040415209903881a80a0040,78,0x66a8ca91b0a1f303e8081f103a38d89278ac32d2e27e046b0d6a2d4244ec9018071026040a08cd127f1e741c683d087e30de846605008cff1c025aa4af415c71d34200c97388cc25d05710ae08ea02d1a4d949b20de81be21be820d967d14243a9c411097c1b301e5c4d3801207820de8b2f8de1017e51287110da41f6a44e8b4096822d0843f406693351436440805e8414⟩,
⟨2082,0x1a6cce804001d40d80548280132040,18,0xae18a001be21be85090797220451284d393351c4436907da913a14365a04b411684⟩,
⟨2428,0x19d008003a81b00c10548280132040,15,0x570c5000df122024408a2513351c4436907da913a14365a04b411684⟩,
⟨2094,0x3647a6dd1f07f035010007503841700b0054822010e08003881b40a004801800b8022005,18,0x59713e515824cec4170d8e23f648083e500bc1e863ce83d506f40f2e5aa8b520d19⟩,
⟨2094,0x3647a6dd1f092c3f81a808003a81c20d805d02c01520a004c821c10007903881a80d005002400c0022005,25,0xb31025404d440c8c9912d2235846592e816e6364874b07f20fe01fd43fb082e103e20748810e222af85624b5516a4⟩,
⟨2552,0xd36899849619908003fc1fa0ea07083681b00ba05802a41400990438180098048,17,0xac11d802cb85968c5d27da2cc4b208de12274388888116922b8e5704af415c4⟩,
⟨3738,0x27f0f006302000ff07e83841b00a004802340c004d,6,0x8c40c691fc04fd85ac93ed⟩,
⟨3738,0x6eac4cc24b11806642000e106d03601780ba050024011a08103c81c40c004d,17,0xc6516985aac6c58d2c1d3444e8b2096712b8e5704ad595c21b1c34a86c90d2b⟩,
⟨2552,0x1a6dcfe092c33210007503841b40d805d02c01520a004c824010e08103c81c40d005002400c005e005,36,0xfe432a840e14751a323f5074d019113f03b6c79d0f3c25d04a2c8f78e960f721fd83dd8c7f2922378471111022af85aa8ae195e82b8836386950d921a565a9055c913a⟩,
⟨2094,0xd36e8fb3a024b0cc84001d40e106c02c015209903c81c40d40680280120060011,55,0x17435202130f9817d46520ea3198c5a609cf8cdb158251b09291278240047ec038813024fe3d0c79d07aa0fc61bd04fc0d8e1a5420b869707970ac8004822096711bc23888881168d29a65aa8b520ab9266a51286d20fb522745a04b41168421fa5708af415c4⟩,
⟨2094,0x69b747d9d012586642000f807503841b00b005482640e206a0280120060011,25,0xac12d303a78701881519de20b8af415c422043888a4896972d2435ac55c9335289436907da913a2d025a08b4210fd⟩,
⟨2552,0xce8092c3300d805c0280132088,13,0x5f50b903a142dd8f2609d4153c6d20fb522745a04b411684⟩,
⟨2745,0x1a6d0e407101e60e806c0318110048,4,0x15825a607ad94b2⟩,
⟨3738,0xd36892c46022c110887435010007c03a81d00e106d03601ac0c605d02e016c0b1054829814009d04a02200c0048,25,0x13862804516c9728c6518d2483484a918028d8504055c929f1f3a47c48f792021e763ed489d16082c285904b2f92e8⟩,
⟨3751,0x37579fc11808b033810007903a81d20e106d03601ac0b2054829014009d04c81c4022005,21,0x10fe22ee363805e07b9211840f49f70c6518d24600a0812521a5c31fc88104412c54590485316aa⟩,
⟨3738,0x1a6dcfe092c45822110e86a02000f807503841b40d805d02c41520a004e826412e0870388120022005,29,0xc65156045149d29093295c5214a3d8ea72d4847c08828e9a25a84ba07430e871d143a306970c7f2c82591c6f0913a1c444408ae710a6⟩,
⟨3751,0x37579fc11608842000f305882a414809d04c81c4022005,12,0x1781ee46c7128221e4424c97014ac1a5c440885316aa⟩,
⟨4338,0xdd5e7f017a0b104e81c4022005,6,0x5e0d8e0f7245dc94116aa⟩,
⟨4504,0x6dfb6a1b23cfe08b04521fc08003a81d20e105d02c41580a604e825811408804381c4022005,14,0x8c5147728fc51c49cf8d8e038c02f081387b91f3a0050b5516a4⟩,
⟨4504,0x69b73f823011608a444210007c03a81d20e105d02c41520a004e826412c08a04381c40d405002400c0022005,27,0x34a86c709e523102cb87e7108c1fee46608790cff1a703524b4c0ac124a43a9c6b596a4243047c08828cef1c4459c4ae710a6⟩,
⟨2072,0x6eaf647a6dd1f092c4582210d404001f00ea07403841b40d805d02c415a0a9050027413208703881a8090037018007c022005,38,0x4b48818193234a866287f21b1c51b01b2918825d03b6c77006e50bf20dcc7e70ea71bfa3cec3d50ff723de1f48b0a166b1bc244e871111022b9c4298879168d2b125aa846b0d6b⟩,
⟨5808,0x1babcfe08b03f81a808003a81d00e105d02e01620ac054827411408804381c4022005,12,0x1a3202e88c507c82404363879d80bc1db21ee47ce96aa⟩,
⟨2072,0x3757a6dd1f092c4582210d404001f00ea07403841b40d805d02c41520a004e826412c08703881a8090037018007c022005,25,0xf5415824e30a3616981e383b6c770169d1d4e37f479d881823de5ac08790fb52c2859c46f0913a1c444408b4690a6⟩,
⟨3751,0xe206a03380e806c033018a0ba05882b41520a004e826412c087,11,0x4e309c00f1c1f9c37f49410ff723de440871110a6⟩,
⟨2072,0x69b747d9d012584001f00ea07083601800a904f02640e206a0280120060011,50,0xe30ed9204c3e7475393a71eb03d507058ac12d3052c0b4e96a4103022708cc0e9a227617d4697001400245820b0a0de128944cd4ae295c72b825738ae115e82bdc5710b4b96922d1a20b84fc10fd1c4436907da913a2d025a08b421102⟩,
⟨3738,0x358e22108003cc1780ac03880b4022005,7,0x2f0b550d8e2d4849e0a580d2e⟩,
⟨3738,0x1a6d118088435010007503a018e0b805602a414c08804381c40d404801e00b4022005,17,0xba2d541f30b520ca42d3a5a6066d8ac128d8382c74d11f123f63cecb4b9692⟩,
⟨3738,0x1a6dd1f08c04582210d406782000f807503841b00ba05882b01520a004f826411408703881a80a00480180074022005,25,0x81e1d480f90abe0d922d5435acb52110519de3a688d8100a0b9a04c07519027253a3b643dc8f9d22043888b468e85⟩,
⟨3748,0x6eac46010007c03a41c20da06c031c14009f048021c0f207103701800a0030,24,0x282051ec77b13a5207a4e4ca0f13e518cc31a48d80d8e1b2434a840f081f1a5c58a8b20964719de55f0b55139f⟩,
⟨3751,0x23011088742000ff07c03a41c20da06c031c1780ba05c029014009f04c824010e071,23,0x504060b947b1dec4b509d2903d233c4e4c9ee900a18cc31a48d80d2e18fe58a8b2096472ba63a14722939f⟩,
⟨3748,0x1bab118088443a10007c03a41c20da06c031c1780ba05c029014009f04c824010e079038814006002f,5,0xd920fea3a9c7520c7f⟩,
⟨3748,0xd36888443a10007c03b01d40e907083681b00bc05d02c41520a4050027c13809b04c824010e071028012006002f,27,0x4cfc8b294ae29585084929903d27ba31986348e41204836fc7520d6b2d4848608828d2e18fe58a8b1b16412ce237847111102⟩,
⟨3751,0x8c04421be0cf04001e40e507083781b40d806303001780ba05c02d81640ad052028013e09c04c823810e060,16,0x26ac3b4c949941022ca4a5c60b93dd2014319863496362c8259c4742927f⟩,
⟨4504,0xd91eb1c2fc0fe07c03c80fe071037017807c037,5,0x9ca1a5624b46b596a3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨189,0xd37674015209903881a80a0040,64,0x1e385080854141023563a9ca360ab925a83b6c7210ee01bfa3cec75207aa25044a188f787d21d341698742916b0c3620604170426143025f04110803082802f463f801208820f041bd16082c283784a2513352b845714ae995f72b8257a0ae209f8017e43f40668e221b483ed489d16812d045a1050d9102⟩,
⟨1044,0x4521ee0e706782020f0070834019e0c605882a414009f04c821c09c006,11,0x4d5494e0edb253a2da40e3100a1c82469c7428e22⟩,
⟨2051,0x1a6ece803a018c0a904c81c40a2040,74,0x7fd8eb31b1c405ca0800bc253e409c9f90fce0f723e7463210f2211845f4853113b08285a3450c16aa22025a9062e8e032d3a2cb85b8969815823d6055c8d2e18fe0050009037a2c105850b1316412ca63784a2513352b8a574cae395c12b9c5708af415c413f038886d20fb522745a04b411684143644085d48431086c2dcc21c03c1071202fc87e80cd⟩,
⟨905,0xd3767401d00a904c81c40a2040,43,0x4ba058790bd295c4a74a360f9d23e247bc79d8aab1d443b807460803071231fc1bd0de128944cd4ae095c52bd057104fc00bf21fa03347110da41f6a44e8b4096822d08286c8810431086c2dcc21c03c1⟩,
⟨2051,0x4fc21d079836817c0b805302580c004c,6,0x9740b0f218052b8a179421⟩,
⟨2051,0x1a6dd1f08c043a0ea07483841b40c705882bc1520a004c821c0e204e0260120022005,23,0x504077b0eb316e24e28560946c24a4200c6c700bc0f544a743fb0c7f22042dcc7460ee0273e5aa8b521105⟩,
⟨2072,0x1a6d11808841e40ec07503a41c20d006382a413608c0438138098048,13,0x115727c23bd858d0b1c165c2dc49c50ac128d84948b10139f⟩,
⟨2051,0x1a6ece8031c1620a904c81c40a2040,42,0x7788ac116e05a60a590818250c3fdc93a880314305a4888086fa0f2e269c009037a1bc2512899a95c12b8427e005f90fd019a38886d20fb522745a04b411684143644085d48431087010d81e08389⟩,
⟨2051,0xd37674018e0a904c81c40a2040,45,0xef116e02b04b49097b1d2e4ba0b4c0b0f296452b8a56946c24003ce8401939f1dc031fc4d3837a1bc2512899a95e82b8827e005f90fd019a38886d20fb522745a04b41168414364408218843616e610e01e08389⟩,
⟨2072,0x9f84520f3075036018c0ba05802a41400990438180098006,9,0x102803963a5874c92e8161e52b8a568e22⟩,
⟨2082,0x22907903a81b00c605d02dc1600a9050026410e006,6,0x81401cb1bce3a5871115e8⟩,
⟨2094,0x9f84602290ce06301f60f407903b81c20da06c034018c0bf05e02bc14c0a004e8264128090044021c0c0006,19,0x405c7fd8fe123244d6084c8fce18c831948c014101d0e071881416262c76590493f8ea3⟩,
⟨2094,0x11608a433819a0c603ec1e40ea07483841b40d806803181740b005782a4140099048021c0c004e0240100074006,26,0x5608b7112f6390c5081012105c51fca361200215a47ec901113b1e743a8c76c95e82c022dcc9290de12274286c7111102⟩,
⟨2428,0x11808903340fb07903b01d40e106d03601a00ce06403101740b005682801320600270130090040,17,0x9f614243fe099316ab15822c685940b0a16e24f4089d0a1b2c345880b358ac3⟩,
⟨3559,0x46019e0cd03c81c20da05f02e814009b04c825812a08e,6,0x80511ab2276504085310a8⟩,
⟨3735,0x11808b033c19a07d83d01e40e106d02f81740b805902b41480a004d826412c08e,9,0x100a236044ec9939171251642446f3966b⟩,
⟨3738,0x7e83c019a07d83841b40d806802fc17a0ba0568280136060,7,0x31989ac11b022764c9c8b8928b⟩,
⟨2072,0x11608a444821d0ce06301d40e907083681b00c605d02c01520a004c821c0e205102000e8022006,49,0x132626b0315062e913b28203f8085310a81fac3c7074d0e9712f84e28a3a947728d83b6c7210e8a1e7447bc7cc882e087a4b50974082224a4206063f8fb508825904b358de12274286c71111022ba6571caf40ba9086210d85b98438⟩,
⟨2094,0xd36e7f045822910e86701e40ea07483841b40d806803181800ba05882a414009b04c821c0e204e0260120022005,38,0x96a10fe03964d74a08102728ac4fc87ce8c64211845f487910a62276105062e8b2e16e22b0492912681a5c31fc7da80142c4c5904b29967b2ba6571c8f816a4220a37847111102⟩,
⟨905,0x69bb3a00a904c81c40a2040,68,0x211842987cc913b253a10508600e8618ba4ba05968b70161e52c8a57142f284220b8b468a182d24486088086fa1030200c1c48b73086c10e02188ba91a5c31fc3cb89a7002800481e0837a2c4c5904b298de128944cd4ae215c52b86574cae395c12b565738ae109f8017e43f40668e221b483ed489d16812d045a1050d9102⟩,
⟨1044,0x6d481e606b,5,0x14b01a1a5a5cb490d11⟩,
⟨2051,0x69b84961a807f03f01f00b605802bc15208804382000e206b02d014009203a,23,0x24786b50d942b0a36446c696aa2af055f05c78cef111c3d0c3dc8ed924fe1f3cb4d0d392d2e5a486888d03⟩,
⟨1792,0x67401e40ea07083601820b005702a4132040,45,0x1095182e42a09c51477282051b07698edb1dc04b9c8c60f3a0e0028408f78fa01f32597c6f095c22bee57a0ae216012b8a4b506f415c126ca280099a944a2b8627e087e8e221b483ed489d16812d045a1050d9102⟩,
⟨189,0x34dd9d005482640e2040,43,0x33bc6f28f4310063b64380041426ca4d906cc0a00051037a06848a181a22344005e83892bd0570cae209f8017e52441bd10fd019a0f044c311022894269c61313351c4436907da913a14365a04b411684⟩,
⟨191,0xd6486a02e00ea05c02a411008704001c40d6050,7,0x380c6778871172020ac6808d02⟩,
⟨205,0x24b114867033410007e83c81d40e907083681b00ba05802bc1520a004c821c0f4006,20,0x1f9c35d08c412e822762088751939f28d8480085691fb1e743b6475496411bc244e87111102⟩,
⟨191,0x19d0075036015209903881ac0a0040,73,0xc3b08e431a45eb017901bc50a85e4141021fc4a2c8f792d41f323a580668adf15843b007018871103836486c70ce31a5634a86b5886c1b3002fcae715c72b8a5710ae115c12cca590475489f81bc2440899a8c16184c51287110da4002800487da913a14365a04b4116842d2e5a4c87e8c7018fe5a74a5916982d2855f0b551696017a34046810d04⟩,
⟨205,0x1ac907083681b2099,3,0x5048890111e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨648,0x353a2300cd04001c20da06c035c1740a004d81c40c0051,11,0x2ccc5b88b2e27e45aac6330c6529645a60b208ba9⟩,
⟨890,0x1bab08083841ba06b,4,0x1850514061d8d98⟩,
⟨905,0x1babd4ee7404962300cd03841ae09904401c40d6051,27,0x272c30208cd1b242e9c2fa945627e4310c62a0c6406f436601440c7f22744cd487e959d2d540334b4c144a2c8234086820ba9⟩,
⟨961,0x69bc4962210fd07802020da06a82e814009903881ac0ae051,28,0x22202b086b58ba815a02fb84ed0c3c139636486bb9456188631901bd0d982d3a5674b551696019a5a60b4a0c7018fe34086820ba9⟩,
⟨191,0x67401d40a904c81c40d6040,50,0x59f8b2e283c4f8461d8d6b18ca21b01e08be128200e245d480bf1a0834b860b0c262d2c5a54b4b96932d3a52c8b2096652cd6378499a95c22b8e57044fc00cd2d305a50a2510fd18e002f463f8e221b483ed489d16812d045a1050d9102⟩,
⟨905,0xce803a8152099038814409a040,26,0x7308dc915840f3c56304362964378406696982d2851287110da41f6a44e8b4096822d0843f463800bd18fe4cd450d9102⟩,
⟨961,0xd9188c03500f207503601a00c905c02a4110087,4,0x1eb0382c9299614⟩,
⟨905,0x67401d40a904c81c40a2040,32,0x1b920f2c1e7843115840f04597038917525a746f093351bdc44087110ea9019a36907da913a2d025a08b42144a143643f46380c7f29645a60b4a00bd⟩,
⟨1792,0x33a024b07903a81c20d806682a4132010,15,0x37241e583cf266a37b887e91021c4436907da913a2d025a08b42144a⟩,
⟨2051,0xdd586641f20f207503841b40d8054828013208703881a00a004d,11,0x27944388d9828c838146f912682204388875495c1⟩,
⟨2072,0xce803a81520990388134092040,44,0x16e2394c6e48a92079e32940648181032247006b5880302f0309899a80122a665aa8b4b09f81bdc033487e8c7018fe4408a590e221b483ed489d16812d045a10a250a1b07122bac6a2969d2d305a5005e80bf⟩,
⟨2082,0x34de07103501a00b40580280124022005,6,0xbb80c9030254ccb551696⟩,
⟨1792,0x67401d40a904c81c4092040,43,0x364840d88711b305194a320e051be449a08e008220e002cb840c0aeb184c0048b4b0d452d3a3aa4a5915c113f00334b4c1694289443f463800bd18fe38886d20fb522745a04b4116841436440805f8389⟩,
⟨2051,0x69bc4fc24b0cc83a81d00da06602a414009904381c40d4068028013c060005,25,0xd2c25d0207c7050b80196832940c88d6b10063888b4e957c2d545a5875480cd18e031fca59169819fe5a545971694⟩,
⟨191,0x33a00ea05482640e2040,57,0xf33264e4ba0a00940028ca51907610cfc1ad633984018b7127da383c76508710782382c9298e9e15841c001c48cff017e305861300122d2a5a744fc0ea929645850b2096652cd6378406696982d2851287110da41f6a44e8b4096822d0843f463800bd18fe4cd450d9102⟩,
⟨905,0xce802a4132071034814009a040,55,0x20ac4388b82168e339c6c90d8e1ea05194a320d9828442dc469914101d9438645610d6b15e833906778d3a1a8a52c8abe16aa2d2c5a8cb4e89f82c28378406696982d2851287110da41f6a44e8b4096822d0843f463800bd18fe4cd450d910228f05208a4e00bf⟩,
⟨1792,0x1a6f08083e40e206a034014009e030,2,0x40b0d98⟩,
⟨2051,0x6eac46010007c83c81d00e106d0360170071034014009a030,10,0x6968d9213ca3638a1814b928644c4098c9665⟩,
⟨2070,0x1bab08083e41c2071034014009a030,3,0x2794a320d98⟩,
⟨2072,0x1a6f0fe03e41d60ba04001c40d00500268100074030,16,0xfc025e83f907b926ce32ac3e509e51024207c40e957c2d545a5894a12ac⟩,
⟨2080,0xdd5ea7443a1b008003f41f20eb07083681880ba05c02c414c0a004d826411008703901c40d0050,22,0x6df939e10403790a05913b207652e4759918926ce364069714b22ce2378406696982b8e4a509560871⟩,
⟨2051,0x69bc43a1b007c83ac1b40cc05d02c41520a004c821c0e20680280100074005,46,0x982145525d04fd89ec0b7116e62e006c9081c195634b45a381891b1c208040c13741584495490c0803102c21c46a294b22af85aa8b4b16082ce259dc6f080cd2d3031c063f913a143638888811478292652545971694⟩,
⟨2072,0x1a6fcbb06401d60e1058028011008703e81c40d00500268124060005,19,0xf3c14e0ddb05222dc45528b80103832ac5a3818905ec5a04b4a15332af85aa8b4b0178⟩,
⟨2070,0x1a6fcbb092c3320f907583681980ba05802a414009903881a00a0030,53,0xdc01c823bd881e91a923563184a058e4922763acc6988d8e1b1220609ba0ac224aa3d3040b0d2e00245a586a296a32d3a37b875494b22c1058a8b2096652ce23784066969818e031fc7110da41f6a44e8b4091022b8e5704a3c1492292a2cb8b4a0d72⟩,
⟨2072,0x36fb9760fe06641fa0f907583841740b005482801320720388100074031,17,0x3cf084a34bc4bd14b928c84d9c6c811021b483ed489d0a1b2d024a509560d72⟩,
⟨2080,0x67401f20cc05802a41320710340100062011,65,0x6bf0dca35645490b801e7437905610b7323f64d1092a93d814043d30435936312f40b80208042501780bd87550ea92964599468612942558525465581901b1c2060b388de113f00334a250e221b484408b51969d2d3043f46380c7f1a8a4cd44d38b2e2d285aa8b4b00121f6a44e850d96812d045a1005f80bd⟩,
⟨2051,0xce803e41980a904c81c40a0040,54,0x9820d921bc834b46cc0de903264ba072983c9079e20806c70818102c200c4d380122d2c3514b51969d1bdc52c8b388de1266a5704af715c413f00334b4c144a21fa31c063f8e221b483ed489d16812d045a1050d91021a1851e0a4a80bf07122cb8b4a00bd⟩,
⟨2070,0x6eac4960fa06601f40f2071034019c0a004d,13,0x8cd11ac4f604b58b7319ac2e005c80b471a543640abe16aa⟩,
⟨2072,0x7f01fa0fa076038416e0b00548280132087,6,0xa28133f267437a46f30e22⟩,
⟨2080,0x12587001fa0e106082e01600a0,3,0x46ec9a09364⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2094,0xce803301600a904c81c40a0040,64,0x7f61b444ee87e025c41ee46c90d980f94207840f881c118210944bd082017002dcc1e493d825d020604d3957c1d5437b8a5916711bc20334a250e221b4843f46380c7f266a440894a12ac2924363840b0cab032200487da913a2d025a08b4216aa1ad6200cb4e969807122cb8b4a1495017e286cb4b00bd⟩,
⟨2156,0x1a6fcd1092c33210007e83e01d60da06602e81620a905002640e205a,57,0x16ae2076486083d0e1915844700239017b17ac31845e4140b01b8507861d913b0b7651388c48d2e182c0048b5516961d5452c8b0a16362c82591cb388de1019a31c063f8e221b483ed489d16812d044408ae395c12bdc571094a12ac28f05248a4a8b2e1ad65a74b4c1694⟩,
⟨2051,0x67401980a904c81c40a0040,50,0x209097a103e20749b20d9810d821c44170d8e102c32ac0c88d6b10060e244d38c26266a0048b4a969d2af85aa8b4b09f8019a5a60a2510fd18e031fc7110da41f6a44e8b4096822d08286c8810d0c25284ab0a3c1495017e2cb8b4a00bd⟩,
⟨2051,0x33a00cc05482640e2040,36,0x3963bc471f0b7115840f3c9740b33158c10d85d40803165c005000915c413f00334b4c1694289443f463800bd18fe38886d20fb522745a04b41168414364408a4a80bf⟩,
⟨2094,0x1a6fcbb07381dc0ca04381c40a204d,11,0x2d987788e3e16e22b081e78b33158c10d8b4a0ba9⟩,
⟨2156,0x1a9d0e703b81a00ca064824410e04e,4,0x16cc3bc471f0b71⟩,
⟨2428,0x674033419006d036019e0cd06482e81620a9050026c132091,14,0x89d8dbf1e1c48607788e3e1c9444087110da41f6a5a04b411684⟩,
⟨3303,0x7303340ec07083681a00cd06502e816209b048823c10e04c,5,0x117d164444ec7ee0e3b⟩,
⟨2428,0x33a019a07903ac1c20da06c034019a0c905d02c415209b04c82440c004c,24,0x16564f84a080e381db44ba058793ed12f837b8a4a8ce727aa5248b100de11c4443f48810da41f6a5a04b411684⟩,
⟨3337,0x674015209904881c40a2040,44,0x234e2db45b88ac822762b087f3097c1e06339c6ec8dee29645880ae395c113f052484018ba9105c4f54a4980bf2c4c378406696982d28512871110fd18e031fc99a9102017a36907da913a14365a04b411684⟩,
⟨3337,0x33a00a904c81c40a2040,43,0x502c9f90f2916de3a1877892e816e22b0821e843808620f3c6848ba9296458986f093352b8227e006696982d28512887e8c70017a31fc7110da41f6a44e8b4096822d08286c8811493292a4f5405f8803⟩,
⟨3341,0x10e878039c1c807903b81c20da06c034019e0cd06503241740a004d822010e060,11,0x44ec720917d202a31909f9140b26ee3d4877895c7⟩,
⟨3520,0x3757af6d6489f846019907d03901c20de06d03601a00cd06482e81520a004d822010e060,32,0x119a2358587896a16a235ac6ac8f5224aa33bc5eb8ed31de4386489d8d8e1790502c8be945027c236606320c662d3a52c8ac496aa2c285904ae395c1⟩,
⟨3529,0x33a00df06b83381920a904c82400e2040,58,0x584036f17204ba05c10d2b06ea35ac76d0d920bea495467781cc285446ac70c8e8700280048b4e95472af85aa8b4b16141bc24cd4ae215b02b8227e00669698289443f46380c7f1c4436907da913a2d02286c88112ac28f0525405f8d09079e5a08b4213ed16e25a5005e8c43⟩,
⟨3520,0xce803401920a904c82400e2040,45,0xec522164f84a080dc91b804fb46868c16184c5a58a5916142c4c58ecb208de1266a5704ad595c213f00334b4c1694289443f463800bd18fe38886d20fb522745a04b41168414364408a3c1493292a4f5405f8803⟩,
⟨3529,0xd7b6b244602210a403e41c20da06b0334132068028013c092008,11,0x2a381489095152250889f090a817c25040a5900cd⟩,
⟨3557,0x1af6d3788c04420f907583841b40d00668320132068028013c022005,25,0x352163400700180135195608b00bc80de26ea2f20a0c8dc92d305a50a9996aa2d2c5820b10147829244f5402a8ac2⟩,
⟨3520,0x67401a00a904c82400e2040,60,0x84a208c4bd0d921b1c4d8ca3294641b3031745b88de52380208857a0ac21b80269c60b0c26002434e86a2969d2af85aa8b4b16411bc24cd4ae115c72b8227e006696982d28512887e8c70017a31fc7110da41f6a44e8b408a1b2204343094a12ac28f0520805f88031a120f3cb411684⟩,
⟨3520,0x33a00a904c82400e2040,64,0x6a42c6c00e0030026a32ac116017901bc4dd45e414191b924700411005515e82dc456113dd27b44e9c6e003cf182c30980090d3a1a8a5a74a9996aa2d2c5820b100de1266a57084fc00cd2d305a50a2510fd18e002f463f8e221b483ed489d16812d045a1050d91021a1851e0a41149227aa02fc4018d09⟩,
⟨3529,0x2300cd04001e40e106d03601a00cd05d0280136060,3,0x3194b559641⟩,
⟨2089,0x1babda96a774801e00ce06681d60e106d03341740a004d826412208003881a00a0030,18,0x8d3913b18c841209f28b711b1c10e4414881f103a31fcb4e957c2d540334b4c107e⟩,
⟨905,0x19d005482640e2040,51,0x25f0561038915e820a46cc0dc912f4419c43883cb20fc11046e00d0910065208a3c00bf2b9c571cae115c12c8237b84fc0de1019a52c8b4e90fd1a745a606380d452d2c5a5005e8e221b483ed499a89a7289444e850d8c7f22045a04b411684⟩,
⟨2051,0xcd104701c20dd0668104022005,4,0xb7602748be8c3b⟩,
⟨2089,0x36a1ac90808384182037,6,0x4970d982d3a34e0a590d49⟩,
⟨3337,0x33a0098047821c082021,4,0x1c7619d833d1684⟩,
⟨3520,0xb802000e20680328134092030,2,0x4090ac6⟩,
⟨3557,0xdd589983fc0fc07d03e41c20de06001c40d00600280104070030,13,0x134b1a3c51944ee881f2d5a1ff452709b71b1c5484abe16aa⟩,
⟨3570,0x3c210007f83e81d60de06002e816c09e,8,0x2696462ca4992ac2bf85904b39163c⟩,
⟨2858,0xd4e83ac1c20db058028012208804381c40a2049,11,0x2ca89f195bb1bb62cb85b88ac615902ea4a0e8afb⟩,
⟨3658,0x11883e41d00e105b82a4132087,6,0x6fb8e22224e5718af51245⟩,
⟨3681,0x6a01e20e80548298122087,3,0x3d0c8348e1d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3734,0xd37892c43a1f008003c41d00e105d02c41520a104f0260120087,28,0xa52048c61283a5079e233405593d8165c4fb456113df27e04eb49fd1498292a3e5843896982d28534ca7016aa2d2c38b40088692⟩,
⟨3734,0x69bc4620f907883841800b7054828413c087,33,0xe2925544c04a3691f11f3c3d0c7c612c124083a58b2b96632cc04bf8a1a1174230c40c8b4e94b22d305a5071695de248a4d787308eda2bd45184725126b⟩,
⟨3735,0x1f108003e41e80f207403841b40b8,5,0x13192cc450ccb2b1654⟩,
⟨3738,0x11883e41e20e106d02f816e0b0054829812c08a,18,0x987940e2cc651a89608e9725f84c04a5690bf23e248088fc0f8c2bec49149359461⟩,
⟨3742,0x1f807c83c41d60e106c03301900c005b82c415209f04c0240040005,31,0x2ac09383cf2d08304050c127324de3088560969425f82cb4b4c1432261e4bf8922926b235e518443892752d2449c091885980ac844e89af122f⟩,
⟨3748,0xd6403c41980c806002e81620a904c0240040005,23,0x3520b55012729a602ac1e79684143049cc9378c2215825a50596969826bc21c493a96972d2449c0918922f⟩,
⟨3742,0x7c83c41d60e106883201800b705882a414209f04c0240010005,39,0x1c02d30220079e285450a07f92a42534c6c70d922d545a90b4e8ea4229459c8b300e9e119a4f6098a93ed239c4f7c9f811cd1752491493586920c3616602b2113a26bc51844389495⟩,
⟨3742,0x4620f9078830016e0a9050827c112087,36,0x25f8502ca1914222cc450cc74b96562ca84fe874f14941f3c48bc9188e9a28c240d07110e25059638b400895de248a39849358eda2bd4452086991af0b30159089d135e⟩,
⟨3751,0x3e41e80f107583a01c20da06b031c1700a1,12,0x2c18598c9c7131927e047349d693fa1d2e5184a411494⟩,
⟨3742,0x23107c83c41800b7054828413e087,45,0xbca178e2f8088f8c0f1e3a308881a0c701d4e5a5c97e1692192c42fc9380f9e215a48088fc122f246207206fe8f431d3c16608d790d320444520716801400225718afb15de248a159089d135e1cc249ac76d15ea⟩,
⟨3658,0x23107c83c41800b70548284132087,20,0x1f3c45d09179231033840d47a18df91c94388871680112bbc49149af0e6124d63b68af50e9e⟩,
⟨3751,0x23107c83c41800b70548284110087,41,0x14e02d540594b5208cd2d3a4f6075213ed27be4fc09d693fa1d2e5254a4a126f1f3c480891792311bfa3d0c7168011248a1a48a308e96206846188ba10321c94577874f0e6124d63b68af5135e⟩,
⟨3778,0x8c41f20f407883ac1b80da06c032018c0c005e02e816e0b1054829014209804b0250120005,29,0x10ca12825048466909527b04dd075213ed2c08473c9ef93f02cc859849fd13191d2e4248922935e24d61a48a3090342bbc51e0a4a1495⟩,
⟨3891,0x3e41e20e106d03601a80d106403181800ba05b82c41520a104c0258120005,11,0x432897e166428244bf875211cf27be49ac3491461⟩,
⟨3778,0x4620f907883ac1b80da06c032018c0c005e02e816e0b1054828413009604a0240112005,16,0x28644bf0b31140b2cac59509fd0f3328443b087b9926b28c240d0aef1494⟩,
⟨3734,0x23107c83c41d60c005b82a4142087,33,0xe9725821c6c7610195292838b40088797248a3250a308e9620684500854918622e845048190e4a2bbc3a78730926b1db457a889d135e1c4a38847140ea7⟩,
⟨3778,0xfc84001f20f107703a81d00e406302dc1600ac053028413a09b,14,0x908130128ce450893d13e025784b08b2b966d2c92598cb309660⟩,
⟨3778,0x23107c83c41d40e106d03181740b705602a414c0a104e826c12c08a,17,0xe97257852b48e6931d26323b0895311f124043a687c612311f3c49149359461⟩,
⟨3891,0x6a01e20e805c02b41520a6,2,0x902122f⟩,
⟨3658,0x11883e41e20c005b82a4142087,21,0xec222e846187140e21206440d074b0ea71c943a7871695de22744d787308f3324d63b6892295ea⟩,
⟨3734,0xf884001f20f407403841b40b8,5,0x131d295a598874b9656⟩,
⟨3735,0x92c4620f907883a81c20b7054828013a087,35,0x592cb31927a263246209fe0fce1fc24f8095e12c21d2c4a9874d0e2123e242b48fd92021e863e309188f9e22e8461871695d22b5e3984799926b1db44914af51461⟩,
⟨3738,0x23110e83e41e20ea07083681740b70548270136087,13,0xe9a23323a207cb0f9e227638b4ae60f3324d63b6892295ea⟩,
⟨3742,0x43a1b607c83a817c0b7054829814a096,5,0x1301217a42fc92291f8⟩,
⟨3751,0x43a0f907b83a81c80b7,3,0x519c98094ad⟩,
⟨3381,0x8c41e60da06b030017609c04c024002c005,26,0x2983cf045a142828e00df142e458027896852d285a24b4c0d35296252c86a214210b30159089d16972d245a2c99a935e⟩,
⟨3778,0x11887e41f20f107503841b40c005b82a414a087,39,0x31988c912cb29064fdc908143328ce34d47538f431d163a3071084d31d3c47c400895f61cc23b68af50ea624d63250a3096632c6e5900b3211500b303a68b300e971c94159089d135e⟩,
⟨3738,0x11887e41f20f407883a81c20da06002dc152087,36,0x259447846328ea7216242cc85f90a42866388484910e71f183cec8a792da1d84454074d16402cc85984b300e2d2bec57a8922913a1db43a989358c9428c23a5c725135e⟩,
⟨3738,0x8c41f20f407883a81c20da06002dc152087,25,0x1091229e4b687cb8f8c23e251a8a07940e260252b4852131d25d24c3c74d0e2d248a44e8753126b28c23a5c725135e⟩,
⟨3738,0x4620f907883a81c20da06002dc152087,22,0xa1212fc260242fc8a80f9e246238847c60f3b24044b8474d0e2d2bec44e89af0f3324d63b6892295ea⟩,
⟨3778,0x7c83dc1e20ea07203841b60c806002dc14009c04c0240048005,33,0x4f0011c2860b440b2d15825a509ef83cf2d3031a06a394492d3a58f0a368ea726023250a308c24288c46bc8ad115b22745a34b4516972d245a2ca25135e⟩,
⟨3735,0x23107c83c41d40e106002dc152087,35,0x4834a3392a62cc042fc98e8ec21c5038848f886ba240447e07a18f8c1f1e48c47cf1331288c3a6874b8e2d002257d89af0e611e663b6892295ea1d4c39289359461⟩,
⟨3738,0x1a808003e41d60e106d830016e0a90500260120087,29,0xe082cc43894b1f0ac218d214a4606809129c05aa8b4c16962d280f3ca4c8a1509e451208ad915a289430900089245227432509af1498⟩,
⟨3778,0x1a807c83c41d60e106482dc152087,10,0xb2b966327f438209d693b81c4a49149359461⟩,
⟨3920,0x8c444221d0f004001e80f207083701b40d806202f01740a004d8250118060,8,0x281646ac89d909518d23f38ae615d2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4000,0x1a6f07f03f01d60cc06403001200370180090028005,12,0x14280f3c3fc9521010e36486c716aa165c2b08b4b1694⟩,
⟨4338,0x10e877033410007e03e41d60dd06d03381980c806002dc1580a604e02601200880438140060024,38,0xa7414ce013a02042d30d09079e49bc50c12731f400e600e1938e2832467c744061b22ca44ec06f8014002244e895613322904526cb429498119a4f609f6935e292a5824b390c3b⟩,
⟨3920,0x8c43f210007c83d01d60e106d034419c0cc06403001780b805b82c81580a60500260128090044021c060024,38,0x8c69455217e4bf0745940b230045ac87913ff1ea04cfc9ba16402cda58c8b0214332ce45990b3096602bec5730afe113a19284d78956133228f05250a491493292a2ea47f115af⟩,
⟨3920,0x23107c83c41c20c005b82a4110087,58,0x3fc9521143036486c716aa1f405a9099c966c01be50449fe1433033847e49749319261e3d4046693d827da4f7c9f813fa1d2c1ae885691fb240447e04388dfd1e8600449af0f33248a5250a49149529365a14a4c16972d24527074d14611d4c3928730926b1db43b0874b95ea⟩,
⟨4338,0x7c83c41d60e106d02a414a089,7,0x4b0474b0f73240449149359461⟩,
⟨4353,0xd63e9bb47e26707f03c41800ba05b82c415c0ac054826012002400f0050010005,19,0x2403160d390472119c2e904f507e81698b4208d5079e49bc50c127318444d7843888cd⟩,
⟨4000,0xfe07c83d01e20eb07083681900c005e02dc1620ac054826012002400f0050010005,29,0x166225fc59b8a1a133f2d303e80b4a110125584cc8a49149b2d2e5a48a4e0871119a4f609f693f026bc4f7c9fd0e96248a51849359495⟩,
⟨4353,0xcf03fc1c20b7050027c11c087,3,0x38e88cf11b0⟩,
⟨4363,0x8c42000f907a03a01c20de05e02e016e0a4050027c138098047021c0c0037,12,0x18d2590085910b32cc8429098e90921286250071d15d8⟩,
⟨4834,0x69bc1fc0fc07583381900c004c01900bc05002200dc060008,24,0x9ea14a4b42058f142a2a3c14807f92a8e54cca908b81152436486c716aa16e25a606558ac22d2c5a502b2135e⟩,
⟨4000,0x8c41f20f407883841800bc05b82a4138087,69,0x151f29a218b011007e807e81f801e7949624de286093992e2262a4ffc9fe8c4322161ee40980135026401e435986b41f403ccc64a12ac29363b0816588711f1843c87168ba9119a4f609f693f027be4fe874b1245292a037cb4294980022186c880913b1d3451847530e6124d63b68af513321d2e44e89af15cc1c363d4072515d8⟩,
⟨4363,0x10007c83d01d60e8070837c1a20c005e82e015809c,7,0x4588b30931526324ffc9fe9332⟩,
⟨4000,0x4620f907a03c41c20c005b82a4138087,46,0xa05941e218a31a4b20116228665990b309660263a250c71d110b1f4044ecaec15cc22743ccc64a1332292838847140e1b1ea023349ec13ed27e04d789ef93fa1d2c3a687530e4a1cc23b68af5124528c249aca4a8e97⟩,
⟨4363,0x11888b443a10007a03c81c20de06d036018c0b805b829014009d04d82580c0037,9,0x10ca1282502c8491180228a42a86349640⟩,
⟨4834,0x8c443a0f907903841be0dc06d03001780ba05c02dc15c0a6050027412c08c,13,0x118d217e50a897e140b215c3f447e715f62bf857488b5935e⟩,
⟨405,0x23107c83d01e20e106002dc152087,55,0x463485f942a25f8502c84c10b025ba4b889ff910b26e85810b3216612cc04c640ca916b1f4023349ec0fe227da4f7c9f813fa1d2c0044afb15fc2b5e491489d0c9426bc4ab09991478292852547610e211c5043c87a80e9a28c23a987250e6124d63b68af50e97⟩,
⟨4000,0x2000f107583a01c20dc06c0340140060,4,0x2c80596063293fa⟩,
⟨4066,0x23108003f01e20eb07403841be0dc06d03601a80c005e02dc140094048023810e030,34,0x3fc9521143036486c716aa2d285a90b4c1411282446ac880913b119a3f389ec0fe228044f7c7d015d82b985748ad7913a19284d78999149529365a5cb49149c⟩,
⟨4066,0x11883f01f20f107583a01c20df06d03601a80c005e02dc140094048023810e030,9,0x143228285988b2b965627f44ffc7f11461⟩,
⟨4066,0x8c41f80f907883ac1d00e106f83681a80c005e02dc140094048023810e030,7,0x4fe8b2a13fd28663f88a309494⟩,
⟨4353,0x11883e41ea0eb07083681b20c005c02dc14c0a004b023810e030,31,0x1fe4a908a181b243638b55169422025a9045c169822765044a1e14340338509c00895d82bec573089d135e2664526cb4b969229384b84a1114b9⟩,
⟨4363,0x4001f20f607903a01bc0da06c035018c096,4,0x281659808629432⟩,
⟨405,0x11883e41e20e106002dc152087,49,0x3f4079e3a909378a1824e64f7cb4a0c662d3058f0a09140b25f8442c8808fe22972508885a1344032a21c47c610f21c3638a07108f501d843a68a4d949426644ab074b9461192838b4008935e1cc23ccc76d12452bd43a98725126b⟩,
⟨1633,0x11883e41e20eb06002dc152087,69,0x8b2231a19846fe80a322d62f607128d980b4c16ec2698be0155a2b0431b809d047c08b401f009101f25484a7694e029a6014c06d851c2d54303c27a83f42d481080613144a2d080f3c6260c712d3052589378a1824e65a5c6390c702d243258a4d949c26644ab000895f62bf835c89af0e611e663b6892295ea1d4c39289358195⟩,
⟨2226,0x1b607c835c17c0b805b82c814c087,3,0x42fc97e0e8b⟩,
⟨3735,0x8c42000f907883681a80c005b82a4110087,44,0x21a30342a20091182c0f3c27894e01844286093996882d545a50b5216982822504845916972d2459f48a812751f3c47e09188dfd1e8638b400895f622744d787308f331db44914af50ea61c9449ac0ca8661⟩,
⟨3738,0x1b608003e41d40e807003681ac0d406402ec1700b7053026c130096,10,0x98c90e928485980b159301218042fc8a812da⟩,
⟨3778,0x11883c41d40e406d03581a80be05c02dc1640b0057829812c08e,7,0x503ca3594ad255442fc80995f6⟩,
⟨3920,0x7c83dc1d40e406d03581a80b7,4,0x28d4503898094ad⟩,
⟨3738,0x46210007c83c41d40e006d03581a80c806302dc15209b04c025811c087,36,0x171a2d8881e13cc27c04af096116572c505854b3f16622cc65980740131d1ea0466495092a61d8447c490111f81f1848c47cf0e9a1c5a57d87308f3324d63b6892295ea⟩,
⟨3778,0x23108003e41d40e806b831816e0ac0548294136087,18,0x90812a628ce3e78b31966022a04c7445911f1240447e071695f6248a3b68a1792fc⟩,
⟨3735,0x46210007c83c41b40d406002dc152087,26,0x459115025b43e789188f8c1d843a6870d8e281c42389474b8e2d2bec44e89af0f331db44914af50ea61c9449ac0ca8661⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3738,0x69bb3a210007883a81c00d806403001760b105602a413009002780dc010005,27,0xcc8040822029a0537401b853a086e043446a8678079e13c450c127318445a2043889a422e816602b2113a2cfa49d4918935e⟩,
⟨3738,0xce887f02000fe07e03c41d40e507003601980c806002ec1620ac054826012005402780dc010005,23,0x2b504ef0b8e0ff232105bf15632a422d045d00d8e1b245aa85970ac218e05a58b4a0e9a10e2453c89d135e⟩,
⟨3738,0x46210007c83c41b40c005b82a4148087,79,0x23a431808d50cf0364850c16882d485a50639169d16e22dc074d101627984b289f411e1232a3a9cb1b96212c2a5984b30133d2cfc4c6492193042602251085910b321625a4885f88b7212459f48a8859822a0453c96d117424e449d47cf123110e2386c7140e211c4a0b2c7c60f3b1c5a0044afb056422744d787308f331db44914af50ea61c9449ac0ca866117b05064a110e97⟩,
⟨3778,0x36c10007c83a81d00e006a83001760b705602a414c0a504c0258120005,53,0x6301a6e10540480cfe11aa19e01e784f11a1e286093996882d284cf469c9698283431c46a3969d263251c0a36966c2cc04c1098089441d3c42fc45b9245284250888fc11fb240647c44d2117422a016602b21151227449d495216972d245a2c99a935e⟩,
⟨4066,0x69b81c00c806002ec1580980480160060005,30,0x55043015825a60638969d2d485340b5514dd29c0024433c03cf09e228609399688134845d02cc0564227449d495216972d245a2c99a935e⟩,
⟨4338,0x4001f20f107503a01c80e006d03641aa0c606002f01760b805b82c41580a604c0240118005,44,0x171c32105a00b7e165c2b1c6c70d921fb02dc49e8133d2596520c96813f72cda587090696152cc2598098e930128da558cb4e96aa2d302b0863816962d283f889c3941a27623034a10942222a244e89af0871⟩,
⟨4353,0xd3783f81f80e0064030017609801b80c002c005,15,0x38828b8c0609e228583fc952129c036386c916aa158431c0b4b135e⟩,
⟨3778,0x46210007c83c41b40c005d82dc152087,59,0x14e808684f11fc42860611168822023b8899f92cb29064b4045616122cda4834a338ea72c9c598cb309660263243c84388f431d1838842698ec21fbe5a2c93a915122e84cd495200112bec56bc89d135e1cc23ccc76d12452bd43a98725126b032a1984a1094221d2e47ec8f88e9a⟩,
⟨3711,0x4001f20f407903a81d00e406c031816e0b005782a412c087,9,0x12a6241a519c7538e7f2cc04c649228eda⟩,
⟨4338,0xdb04001f20f607a03c81d40e807203181700b705902bc14c096,6,0x9069467254c598085f931d⟩,
⟨4834,0x11887c02000f107703a01b80da06a82f01740b705802bc1580a6050026c12008e,11,0x3f447f0913b27c0466496112bc20265730ae915af⟩,
⟨4967,0xd9084641fc0fc060010406e030,10,0x40008e91b1a3644b50951f2d545378a7008d5⟩,
⟨5806,0x1b4fd90e9b81fc0fc075030015209e04c022410e06102c010406e030,13,0x169b2d2e17f067f16920be6343cb45816f02c44d9c0089688⟩,
⟨5806,0x6d3f643a9c07f03f01d40c806002e815209e04c0240112087030816006e030,14,0x9014dc0d1a2b040b296841a20284850b8a182d5c00449af1694⟩,
⟨5808,0x6d3f4dc0ea06002e813c098048010006e005,11,0x5a6cb55169729c033f8b4901651a20284850b8a18⟩,
⟨5810,0x1b2108c83f81f80c0030810406e020,12,0xc8c26dc52308e91b1a3644b50951f2d545378a7008d5⟩,
⟨5806,0x6d3f643a9c07f03f01d40c806002e815209e04c0240112087030816006e02e,13,0x40c079e1e98091816f2d6419c4b57135e2d105ac0b4a0011⟩,
⟨3735,0x23108003e41e20da06002dc152087,71,0x42027a87aa2d0859f4b4596922d2e31c4b5716b0267a4ca04a20e3a116e4fac95312a825c45a50b4c169d2cd058e4b36165428e051b49030ea726084c04879141a181a39fc70d8e281c423d0c7c792310fec3e7876111f1240647ec8fc0e9a28445084a0c8e971c5a0044aec15f622744d787308f331db44914af50ea61c9449ac0ca8661⟩,
⟨3711,0x11884001f20f106002dc152087,32,0x2c563a9c87490f21cfe38a071091f1240447e07a18f8c1f1e48c47cf1331288c50a4a0e8e971c5a57d89af0f331db44914af50ea61c9449ac0ca8661⟩,
⟨3735,0x1b4fd9103f01d40db0600260120080,21,0x169b2d2e18d420a8cfe2d24142828e03cf142e343cb4584f2134a5124a25135e2d105a50b4c169d⟩,
⟨1619,0xda7ec8b3a20fe07e03e81d40e006403001300900400150082005,29,0x65315b82ec846684e60c8a01884db95632a4253803388d8e1b245aa8638969b2d2e33f856096921a1e5a2c032935e2d105a50b4c169d⟩,
⟨3738,0xd9169b73440fe070036819008003081680a80410100064022005,17,0xbe71b22196469c955f1764351ca6e14e008605a5c29d00fb15825a48b4c169d⟩,
⟨1619,0x369e0fe07e03e81e40ea07303901c00d8064030013009004382000a8041,20,0x28de18d467f04161a223a68291051c079e19d827a9682184c269cb42065300224d7874b946d⟩,
⟨3738,0x6c842020fe07e03e41ee0ea07403901c00c806002e816e0b00548260120087,40,0x866558c6c70d922d540f3cb4d85272d2e13d4b410cfe15825a4861316841a20284850b8a180ca62f609938f501d2e5a50b4c169d2cd051c0a369206287c4bf098094ad248a4d7876d0d98⟩,
⟨3778,0xcdd092c23009e04c024010e06102c00dc032008,8,0xbe61a3401a8517041638b40328011⟩,
⟨3778,0x69bf37424b07f03801b40c804f026012008704000dc038008,22,0x32884300c2c0fa41e78c1609aa13cc2730ec229c03648b551698180c2b0863816962d28159089d1685⟩,
⟨3778,0xfe07e03a81c00da064030017409e04c024010e08002000dc038008,28,0x8662b04aaf8d8d1b225a6029f94dc29c013d469c969d079e059461316841a9a5a882d78a172d603b08b4b969214242858008935e⟩,
⟨4338,0x1bd6d9083f0180090040016008203e01c0064010005,12,0x2a3e53783230037136e14286c696882d425a58b55135e⟩,
⟨4834,0x4960e00480104042019,4,0x18e05a20284850a⟩,
⟨4338,0x1b2107e030012008002c010407c0380100064010005,3,0x538001b90f2⟩,
⟨5193,0x21d07b03c81dc0ea074039018c0a6,2,0x9069467⟩,
⟨5806,0x1b2107e0380180090040016008203e01c0064010005,3,0x43c8971135e⟩,
⟨5811,0x3643ac708c83f81f80e0060010406e020,5,0x16a418e25aa8b5914e0⟩,
⟨5812,0x6ea82300e0064030013c09804802000b004101b8080030005,22,0x508430082a2b041e79698024613602f98c712d3a5a20b5216960ac844e89af16972d245a2cb4204f5⟩,
⟨5811,0x1b2107f03f01c00c80600278130090040016008203e01b8080030005,13,0x646136e54846c716aa2d685acc46a96972d245a2cb4204f5⟩,
⟨5812,0xcbb892c1c00980208084038018,8,0x18e05a202fc168509a813cc2b2113a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5806,0x1b2107f03f01c00c80600278130090040016008203e01b8070010005,12,0x2d1017cc63803e807e40f3cb5a16b309ea5ab89af08d5⟩,
⟨5811,0xcdd092c1c0098048010404201c,7,0xfa01e784d52d6814282b2113a⟩,
⟨5813,0x92c1e60e006402600b2018,12,0x15c05a5c56096922d165a1027304f52d105a50b4c14b2⟩,
⟨3778,0x6c843340fe07e03e41ec0ee07503a01c80e006d032018c0c005d02c01520a604f026012008704000f806e008,22,0x56080622d64150829116b52d665a20b4a1698296451249050c0d2d5c3b082f0913b00ca004489d135e⟩,
⟨3778,0x364219a07f03f01f20f607703a81d00e4070032018c0c005d02c01520a604f026012008704000f806e008,8,0x21d24828b159449288c50a4a0e8ec2⟩,
⟨3738,0x4620f907883001740b705902a412c087,33,0xec223324a984ee88b8217e3a6871402cb23e2480c7a18f8c1f1e48c47cf0e2d2bec57307308f331db44914af50ea61c9449ac0ca86611b3052a4a540e7f⟩,
⟨1619,0x67441fc0fc07d03e41ee0ea07203801b40d806b03201800b704c024010e080,15,0x5a5050b96980ca65a745ec147028da3d40a5693012d345a5cb49168b⟩,
⟨3778,0x7f03f01c00c806002ec13005402000dc060005,8,0x220212d42788a1713bc285899a935e⟩,
⟨5806,0xdd583f81f80c002080f8070030,5,0x8002a4236386c916aa⟩,
⟨4066,0xdd503c41c00c806002ec1620ac0548260120005,15,0x152c60a84f11fc43088b4416a42d2c4cc4b4b96922d164cd49af0871⟩,
⟨3778,0x11883e41ee0f106403001760b705902a410e037,41,0x8e92d5c36487f108d51d842f60852087121243e308f886531c5a00447308f332bd43a98725126b032a19846cc14a929504cd49989174229e4544459115022744d7876d12452bec52e0a1f0e7f⟩,
⟨3738,0x23107c83c41800b705902a412c087,58,0x2a590f200a6024046a83cf182a13c43390a1824e63088b4416941a725a606388d472d3a51b47050f8f1c4a3b08b4d1697260252b44a21692217e22dcb45927522a04cc499a92a41d3438b400895f622744d787308f331db44914af50ea61c9449ac0ca86611b3052a4a540e7f⟩,
⟨3778,0x4620f107503a01700b705982b015208a,5,0x12311f3c3e3096d11f8⟩,
⟨1619,0x33a210107f03f01f40f907b83a81c80e006d03581900c005b8260120087,3,0x194ca1f0d98⟩,
⟨1619,0xce886d82020f907883a81c80e006b03201800bb05b82c41580a904c024010e016,21,0xa180ff2440445606532a4236386c916aa1fc4004492294a9295021c493a92312662454489d135e⟩,
⟨4066,0x24b07c83d81e40ee07503a01c80da06b03401920c605702b014c088,7,0x4840a07127127623d60b079449⟩,
⟨1619,0x8c41f20f106002dc152087,37,0x160f1eb03a9ca1f0fe20ca634d48ba133124e43e7896612d2246238287a18e8b1d1838842698e9a1d8439fc33081951d4c39287998e6124d638b400895f62bd449149af0eda⟩,
⟨1633,0x6b1c4960fa07c83dc1d40e807203681ac0c905b825c122087,11,0x377c9d8960f119a51b47a80ea712724c04a568e21⟩,
⟨3381,0x6c881c00c005d82c4152098040015006e005,26,0xa6e00f70a9654745d90c150c4e308c278867214305a20b4a169818e25a74998927525484a20b4b96922d164cd49af0871⟩,
⟨3658,0xf907b03d01e00e807203801b00d606483181800bb05b82c4152098048822010e037,59,0x2cb46520cbd168e20a8415957c1b1c5aa869316a41a6a366099d12f424f2464494d938826ec2ea47390f541eb0336c5ec0d1e2c2459b4b24946728165124b39164e2c6e598cb30966026303d3c00892451db44cc895212882662453c8a805980ac8454489d16922d164cd49af0871⟩,
⟨3738,0x1f20d906b03241800bb04c00dc02c005,30,0x22180df11aa19e0278968529c02860b4416aa2d285a90b4c1411276e4ec4606933122e816602b2113a24ea4a9094416972d245a2c99a935e⟩,
⟨1633,0x6d81f20f407803a01c80c906002ec16e0b1054825c122087,27,0x584878d16631c944c6074d08ac0cc20044999133122a222c88a8113a25b43b6892296972d245a2c99a935e09a638847460e86⟩,
⟨3658,0x1a9c08c03201800bb04c00dc02c005,19,0xd002c08d50cf013c450c168815825a508ba05980ac844e893a92a425105a2c99a935e⟩,
⟨3738,0x1babd3707f01f20e106a8300176098038810406e030,18,0x6c71337149c18e831386782d104cd48ba114f0b3015908a8913a26bc5484b5508d5⟩,
⟨3778,0x337424b08c02ec13004902080e002c005,8,0xb000d033c04f122e816602b2113a⟩,
⟨4066,0x7f01fa0fa07c83841aa0bc,2,0x99b9464⟩,
⟨3738,0xdd5eb243f80f907083541900c005d82600e206602080dc060005,15,0x32900c488111584293874d13322af85aa86c70fe222a2453c89d135e⟩,
⟨3738,0x6c8c3f80f907803841aa0c806002ec13006601b80c002c005,17,0x52901c4145c5610c2309e2285c50b0e9a2d303928a7016aa1a4c5a9099a935e⟩,
⟨3738,0x3f20f907803901c20d5064030017609801b80c002c005,40,0x149c3490313951f1b1a5aa833c14de29c02860b440e4a2d2834e4b4c0d472d3a3a687f10cdb28ce50849991174229e16602b21151227449d495212882d2e5a48b45933526bc5980b369661⟩,
⟨4338,0xd606a03201800bb04c00dc02c005,13,0x14e02d543928b5216982822504899896972d245a2c99a935e⟩,
⟨3738,0xf907b03d01e00e807203841aa0c806002ec17009801b80c002c005,3,0x4c6074d141b⟩,
⟨4353,0x6eaf593a6f0fe03e81e80ea06e032017808003881980c2030,11,0x4ce868c8819103a2bb86520acb10222b08abe16aa⟩,
⟨5811,0x1a6e0a003001760b105482000c2037,9,0x6720c4e286099a935e24ea4a909440871⟩,
⟨3381,0x7e01f20f607a03c01d00e406a832018c0c005d82c41520a604c00dc02c005,36,0x1a3c207ca248aee2cd82b2c408910115845acc63916981c9455f0a9094e019b65aa8a368d262d4834d4a0d0d9826304c74999114f22a244e89af0bd828423a684389245⟩,
⟨4353,0x1a6f0b803a81000710370140092030,3,0x2bb840f8811⟩,
⟨5814,0x6eac4420fa07a03c01c80bc05602040e2061,8,0x24fa4cf099f8d8e18f63660b24966d⟩,
⟨5814,0x1ac911083d01e00e407003201800bb05882a40dc037,19,0x44045658ac22d665ad8abe15212d543498b520c722d3a4cc8944114f22a244e89af0871⟩,
⟨3381,0x1b607c83d81e80f007403901900c606002ec16e0b1054826010e016,45,0xc7114863490b5206272a3e5aa833c14de29c02860b440e4a2d285a60b5b0d1e28925984b300d351d34508487908ac00224cc88ba05980ac849d495212881164454089d12da1db44914b4b96922d164cd49af0871⟩,
⟨1633,0x23107c83a01800bb05b82a412e087,55,0x5380b5504431a6e14a028e00df19fc19e061184f12d0a343c50c168815825a50b4c0d472d3a51c0a369301295a34d43309202207638286fe8f431d0c3a3071084d3002257d8af515f01db4194c99911740b30159089d127525484a20b4d16972d245a2c99a935e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3381,0xdd5ec8b4dc23107c83a01800bb05b82a4110087,51,0x5acc6388a4f1fc433dcb3616ae28e03a784388e0a1bfa3d0caf506532664453c8a8969a2602343c46a941111644cc469c0d472d2e5a48b459335295a5484b5508e91b244c1085f8a1824ea4a9094408b70cc257d8922915022744d7896d0eda⟩,
⟨3381,0x6eaf645a6e11883e41d00c005d82dc152087,26,0x488528079e13c45608e1d1c44389469a94e02d540044b4b96922d164cd49398a1824ea4a909440c232d104d78b4c169d⟩,
⟨3658,0x4620f007403941800bb05c02dc152087,10,0x81d8e1d1f1838288f88e2d2bd457c09521288⟩,
⟨3381,0x1a6e11883e41d00c005d82dc152087,25,0x169b19fc34d4687946d295a4cc8a380e4a0ca64c0485f8661248a454089d15f61db44b68b4d16972d245a2c99a935e⟩,
⟨1633,0x11883e41d00c005d82dc152087,19,0x5a5069a96982d3a51b47251301295a42fc33095f6248a3b68329933225b4454089d135e⟩,
⟨3381,0xd3783a81cc0e4,5,0x169d28dc5a60b4a9694⟩,
⟨3658,0xdd586d81f40f907a03c81e00ea074830017c0bc05b82c81580a90530258082030,16,0x24fa4cf099f96ae11d2364898208d5217c42fc45b924524c45920b361268⟩,
⟨2104,0x36441b607c83c01d20c005d82dc152087,48,0xa383b082788e8609a6392841c0cf7158234e0b4c0d4729605a7400889a4229e454492a94241164454089d12da1db449149989688143049d4952128829c05aa8b4d8cfe1a1e34d4931126424da5a6899916972d245a2c99a935e⟩,
⟨1633,0x8c41f20c005d82dc152087,43,0x3b085608e8609a62354b4c10bf115852c8a56926910705380b55169b19fc343c50c16881a6a49b492a926224c81984b4d16972d245a2c93a915025b44cd494412a426640044afb124522744d7876d0653⟩,
⟨2104,0x66e8496098048010404201c,8,0x79e0fa027984d50a14159089d1685⟩,
⟨2226,0x35edac70798164092019,5,0xbb80a481494a10942f⟩,
⟨3658,0x33a024b08c03cc19004101c006402c005,7,0x2b0402c04890068142cb4c14b2⟩,
⟨3738,0x23107c83841b40ba04d826412c088,5,0xf26224e43bcae315cc⟩,
⟨3742,0xd9169b81d60c806002600d0005,16,0x17e605ac29404f52d2e3098b420a1815825a48a4c949b29384d78b4c169d⟩,
⟨4286,0x1baad916bd358e0ea07482a40f006a,4,0x19f4351ca57969a⟩,
⟨172,0x69b33a023108c83c81e00ea07483981c80c005c02a414c08703c0124040019,29,0xf3a1c3a0f341e792030158149867d086a1a8233d8a378e2d002257a86779472289430989af16822d083444a6d16aa29c054c0a6814dd⟩,
⟨172,0x6c8b4d99d011884641e00ea07483981c80c005c02a414c08703c0124040019,33,0xe1d1bb60f341e78b7218de10c45640acb009a33dc29311d7296c351005610be2d525aa8a6d14e01c5a56ec67796822d083054613144a26bc344402c0011⟩,
⟨172,0xdd56c8b4d823107c83a81d20c005b82a4130087,36,0x177450bca10946f19fc49b4292053e007c287c056005815865a5c85f0e2d002235c89228eda0ca6499093112551a223054613144a26bc143828e04f52d085a2c5090661⟩,
⟨235,0x1b22ce8092c36c11807983201700b70530104032005,14,0x758ac30b4c5a5c2598e4a29604b80a569684182a3098a25051c⟩,
⟨3658,0x1a6c11885001d40c005f82e816e0a904380e004001e,18,0x1e78e69082c3e78316119913ba38b4af509a72d045a102fa85d20b4c5a2c9af0a12⟩,
⟨3658,0xd3608c43f014007c83d81d40d806002dc15208701c008003c017,15,0x19186cc04c8218222e472505d20b4c57d89af0eda2d16284833084d3⟩,
⟨3658,0xd3608c43f014008c03e41ec0ea07083601800b7054821c032008,25,0x9c00c8c51946cc131c25c222e411884b309623928afb15fc248a15909af0eda09a608b428e0a120cc2143806d8011⟩,
⟨4286,0x1bd7d3606a01f20f707903c01800b7054821c08203e01e00e0040014,33,0xcf71a7039b02341203287404c079d0f430f72387473483cf1b30105843508710c8c18b000892451db45270688944a134e5a34b3e935e2d045a10b459521⟩,
⟨4338,0xd9169b035014008c04401f20f707903c01900c005b82a413a098043810407a01f,51,0x4a388c50d8e19ea34942188ac3181c5a5c9218b2f17262f805f10d9800e400b801f03ea00d41058029853e181a0f3c0b80e690f721f644db87c50022491468889a72d1a59f4b410c15184c143828e04f52d08509097e149c26025128b45935e⟩,
⟨235,0x1bd7d9169b04620f907b83201800b7054826010e01f,38,0x70003cd0158014c1658d920462183085f10f22276186c71695cc2bd4159089d06532938512806d850e0a38534ca9080eb29c013d4b420a120cc25a2c76d135e248a57d80089304⟩,
⟨172,0x6c8b4d82310a003f81f20c005b82a413009604380fc078009,26,0x4e88645116e36488fc00ac1e743d0c1e68053059638b400895f62bd449149af0eda29382848330850e09ea5a10b4589dd⟩,
⟨172,0x37afb22d3608c41fc0f906002dc15209804380fc07801e,36,0x1e741c9070e80e92994535c8fc01b2116e132001f022d01583a202d305f5002857d8af50797248a4d7876d00db0022143828e04f52d085a2c509066129a65380a9089dd⟩,
⟨172,0xdebec8b4d823107c83dc1800b7054826010e03c,29,0x3cd0dea014c92a85fa046203ac05610be1c5a57a83cb85640ca65270b3e935e01b60044287051c09ea5a10b458a120cc25380a569304⟩,
⟨172,0x6f5f645a6c11883e41ee0c005b82a4130087,17,0xdfd24aa389407591ef0b4c1ee42e907c5015857a8b458a120cc25a34b3e935e⟩,
⟨235,0x6f5f4d823107c83d81800b7054826010e03d,59,0x4fb458793f626a23170b2009c02cc822e472504d30a4401c81168b93181a2334035005302e0059427a95f62bf844e876d149c29c012044b60d9807d454845d4808106e616983ec94d30cee45ac2dd85d2002210581e78e690f721f14b46967d2bd45a08b420a120cc2269cb45935e⟩,
⟨235,0x37afa6c11883e41ec0c005b82a410e03d,33,0x140f28d64b808491439223e448493112641e3a37f48530e861c4403ac8f785bb0f7217483e289bf2b8c57a8922949c14241984b42144a2d165a34b3e935e⟩,
⟨1619,0x6bc81ac0d4,3,0x2f285e48be2⟩,
⟨1633,0x34d811906000f007002f0100044018008,5,0x2172a3e5340a6f14dd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3658,0x34d80c0048017003c019,19,0x3a4a8f94d0298e53aca7514e70140169800983f4079e5a08b42097b134e4cd49af168b⟩,
⟨4286,0xd36030007801f00c8044018008,11,0x1a811903f4082c25ec99a89a726bc5a2c06d8013⟩,
⟨4338,0x1a6c08803201800a904801640780320178064018008,65,0x1952482518c67a8d6a1b22086c07e09c90d7a2b002f301b22d4235046a68d3d1a783510aac94d42a1c565cb5505220612546ca90838707100e105c88217041e086001e949c1a2236e400a041601b600f82a780340cc2004c1fa051c12f6269c99a8c0d0a7c512861305a626bc2f2c72510be079e5a08b42168b⟩,
⟨4338,0xd36030015c090044809403200c,39,0x1ebc31601b22a3e5350a6894cd21e442f87128034007c0b4c3980661025e1ac835a02f81b72005000982cb07e810581e796822d08153c28e097b134e4cd4b4587e30fa449d4b3e935e⟩,
⟨1633,0x1a6c06002b812002400f0064018008,34,0xa6a01b2299a1ebc10b862c06102f2c01a003e018819842e90e4a0b4c00501fa0416079e5a08b42054f01b6004c28e097b134e4cd4b4587e30fa449d4b3e935e⟩,
⟨1967,0x1baada7ec87535a6c10a04982300f206002a411207a03300f806c02f012006402200e,37,0x7f019ee2dcc73f9241162435a803f00fc06c62b0c0db8e250f2e52706888db90028036cb548c0d018814702a78013119a23306cc063e2a3e10581fa097b134e4cd49af168b⟩,
⟨21,0x69b01800ae048022403200c,60,0x14862ab85598c0914f602e039807af1a9a34f466c8cc01a885a5c5d60bb4177a2a1460a863e011a00f806216a42a3e553cab314dc2a0653ecb5514d1299e5334a69801506e617e8035066121e40b2c613144a07e810581e796822d08153c06d80130a3825ec4d393352d161f8cb3e935e⟩,
⟨435,0x34d8118088830015a09d044815009802f012007c032011,62,0xb36966126764c64a5c92ed1ad4302467780b80e604a388bf07af165e5a5c6cc0d8d1a90353469e8cd91a8806ccb5089b72a3e540c5d614d429f65aa811914d1299e5334a698014082c036c8b885fa06e600d060680c4119802345da003e0596004c2a7851c2d080fd04bd89a7266a30989af168b⟩,
⟨1633,0x4280c003f01f00e006002c810407c0300148080022005,7,0x302462400b80c7c5688a82951f⟩,
⟨568,0x1b4fd90e9b01e40d8068033c1800ad04e82040fc07903801800900290120064022008,33,0x13fb2cae4f00b1f963c18b84a549fc93f6158033d46c896aa14b408e06cc113a07e8105806d80132d5033f868885221b7225ec4d3933526bc5a2ca4e0d72⟩,
⟨1633,0x69b040a11806002b413a054028813005e02400f8064022008,76,0x2cae4fecb1f8cef18b84a549fc80b827ec518867a95031b223634b55151d2a420fa811c0aae2aa219840db89c906c014885bc84372d504fb45b989b719fc10c821e0b1208ae353469e8d3c1a7633646a20bac2b2e53eca4e0d111b72005089d041601b617e81b98c0d018812e401a0564119a02345da003e0026153c28e168407e825ec4d39335184c4d78b458ba9⟩,
⟨1967,0x56010206902c81580a8051,4,0x155c2b286048b93⟩,
⟨4338,0xdd56c874d810007903601800b705481e00e4070,7,0x349473f92411a6e35a8a4e0db9⟩,
⟨172,0x6f5f6fdb21d3604001e40f006c030016e0a904c01e00e003d,8,0x15803ac9208d2719e652706888db9⟩,
⟨235,0xd36099840811006002dc15c09d04601e00b205602a0144098044012007c032011,65,0x14690f6c3f5094a922f01584620b5716aa21e434e066d94ae193c2c3c5d80d930d3c2dcc69e8c480f6802882190431155c3f14688854f0fa445c45da0c262ad456786cc09bc136e18b028e0522172636e4606949c23de1cc005c07af0c7c546c20b03f40bf41f8caa6897b134e4cd4b4580132a0249d4b3e935e⟩,
⟨235,0x34d811806002b813a08c0448150098044012007c032011,69,0x12051d02579c7e907b61fa84a549178d8e1a4c5a904018bb2165a5a5c5618a4d0a5603ac8f78e25248c1cc005c07af0a4426dc5c98d980c5818f8aa6950129ce546c330802e03662ecca4e0fc51c4238906dc8c26082c1f488b892750bf41f8cb3e803e05960fd060680c40a3825ec4d393350a9e4d7846688cc011a004cb42168b⟩,
⟨435,0x1a6c07903c41d80bc05682a414c08c,9,0x120424ca579c7e90fd4245e47bc923149c⟩,
⟨1633,0x2000fd07883a01b80d005e02c015a08c,8,0x26764808b368fd72caa596495d9295⟩,
⟨5534,0x7c437c1b607903c41d40e406d03501920c606002e816e0ae053027812c036,8,0x231a483045c92fb28ce502cb2b1654⟩,
⟨5811,0x1a6c11286f836c0f207883bc1c80d4060022407a036,14,0x4e008b929064beca34940d293838847120db928944d78b4588cc⟩,
⟨5534,0xd3608c42000fd07903c41d00e407083701b00d406803001780ae0540278130090044818007a036,30,0x4e008b728b24c90970944e267631b0b37163e2d664a3cacf0f622b5257f0afb149c1c4238907140db9266a5128b4588cc252a49d4b3e935e⟩,
⟨5811,0xdd5e9b023010007883401800ae04802240e0019,82,0x9b70ac326fe2cb4591169d27a035ac9fb942c251e5040a3616652cb25880b0d16142c1056786628ab219de02e0081873003664a546888e241c5051288b5917124ea2f605ea8ab70a48233029915072d5446206c709b708ae2f3820b03f401b617e83f1967d011a148829880eb0b4c01c803d83452d020d486dc8c0d018814704bd89a7266a153c9af149c0b7601c000a8013079e5a08b42168b⟩,
⟨172,0x6f5f6fda6c08003c81e00c005b82a4112078038016407a019,10,0x29f00ac1c4a36e4613144a26bc5a2c2a78c0d⟩,
⟨5814,0x23008003c81e00ea07403901c20dc06d03601a80d006302b814c060,10,0xa361212253650ac9f9142a18d85040b299641⟩,
⟨5815,0x34d810007e83c81e00e607203841b40d405b81e00e4070,12,0x25d252e49768d33281c598067b146a28ce51c8a4e0d11⟩,
⟨5816,0xdf06d81dc0e807383841b00d706002e816e0ae04f022410e036,9,0x142a2192463471488b925f638847120e28⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5816,0x69b037c1b607903c01dc0e807383841b00d406002b813c08903c01c00ac036,18,0x6799301182848405f1140e2d7052706888e241c5036e4613133528944d78b4588cc⟩,
⟨172,0x6eaf4d811808003401800ae04802240e0019,76,0x27da4fe0598918d11725210b5c16b72bf857d8b5b0cc5156433bc05c01030e6002b0b5991882a0e3638b550d111c423890714144a22d600f816588cd17b014882988db9293834e055b8524181a23302990bd5136e115c5e700eb0b7601c803d83520188153c20b03f40a38036c1a296810bf41f8cb3e808d0b4c01c000a83cf2d04004cb42097b134e4cd49af168b⟩,
⟨5811,0x3755b7cd3604001e40f007083501800ae04f02240f007002c815806c019,30,0xa15118d221622e4afe15f625f84bac5f113ca25da305029f0d6c19ec349467c949c1a2238847120e281b72309899a944a26bc5a2c60688cc⟩,
⟨5814,0x4cc24b07f83c41d00e106c034015a09d04081f00f0070030016809803a,15,0x5900b2c0c5c251e4fd89fc93ed16242600ac5959f1890364c89d0d98⟩,
⟨5815,0xdd569b04961e107b83c81d00d4068031816e07802c8158098019,19,0x4db89bc0b2f0a7c51a45ee0d6a25f64bf0b08940b2c7c58f0a4e0d11184c5128b458c0d⟩,
⟨5814,0x6eab69da6c11883c41d00d4068030015a09d04482040f007003001640ac04c02400f406c019,45,0x130a25da51c05618d6a29085a5c60a1664251e2f805f1140f2cae50aca0a0c5c2d6e22e44e016b61c423890714113a119a14886dc949c156e303446609b712f6269c99a8d98182a5a90a250c2626bc5a2cafb15fc⟩,
⟨4338,0x1baad3604001e40c005b82a411207803901c00b2019,9,0x53e21e438946dc8c2628944d78b458c0d⟩,
⟨5815,0xdd504001e40f107503681a80c805b82a012008903c01680b2019,13,0x143225f85220b32140b1ad456a4ad415a40a7c3d882a78c0d⟩,
⟨4843,0x11804001f20f207403681b00b7,2,0x97692eb⟩,
⟨5816,0x6eab69db21d3603c41a80d0064830015a09d04482040f007003001640ac04c02400f406c019,11,0x4bacb5b0d6a278c51289af168b156e30344660d98⟩,
⟨5814,0xdd56d3b4d80f107403501a00cd06002b413a08c04482040f007003001640ac04c02400f406c019,24,0x27a24f409478c5c16445964b2096202c345ad889d144a1b3045f42910db912f6269c99a935e2d163034a4e128d⟩,
⟨172,0x34d8118068030015c09004482040e0019,66,0xb0d8b1c27803decb5b128d22fa2cbcb4d16b82d6e43c8b598cfe1a6e02b06888c26289449d48b5803e05962f605ea85220a6236e4a4e0ab70a483034466053208ae2f3807585bb00e401ec1a900c40a9e10581fa051c01b60d14b4085fa0fc659f404685a600e000541e7968200265a104bd89a7266a4d78b458d98⟩,
⟨3963,0x1a6c08c030015c09004482040a2019,76,0x22164bf09f9141116e05a5c67d0d6a158614f8712873001705a74a8216a42b1a18c44c0043d08702e8c21e0a4f01582ea46888e211c503098a2508cd17b02f5429105311b72527055b8524181a233029909b708ae2f3807585bb00e401ec1a900c40a9e10581fa051c01b60d14b4085fa0fc659f404685a600e000541e7968200265a104bd89a7266a4d78b458d98⟩,
⟨5817,0x99849620504081f00e205e02d01580a004c024010407c03a01800bc01c006,14,0x36f01bf06c00da03f80b731624260052795412a4e562857e9534⟩,
⟨172,0xd3604601800ae0480224102019,67,0x5adc9d696b321e402b0b5c8d372d545334a69803d1ef6366000a0c26289445ac1b9803e097200d01658564119a2f605ea85220a6236e4a4e0ab70a4830344660532136e115c5e700eb0b7601c803d83520188153c20b03f40a38036c1a296810bf41f8cb3e808d0b4c01c000a83cf2d04004cb42097b134e4cd49af168b⟩,
⟨3963,0x1a6c08c04001800ae04802240e0019,91,0x3170a1514102c823644acf09ca198a462044986d3156433bc6c68103027602e05ee87302d6643c868896852d0c44e8a25116b22e249d401f04b9006815905ec05220a6236e4a4e09b708ae2f3806d85fa2b2e55f4a8d95032a3a34dcb551521156e149060688cc011a14c8062051c0a9e2f5407585bb00e401ec1a2968106a42ea401714d02a3c0fa805607e32cfa16980380015002610581fa03cf2d045a104bd89a7266a4d78b4582cb⟩,
⟨5534,0xdeb69b02fc17609404041c20c0054024010007c03c01c80bc05601f00d805e019,23,0x36444e5146611261b4c6c6810302762f7439800132d0a5a1820b03cf2d045a104bd9335134e4d78b45854f⟩,
⟨3963,0xd3604601800ae04802240e0019,66,0xa308d6a1a4a14f8712959e1ef63098a25003e097200d016585640a4414c46dc949c136e115c5e7041607e8036c2fd15972afa546ca81951d1a6e5aa8a9083ea01581f8cb3e8ab70a483034466008d0a64031028e097b134e4cd42a78bd501d616989af05bb00e001c803d8013068a5a041a90015079e5a08b42168b⟩,
⟨172,0x69b02300c00570240112019,58,0x44986dd13940d803fa898008783dec01714d02b1455f4acb951e2a360fa805609b708ae2f3829900eb119a12e40468034007c03101658564184c0fd020b054f01b614701a903452d0201ec03905bb0bf425ec4d3933506e61698038001500261f8cb3e935e079e5a08b42168b⟩,
⟨235,0x3755a6c108882440a0c004482040f8074038814408803e017809002200e,28,0x1a9a327456003671c4a2334398043c0d3e02e04c00ba5174610c4527949c1a22004c6dc8c26082c25ec99a89a726bc5a2cac51504⟩,
⟨1002,0x3755a6c0af044019007e03981800be05a018008003e011,7,0x2885600b5a1a9a2fb0a4e0013⟩,
⟨1002,0x6eab4d821810286002f0150088032010207e03e01d00e005f02e01680a204c02200e006e030010007c032011,15,0x2bbc4ad8aa8122418385d604710a780fa86240d1101b6004caac8b99⟩,
⟨3963,0x86040a07403901700b40560248110032014,3,0x11c45d60526⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1002,0x34d811906002b411808903801300880370178070032011,69,0x122f0cc246209358cf726ce35a86268d4d1a963dec55406130c2229506c983ea1c4a16cc3980b9902020d64a4e0db9184c036c8b885bb2d080dcca6f94ee29b45550a6d95042a96561cad10d9805aa344417c16a92d485aa8a700ba9005c5340a6e8013059626f04db862c2a3e53782fd05a60a380fd020b097b134e4cd49af168b⟩,
⟨5534,0x26612585f80fe07302600f805e01f,7,0x27243f8861116e62c4869e8d3c⟩,
⟨3963,0xd36030015c09004481fc0ac019,82,0x59796b62d3433bcb5c00b82d6e33f839816b31a6e43c82910ab7181a11c45ec0f7b175852706dc944a01b645ac2dd94df2a0836605d488cc14a816cc5230c262aa8567846683ea01d626dc4de062c2a3e537801714d005965aa8a7002d50a38105868882f807e85374a6d8373068a5a0403d835224ea565ca6d00ac0bf425ec4d393350b4c01c00390015079e5a08b42168b00261f8cb3e935e⟩,
⟨3963,0x69b01800ae04802240fe019,24,0x6b012c83098f7b07e817e84bd89a7266a0dcc2d30070002a004c3f1967d26bc0f3cb4116842d1653b8a6d00ac⟩,
⟨4338,0x86040a07903a01c80b805a02b0110032014,3,0x11c45d6053c⟩,
⟨21,0x34d80c00570240112019,86,0x6a013b2276008e056001b7189a35346a58cd91a8843c8259035806c031202d98b7616f210dc9f68b7308642c484c00f7b119a0fa807589b713782ea460a862c005c5a90ad1151f29a05550ac514ee29f65aa816a94df29bc5374a6d94da29c002b01b985fa0b4c16ec039007b00e00d141a900150fc649d4a4e0d1105f00050b4082cb2cfa3098a2503f4082c0f3cb41168401b6004c28e097b134e4cd49af168b⟩,
⟨172,0x69b040a14006002400ac05401e0078032017,26,0x6814ce1a7606c80748bac29a8531c00a167d184c036c00985a60c5814701fa0416079e5a08b42097b134e4cd49af168b⟩,
⟨21,0x1a6c0600240112019,44,0x155029e053f8ba5043000f418a80162a9053340560bfd097a0c205e58034007c39282d3003b217c01c408401300fb21ea83fb00150a38036c2a78013059659f41fa0416079e5a08b42097b266a269c9af168b⟩,
⟨59,0xd3765dc1b00a004d0230038018,14,0x7e58f831f88442085311762d0813cc2dc968226bc44e8b429688⟩,
⟨172,0x8b01e60bc05c02b0150094,3,0x47b0849947b⟩,
⟨233,0x1e606b,3,0x1050a489494⟩,
⟨235,0x36f80f3,4,0x19fc525007494b6⟩,
⟨568,0x6d4364607903b01d00e2041,4,0x14965624b5516a4⟩,
⟨725,0x1a6c06082e8162028,4,0x24e048c09170730⟩,
⟨760,0xef073830415e0a90528280110040,10,0x7a195e72bfe2804a3f921e254c48c08fd9244⟩,
⟨1002,0x6eac2020c103c816c076037,9,0x136d1b1c364846c08d92d5423784c60d98⟩,
⟨1044,0x1baa08083c81d40c103c01c00d4060,7,0x4d8862696a419ee3534b548c46⟩,
⟨2009,0x1b23d6384041c00c10380164076037,26,0x5d50bfc17c62f2c4e609af1256266c6a90d9211b436386b5936a26d24da0693159d2b2c5aa8b5416a42d4623784c60d98⟩,
⟨2266,0x33fe0c105f82dc07402e,4,0xfc2261c97792a0⟩,
⟨2635,0x19bb07f830417e02d,7,0x5a1c3f089870f761f10952932b⟩,
⟨3142,0xd36030417a0ae,3,0x49c09951289⟩,
⟨3963,0x69b02800c003c81c4082020,6,0x31c086a26bc5a2c4b70a4d⟩,
⟨4286,0x19d10fc03a01b00b804081c40d6041,13,0x13171b243298b4c16962d28343c66a0cbc1a18293c5268d98⟩,
⟨5811,0xdd587f81d60d706082040f2041,8,0x268e4bd46c912e81ae229506cc0a6c⟩,
⟨5814,0xe706c03501920c1054826410e041,14,0x73a8a5d215a3cec7a18e181c2e493c76d948528e852087b81108⟩,
⟨5815,0x5b81d00d404101b80c005c0290130080032005,15,0xb7c3e2898c08ba131811694de2a0a5408130805701b604bc0328761⟩,
⟨5816,0xdd583e81ec0f407603041640a604b02040f2041,15,0x42fcafb1671267e4bd49a08d921b1c4bb09740d7114a629506cc0a6c⟩,
⟨5817,0xd9189984960fe07e03e01e00eb06402a00b0030,20,0xe4c2b083b10ad012b85ab46a915891a5633a46c70d922d5435ac69316a425284ab0a4a8c96⟩,
⟨5818,0x26612583e01d60c8038816009204601c00c0052024,8,0x2a62541414c826e15a033a4a4a82c3⟩,
⟨5819,0xd3784001f00f407583201820be05e02e016e0a804a0160082037,27,0x25049a6908f2ce447b4b37166c2ce24d986c70d9214a629504678d6b2b125a74b55169815845a58b4a129428f0524ca4a88d5⟩,
⟨5819,0x12503ac1c20d906a83201620a8,30,0x33c819c0416004814e968109ea5a08b42077929321cac17c96bb25d023345310a6314c831d8969935e14363f0464b0c0d283842c888f141b⟩,
⟨5820,0x69b84960f807583641900b105402600a8037,41,0x26e19d254106930baf1764119c83984b5143015c41e7822f0a1616ec06200db025e03cc0ce02b9002413d4b408c262d081de43ac927329321cac94a12ac1f82526cb4b9692293821c46068564⟩,
⟨5820,0x4960f807583641900b105402600a8037,26,0x710012096a5a045d984f52d043098b4207290e8023586b5950729c05a74b55169815845a58b4a16bc1a183f044388c0d⟩,
⟨5821,0x34de26612583e01d60c805882a0130058,34,0x56800631a4c41cc0090ad72d0225e827a9682143e269c61316840e541ca43a00af01ad6541ca70169d2d545a6056116962d2834309990fc1292a21c41768564⟩,
⟨5822,0x1b7ed9183e01e003801800a4048008,6,0x13715070f2a5aa86b596a4⟩,
⟨5818,0x3ac1c20d906a83201620a8,56,0x2a0e09b8b5507691a485ae856084cd2d302ec8b4e96be1a70119c8398a180ae20f3c117850b0b76031006d812f01e6067015c8512002413d4b408c262d081de493994990e565af446696bc0ac85aec686129425583f04a4a149b2d2e5a48a4e0871181a2f6088f141b⟩,
⟨5819,0x6eab645a6e12583e01d60c805882600b0028,28,0x770031074f0bf315f21474b530d3429565250b52949d09ea5a10a4c80122d0249cc94a12ac1f82351cb4b969215825a60b4e949c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5820,0x6c8b4dc24b07c03ac1900b104c016005001d,28,0x119a03d803683d700e00ee050c0a1f29c0534cb5516bb15825a60b4e94952938526c43884f52d085264009168124e64a509560fc1⟩,
⟨5820,0x1a6e12583e01d60d906402c4152098,31,0x18ec2e9050b1a4c27d039183b8079e0310a9094e00a3a5aa86b596a42d7816ec0ce001209ea5a04b42149624e6526494a12ac1f8221c46068797⟩,
⟨5823,0x35939d012585202300eb06002c413006802c0150092028010806402e005,20,0x15a034980c088cd0e46133425a83cf12f42eccb4103dc143e269c613168426643f04a4a969d⟩,
⟨5824,0x69bc4960eb05882a40f20580248104042019,22,0x56808cd05a823f45268d2620d214286861495293021c417685641a743514b4e96982d285624b551696⟩,
⟨5823,0x359224b0a404601d60c005882600d005802a0124080028010806402e005,2,0x50a96bf⟩,
⟨5825,0x69bc4cc24b07582400e206802c0124032005,10,0x318c2515a02b5ca4a949805da1590b4c1694⟩,
⟨5826,0x69bc49610007a03ac1620a904c01e40b00540248064028005,40,0x141c4bd46c70d921a54247046792e8119a5b04693123a20ce4910b5f96c00d2408bc28e80fc053e51e0a411492292a1e5c17685641a743514b4e96982d285380a9995892d545a585780d0c⟩,
⟨2082,0x1a6f03881a80d005a02c0124022005,2,0x2188822⟩,
⟨5827,0x69bf2ec0c105882a40d406802d0160092005,8,0x104434981e7923a20ce5a74b4c1694⟩,
⟨5828,0x92c1d60e106c8354162005,56,0x12864ba0466934b289a2b5cb3911b020d259b06c90d26289c29505268d8e129e28b84b70a152d865a1027304f309ea13c0b6100df03385248a4994952d0a52606068bd82838506869d0d452b125aa8b4b0ae915e035acb4e8d0c2d305a5056116bc2d74506c88f13b0⟩,
⟨5828,0x4960eb07083641aa0b1,44,0x2474349850a8d2a145c253c6c7051d2d08513861284f32d0459c0b408da200240044b620ae915e035acac4969d1a745aa8b4c0ac21a8a5a58b4a16bc1a183f04a4914952d0a5260606941a223c506cb5d13b0⟩,
⟨5829,0x69bc1f00f00758160082037,11,0x23f46930d6b2b125a7469d16aa2d303514b4b1694⟩,
⟨5818,0xeb07083641aa0b1,23,0x48b4081702d045a10a4c96c518da233491d106718ec4d7850d96c42d744ec0a0d911e1f823258606941d⟩,
⟨5828,0x4940eb06c83541620a9,30,0x6b588fd223e34980b808cd2474419ca2f935e14363034a3014e02b125aa8b520c712d2e5a48a4e00122d025a08b42149918e05ae864b0fc1⟩,
⟨5830,0x1b23d37092c1d60c105882a40b001d,26,0x21e88cd0a08145c1eb80c409ea02f469303b82474419c536149510e2534ca7016aa2d480048b4096822d0852647e08797⟩,
⟨279,0x36fba9ccd105002300eb06c8354180098038815c082030,17,0xd69276218ec5608679022e5250b4b9692293817482dd819c00245a04b410fc1⟩,
⟨279,0xda96c8f5399a207583641aa0c0038815c082030,18,0x5f50cc717e428a05268ce91ad6444c88f81171a183034b5194e02a425624b5516a4⟩,
⟨199,0xeb06c83541620a9,56,0x2cb0587c9fd80c7175202ac1100a6b00aa0f880380aaf22260f3c0b8123b20d2349808b8a182d8c2ea861316c42924524c9ea949b10e230345ec141d270e5180b4c0c7229a65380a7696aa2d4831c4b4b9692293816ec0ce00122d025a087e09684293231c0b5d0c96⟩,
⟨279,0x7583801b40d902d0104060029,25,0x11d0cf22abc0a28761181a34e0626149429c05aa8b520c712d2e5a48a4e019c00245a04b411684293231c064b0fc1⟩,
⟨5828,0x36a5b23ce8092c1d609802c00c0052014,21,0xa8919540070137034a02060ae428904f528f05208a7015072d545a9009780122d025a08b420fc1⟩,
⟨5831,0x92c1d60e006c8354060029,34,0x13707620edc0b0c6b58aaf223e5b106130c0d283a518069c0c4c2928541cb5516a418e25a5cb49149c01b816ec0ce012f00245a04b411684293231c064b0fc1⟩,
⟨199,0x7583641aa0b1,34,0x27a911302042b0497408cd028a517c50d96c70e56031c00916812d045a10b551698293234e0b520c7218e0313063896ba1f82525064b16972d2452704388c0d⟩,
⟨5818,0x4940eb0700364150030,46,0x663845a0d941e4c09d0d6b2236037027a8ac10b7604080a2812f03380048b4096822d085aa8b4c072b293234e0b520c7218e0313063894601a183f04a3c148229285a5cb49149c181a4d7897408d5119a31d864b0a1b⟩,
⟨5831,0xd91e9b84940f80758364150030,35,0x331c22d06ca0f2604e869d04670ba403702dd812f03380048b4096822d081caca4c8d0c1f8251e0a4116972d2452709af12e811aa233463b0c96143635acb5516a4⟩,
⟨5831,0x1b2312504001d60d905f02a0132030,34,0xb39134b2cd85110a270d922884363852a00cd145c233cb4c0af015845a50b6395892d5435acb520d0c2924524ca4a8c0d11aa233463b0c961436449c88d16ba⟩,
⟨5831,0x4940eb06c82c4150099,37,0xd692d4c09bc0a205cb0b7604bc0ce00122d025a0815096840e56526417c8ac12d285a60b4e96c72234449c7e094942d2e5a48a4e12d314c8286c9af08cd18ec3258b5d0871⟩,
⟨5832,0x364424a07583641620a8,35,0x8e808d05d20b9619e42dd80db025e0670009029d2d0213d4b4116840e56526417c96942d30351cb4e8d0c1f825a5cb49149c10e2303446a88cd18ec325850d96c7⟩,
⟨5833,0x1bd7d3703ac16e0a804c016006e030,9,0x1202045a0427a96822d081caca4c8fc1⟩,
⟨5834,0x69bf34411807583841b20c10588260082037,14,0x9dc0ac22d8a03d8839867902e00670009168109ea5a087e08c0d⟩,
⟨5835,0x3647a6f12503ac1c20d904c00c0052005,28,0x198e11680a807931ad64ee056100df025e05140ce0d0c28f05208b42949826bc4ba046a88cd18ec325850d96aa2d485a5469d0d45⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5836,0x25011c08c010406e0300148074032004,5,0x3f00ba827d8476⟩,
⟨5837,0x67441d600b,6,0x3d4098705e00bb81789332⟩,
⟨5831,0x24a07583641620a8,35,0x11f4130822f03e207f814e80002d9a13ccb4080122d961ca4b4216ca2d92541ca7016aa2d485b20b6396ba11aa4ba04668c7626bc286c7e08c962d0a52604388c0d⟩,
⟨5832,0xd37892c1c20da06c81a8060029,11,0x1d005610d6b276a50d0b4e96982d28541cb551696⟩,
⟨5834,0xda969bc4960eb06c81e4060029,18,0x27382b915840a083a007930ec43430a3c148229303258b4e96982d28541cb551696⟩,
⟨5832,0x33a224b0758364150030,31,0xa0815c85120f1813c89dc11271ad25b28b6416a32a0e5a74b55169818e05a58b4a072924de5a30686129425584cc8a4a1498192c5a5cb49149c⟩,
⟨5821,0x1a6f07583641620a8,39,0x15c823900f6119a05e45eb0ac21ad613d4b5e94e017904ed4a1a00cd2d3a5aa8b4c0c702d2c5a5064b0c0d018e159060b0c26289403702dd819c00245a04b4116842d905b1c4388fc1⟩,
⟨5834,0x36479d012583ac0b003801800a403a019,20,0x8ce34e82b896c401e6153cb4b96922938159006e012f00245a04b4116841f825380b5516a4⟩,
⟨5835,0x3ac1b40d906402640b4048,6,0x669698155e2b04a4e0c96⟩,
⟨5838,0x12807582a00f204901800a404800a,4,0x4dc2bdc1508762⟩,
⟨2735,0x3ac1b40d904c81800b4048,3,0x4468b658aaf⟩,
⟨5839,0xd91892c1d60d905401e4060029,23,0x2abcb6704f52d941d8864b0c0d05da1590a250c260b76067009780122d025a08b4216c81f82541cb5516a4⟩,
⟨5840,0x3e41d60da06c835013205a,10,0x5e50bc717c0303c8909127192c5a5cb49149c⟩,
⟨5834,0xd91892c1d60d906a02a0060029,22,0xb65051209ea5b406b496cf2d465250b4b969229383034a250c260b76067000916812d043f04b4216c8⟩,
⟨5821,0x7583641620a8,47,0x5b38a81001d002e0d280bc82b90a242b045e38779284e2fbc27a9698182a31a8a08912318e25a74b65012f0e565af406e05bb03380048b409682184c5128b4216c805da1590b638d0c1f823258b4b9692293821c460680c7⟩,
⟨5831,0x1a6ece8092c1d60da06c82c4130079,33,0xd260e4618ec2e901700a165484a700a182d545b18b520c6a2d785258a4d8c962d2e5a48a4e0871181a1e5cb5e8d7209ea16ec0ce00122d025a087e09684⟩,
⟨5831,0x1af6ce8092c1d60da06c82c4130079,30,0x2b9047201f82f580bc8ac229c02f209da96aa2d3031c0b4b16942d8e16ec06f819c00245a0427a96822d083f0464b1685293030340638564⟩,
⟨5825,0x67444960f607583781b20b103c8154092019,44,0x225b046d18d262cee48e88339455142a3648b600d5809a408bc11e095c0a660a7c23c051d1f82524ca4a8c0d2d7a0bb42b2169d29c05624b55169617ac2ba45780d0c18e03258b4c169424de4cc894a12ac⟩,
⟨5825,0x12583ac1b40d905882600f205a,50,0x6c9144d14a8363851685d91876285423904dd2d8605e406f819c00245a0427996c115d22bc05eb0ac228505098ac48bc8276a5048b55169818e05a58b4a126f2d8e343094a12ac26643f04a491493292a3258b429498181a031cb5e8c16⟩,
⟨5825,0x3ac1b40d905882600f205a,20,0x245a040b816822d085264b628c6d119a48e88338c7626bc286cb608d721f82325860696bd⟩,
⟨5831,0x668823009804802280b0041,4,0x245a040b81682⟩,
⟨5834,0x4940eb06d0364162098,22,0xa1a16982d8a31c0b4a126f2d085b1c63688cd2474419c63b135e14364a5095613321f82325860696bd⟩,
⟨5841,0x1a6f06d03640f0060,6,0x6b594342d3a5a606381694⟩,
⟨5820,0x3e01d60da06c82c4130078,10,0x63516bc1ad65a5cb49149c2d7a5b28b688c96⟩,
⟨5842,0x36440f907583681b20d4,7,0x509ca088c71192c5a5cb49149c⟩,
⟨5820,0x1d60da06c82c4130078,51,0x5138b360d8e235229386c90d261b30274439186370c5830ecb6385d20a38142c076952129c02860b5516c62d485b48b5e05f50b9016ec0ce001209ea5a04b42149624e65264b68929425583f04a491495293632584388c0d018e1e5cb5e96ca⟩,
⟨5820,0xeb06d0364162098,46,0x2690ad712b6419c6ab96bf2d845b0057480e201f82bc056115892a6653809da80df03385aa8b4c001218e05a58b4a051d2d0249bc2730c25184c2f44b6096bc2d94343094a12ac26643f0464b1685293030343cb96bd⟩,
⟨5825,0x337424b08c036c0b003800c8050022005,7,0x15a41eb80350478014c2b2113a⟩,
⟨5826,0x69bc4960eb06c82c4130079,31,0x293429b8d26077c41a483383cf2d82037c009051d2d0213c88c309a5289051287e0968529303034b5e8c242d7835c8b4e96982d285380b551696⟩,
⟨5826,0x34de0eb06c82c4130079,11,0x5b14466923a18ec4d7850d96c2192c3034b5e8d72⟩,
⟨5826,0xeb06c82c4130079,25,0x9612b0e23eca6f16c7149a2334833851d146a31d89af0a1b09ea5a08a25168429325b086860fc1192c3034b5e96bc⟩,
⟨5830,0x334424a0758364162098,19,0x5a74b4c16a417ea5aa848114e0146a5b1cb410fc1181a286c833935e2d7a233463b0c96⟩,
⟨5834,0x1a6fcbb03ac1b20c105881a00b4049,7,0x48b6196811a183f0460696bd⟩,
⟨411,0x24a0758364162098,56,0x33600482dc85f3079c13ec27f043104160b5014f84f32d9420c457a0d2628e22b08a70169d27705aa8b4c16c518e05a54b4b16942d9a49bcb4616842d8c4ba0466923a20ce31d89af0a1b1a184a5095613321f8251e0a410c962d065a14a4c0871181a5af461216bc⟩,
⟨5827,0xeb06c8304162098,32,0x15e83498b61923a1a1851e0a410c0d2d7a3090b4600122d025120a4c0fc115844ee06b5969d2d305a50b610c70192c49bca25019b2d784cc894a12ac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨411,0x758364162098,36,0x6e147033c0a152d860a7c56113b81ad65380b4e96aa2d30004863816962d285a0493782ed09e446bc8c31448289415900cd96c22d784a5095613321f82526064b0c0d⟩,
⟨5820,0x6c8f4de0eb06c8300162087,51,0x3a94971965a24765134b37166c1a4c3648a270a4d14a836384a78a2e12dc2854574915b289430905780d6b22b203345611127224043f069d169809ce31c06a296941a185208a491493292a526064b0c0d2d7a153c0cd913a26bc5624b5516a4⟩,
⟨5826,0x1ac906d0364132060,2,0x668c72⟩,
⟨5827,0x364624b08003ac1c20da06c835017009904b02200b4041,25,0xd8e267e28b885810b415f03c6c69c166c2b823040891112021f85250a491495181a5624b5516a4155e32586b596d0⟩,
⟨199,0x364794807583641800b1,59,0x3648a268c3b14a850a0a130d8e08e428b45f00a2e02f22f585e50af8178e34e06078c4c2d863a1453585f51ad62bec2e400dc2da02abc2dd8c2628945a1050c14992d785624b5516a429285248a49949529363258b4b969229383034063910226bc06700090e221b483f04b5e819b⟩,
⟨5820,0x1b2212583ac1b2099,14,0x937969428945a608918c712d3a4a509561332192c5a5cb49149c⟩,
⟨199,0x7583641800b1,14,0xb4c16c22d2851209399681018e5af09af12942558526064b019b⟩,
⟨5827,0x12583ac1b20b1,26,0xb651448184833a40668ac2224e5a602738c702d2849bc1c48d2614d85af094a12ac2664526064b054f033648e806396bd⟩,
⟨5830,0x69bc1e00eb06c8264082037,5,0x11272d8a31c064b0c0d⟩,
⟨5834,0xd9183ac1c20d904c81c4082037,12,0x1a74256847e8ce91ad6449c88d0c0d11aa5624b5516a4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x8000fc01f003d007800e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a001300240044008000f001c0034006000b00145b300048008000e00180028004000600080008000 else 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210041) else (if page<3 then 0x184030406000be017802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e5b0404300850108020c0410081 else (if page<4 then 0x202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e25adc07800ef01dc03b407600ea01d0039cb5f8ec201cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800ce019e208806600cb0194032440180c8018c031406200c3 else 0x282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a07520127024c0494092012302440484090011f023c047408e011b0234046408c0116022a0450089811202220440087810e021a0430085810a021204200838106020a04100818102))) else (if page<8 then (if page<6 then 0x30005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b116b002c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a18142 else (if page<7 then 0x38207000df81be037a06f00dd81ba037206e00db81b6036a06d00d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066874f01990330065c0cb01940326064820901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c10181 else 0x40007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd03985ac40e581ca039207200e381c6038a07100e181c2)) else (if page<9 then 0x482090011f823e047a08f011d823a047208dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c10302050408080c1010201 else (if page<10 then 0x50009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bcb5f026e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a09101218242 else 0x5820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a1c143028505080a0c1410281)))) else (if page<17 then (if page<14 then (if page<12 then 0x6020c0017f82fe05fa0bf017d82fa05f20bdc17b02f52d9a0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b96ce05ac0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c2 else (if page<13 then 0x6800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c71b031e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c101818302 else 0x7020e001bf837e06fa0df01bd837906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a10341)) else (if page<15 then 0x7860f081e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e201c38386070a0e101c18382 else (if page<16 then 0x8061008200840007fe0ff81fe83fc07f645fc1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c4 else 0x88e1118222844408861108220843f087c10f421e043b087410e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a104c2088410081e1038206840c081610282048408080e10182028404))) else (if page<20 then (if page<18 then 0x90a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a2d8811a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b089443c82248448 else (if page<19 then 0x98a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486 else 0xa02140027f84fe1c9413f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc5ad427284e409c6138827084e009be137826e84dc0076136c26d16b409b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6)) else (if page<21 then 0xa7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b429608b20a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142897105092d80142028385060a0a14102818502 else (if page<22 then 0xafa15f02bd857a0af215e02bb85760aea15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a780150a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f else 0xb7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c41c05a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xbf617e8acf05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd else 0xc7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc) else (if page<26 then 0xcf419e433c06770cec342433a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc61988330065f0cbc197432e065b0cb4196432c06570cac195432a06520ca219403278f7b0c9c1934326064b0c94192432406470c8c5ac832286440c86190832086400c7e18f831e863c else (if page<27 then 0xd741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a34346068b0d141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e067b else 0xdf41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb))) else (if page<31 then (if page<29 then 0xe721ce039b87360e6a1cd0399873205aa1cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6438c07170e2c1c5438a07130e241c44388070f0e1c1c34386070b0e141c2438407072d761c1838287040e061c0838086ff0dfc1bf437e06fb else (if page<30 then 0xeee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e865b3c3a107410e80045c39f873e0e7a1cf039d873a else 0xf701edc3db07b50f681ecc3d907b10f601eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc8778)) else (if page<32 then 0xfee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f6846d07d80fae1f583ea87d40fa6292c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b9 else (if page<33 then 0x106620c8b6416ba106220c041796b9105a20b0415882a1050209c41308251048208c410881f103c207440e081b10342064b5688170e00279440a08131024204488088101b80203c407080d1018202c40508091010201c4030805100820086f296ae100220003ff87fe0ffa1ff03fd96c926ce1fe83fc87f8 else 0x10ea21d0439887210e221c0437886e10da21ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839106e20d841a8834)))) else (if page<40 then (if page<37 then (if page<35 then 0x116e22d845a88b4116622c445808af115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b8876 else (if page<36 then 0x11ea23d047988f211e223c047788ee11da23b047588ea11d223a0473919811cc239447208e311c4238447008df07d41f6446f08dd11b8236c46c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8 else 0x126424c4498092f125c24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c5b18b6509051208240c4810901120023fcb6288fe11fa23f047d88fa11f223e047b88f6)) else (if page<38 then 0x12e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a20a44a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933 else (if page<39 then 0x136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44bd897a12f225e04bb897612ea25d04b98972 else 0x13de27b84f689ec05f027ac4f509e913d027984f380bd071202fc4f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3))) else (if page<43 then (if page<41 then 0x146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913ee27d84fa89f413e627c84f889f0 else (if page<42 then 0x14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c2d6c296c52d0a5914b0295c52b16b314aa5ae052a0a5314a429445280a4f149c293452602381494292452410be148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a382d8e28dc51b0a35146828cc5190a31 else 0x15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c)) else (if page<44 then 0x15ce2b985728ae415c62b8857091c01b282b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace16542b345660acb15942b245640ac7158c2b145620ac315842b045600abf220a2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac855896cb155e2ab85568aac else (if page<45 then 0x164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a339c58a0b1316242c445880b0f12f82c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae8 else 0x16c62d885b08b6010d82d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d082e16722ce059b8b36166a2cd040b0b3316642cc45980b2f165c2cb45960b2b16522ca05938b26)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x173e2e785ce8b9c17360a205cd0b9917302e5c5cb0b9517282e4c5c90b910f5e2e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c188ae170410e45c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b64 else 0x17be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0) else (if page<49 then 0x183e307860e8c1c1836306860c8c18182c305460a16d0182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be0 else (if page<50 then 0x18b85b0862d8c5a18b2316062b8c5618aa31506298c5218a234346280c4f189c5b446268c4c189631286248c48188e10506228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20 else 0x1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca3e806320c6318c431846300c5f18bc5aac6e48c5d))) else (if page<54 then (if page<52 then 0x19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a else (if page<53 then 0x1a32346068b8d161a2a34506898d121a2234406878d0e01d234301bd0d0b1a1434206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b0675881519d433a46740ce619ca33906718ce219c2338066f8cde19ba337066d8cda else 0x1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a)) else (if page<55 then 0x1b3436646cc0d971b2c365474b8d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b else (if page<56 then 0x1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437206e38dc61b8637086e08dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b else 0x1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238406e20e0f1c1c38341e08e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c46f80def1bdc37b46f60deb1bd437a46f40de61d4637906f18de21bc25ab06f00ddf)))) else (if page<63 then (if page<60 then (if page<58 then 0x1cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e else (if page<59 then 0x1d4a3a887508ea01d3e3a7474e08181d363a6474c0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cc2399c7330e651cc8398c7310e60 else 0x1dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec41d863b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea6)) else (if page<61 then 0x1e4a3c907918f221e423a687900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba473f8195 else (if page<62 then 0x1ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd04fc0f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f26 else 0x1f503e9c7d30fa51f483e8c7d10fa11f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f67))) else (if page<66 then (if page<64 then 0x1fcc3f947f20fe31fc23f807ef8fde1fba3f707ed8fda1fb23f6033081b31fae3f587ea8fd41fa63f487e88fd01f9e37147e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa9 else (if page<65 then 0x204a409081190222042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006200a379c8021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe7 else 0x20c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b0ec5206a40d08199032206240c0817902e205a40b0815902a205240a08139026)) else (if page<67 then 0x2146428885090a0213e427884e909c2136426884c9098212e425884a90940158424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c8331065 else (if page<68 then 0x21c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e4318862910b2188430c86110c1218042fc85e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a4 else 0x2248033489191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a443088511092210441c88311042206440888010ff21fc305c87e90fc21f643e887c90f821ee43d887a90f421e643c487810ef21dc43b487610eb21d443a40cd90e821ce439887290e4))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then 0x22c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a889496bc2250449c8931125 else 0x234646888d091a0233e46788ce919c233646688cc9197232c46548ca1193232446448c8118f1be446388c6918c231646288c49188230e46188c29184230646088c0918022fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b20440) else (if page<72 then 0x23c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091bf237c46f441011bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4 else (if page<73 then 0x2442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a5124906120b241448249041207240c3ccc902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e4 else 0x24c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489cb5e9226244a48909119222))) else (if page<77 then (if page<75 then 0x253e4a7894e929c25364a6894c8c4625304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c9311261 else (if page<76 then 0x25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a5b0c96612cb25944b2496412c7018e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0 else 0x26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c98113011d4e4c0097f92fe25d64bf497e12fb1ea04be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d44ba497412e725cc4b9497212e325c24b8096f92de)) else (if page<78 then 0x26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c13371fc44cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e8e96 else (if page<79 then 0x27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826cc4d949b2136326c44d849b0135f26bc4d749ae135b else 0x27b24f60b5793d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c2ac09d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c)))) else (if page<86 then (if page<83 then (if page<81 then 0x282e5058a0a94142da4194ca09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da else (if page<82 then 0x28b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca251448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418 else 0x292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b869a946d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d1459)) else (if page<84 then 0x29ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b701d652d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498 else (if page<85 then 0x2a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d7 else 0x2aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c1517))) else (if page<89 then (if page<87 then 0x2b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac1557 else (if page<88 then 0x2bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5674ace159b2b345664acc1597 else 0x2c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d8)) else (if page<90 then 0x2cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c9618 else (if page<91 then 0x2d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c9658 else 0x5aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c9698))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 19, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5843) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5803, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank28978) j)) : ∀ i<5843, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
