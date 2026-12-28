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
    let pair : Nat × Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x1af143c031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907031b02bb019609021f20011e09033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040306010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef03aa080f7a05021001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,543) else (0x19f2127090f050308042511070504030c09030425040c030309070133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040220581e020608020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a033383224f132910042103050a00,499)) else (if page<3 then (0x31b83720206901260702329837060220504907033192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050232c542021c570729070401c027020431c61b213807180818080334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a04251004032eef02b33d0183201f05030c0901071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100f0309050700,578) else (if page<4 then (0x32c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f07090403430a290a0702050306070a0201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c142404032d3488713e2e020208070c04140c012f9002f8041f14240f1a13090101b55b01f72f8502eb018146070330fe0283302d2b0f193010040b09180708021211012eef02b35d234f08092208020601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a025b01e330c402830e2a50091f090333fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c1406030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270c050d00,619) else (0x187029032d57a3a050401872f34bb02640708241607070b0231a93001873a07010624080130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e06020708090315031d0c080202850804032d080705080201c01f190703021f070133d72504080609081108700a02319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc260918060430b501b1100f091206071909034331d9021c1f061a0a07100a02318a018040200f050334e9447c0f2808030e08045c02fd31d9780f0910170a0707090c02328a0e1808060c17110705041b0c01318a0180370a1621011a080133d1611638040236da250335040301bb140c21040332a55940241b091803180901039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f2107071014050800,619)))) else (if page<8 then (if page<6 then (0x1d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a060201e133842a061c06085009320a01038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f1805032d33a402840838410e010207180b04030c090315050407080a0f080719070232c62f08060201a0060433c6280f062208112b080132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201da071f030403050202021b06045b30fc02cd027c071f020f090401d60305021008071908035623018703045b34b8020634a83d01a2030501c01f0811040303860d01020712060711080724050d00,577) else (if page<7 then (0xa160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e010702041420080501910f09181a0607051c09023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c0198030102cb0f0611110818220182090101b4338323082830630701018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c080102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a1804084909015b01e332dc360233080202031d0b0236de080c030336da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807030c1217780e0234b97107010502041d080236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e01008070341050700,611) else (0x80802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d21920070413060302de06231005090603019b01ad020829080808080507018f0c01a30a020203201408030506080f0302e30f020710120e010e100b07041009020423050602eb010702e7010702e3010702df010702da010702d72010030502b31822120607030806010181060c00,396))) else (if page<9 then (0x1e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b6231820071806022d31d301b81f09100f3a08670a03019d5a2eac02bb01c0160a10080336d701086001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b0101e019040205050707010a290609060516070201c020100f0306060130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e32201801060f07022d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380820070400,560) else (if page<10 then (0x2d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a8040201972006022d33a95001a80711100f20090333ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af30081104045b34ab0801b8040501c001060f03020430050501c1010633c6404510052f0605348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f20090117070131e628180f11030409030902328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628050c080900,577) else (0x1e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201036201032018020230010310100202018d333f03033001031008080301400103200206030120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238070109040061480c0305073507420f0f0b022d33d901d9020510080741090101e0100807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af14350303019d31a9724e2e0a060330a402a301be0230050402a301c0012f080721080800,409))))) else (if page<17 then (if page<14 then (if page<12 then (0x48731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010133b0010132bd01010492010131e601e002010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc0309090401040101020b020001cb30f7010b091102013c1f0437370d0103860d01020203303008013598137e0e01070218160a260b01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136de1110080719060336ef1008070811060336ef1008071108060336ef10080712050401b7091f08090107071f09013d432f301907051a08013192740c052a11071911150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702379903041701020c070236fb1b0a170304080708012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030134ef713703010482200202380820090400,464) else (if page<13 then (0x32880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b0305038c0c41030436da113c030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc030306080c0600,455) else (0x8180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111f180704423e601f060b0f0a080435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e09130701103002022010100d0400,427))) else (if page<15 then (0x1e01f020501f00f0302043806012eef03aa085e2b0501500a262604022f8602f01b0f0869062a080104872f8603a9096127060132ae01801f0819480820080103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a0140010210010202200201019e32a9280f051c160a041d0a0108180201103002022020100f0400,457) else (if page<16 then (0x8783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a020330b801c03f035505032020020220010310101003016e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f09010180403f0a0711060240010320020e030103db2f8502af5b045c44070201c00f3003061b0602348f69671d040336eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d33201807050311080032af01032eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b012eea0198340a01960c0d110303100a2927140f0201e0100f03023c100700,519) else (0x19f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e3380061277050233cd01037131e67a030333ae4f02033392023b030333980104329118370303019d2f8603ad022b400602202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397090818110600,425)))) else (if page<20 then (if page<18 then (0x31b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407012f02d32f8502e05340280715090132d93303d7280b0617070236e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a1830040213038c0502160204122b09022d31c2018d6001980708074a090301e32d34c70711480705140900,487) else (if page<19 then (0x40010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180150200,456) else (0x1804f26030705130702081801c00303400103200206030133ac30343e04020a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180041c170400,494))) else (if page<21 then (0x34c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee02032f33d4019a030320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb020402eb504f030320010330a402e03a0830210f082009022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b707231806190700,459) else (if page<22 then (0x600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a08000180010133ac30077004012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d4516e0140190600,394) else (0x30e201ef5a02019c0711072302041801021d0f003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b7018024040131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06012eef03b3084f200506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231d9401073040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c08022020041b0400,478)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x400103021002021b01cd01ff0c270e0f0702080810030120200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fa8018a01c32004170a780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a080130da0c0180052a11031d08022f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f020634c2550b1f09080f030608110b02400103200202020180601f060b300603338f601f070a072901021d0a00,490) else (0x180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c0334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f05043191552b400f300a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c090101ff0608221805024001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c060235af019b200a07111f0700,520)) else (if page<26 then (0x32b206020332860104329c020457040232b20e0203328a084f030232b80908460402404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f030320200202432ead01b201f8073808182009010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801019e2f85028b5543283f070230a3028b5553180f060332ac0180470830050231d702da063a191828172109010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a0801713191552b400f060432ac018047083505030180403f03020418070134881b023c5f200a0702018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050231bc3702b7030732c4690282030e2a50301109020180403f030401c7041c18030e060232c46902850e2a5030050c10200b00,535) else (if page<27 then (0x180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f8602ea054a0a264007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b20210600,387) else (0x33b209710612050133ad0704057b050233b8010432d7350e720e050132cf3010018304022e319601c01f19290603339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c090101c0032d080703260700,370)))) else (if page<31 then (if page<29 then (0x5001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b10f012001a10501018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c050330d002c42107171106033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c0701018801b430a302d30d23171940300a015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c2007013291186818040131fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d3112280500,465) else (if page<30 then (0x34af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a030333ae4f0203019d2f8603bb1f4005020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a0702019d32e002043291183737040302fa21300303019d3390020433de4f07090402300808030131d802e012312f05032f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211906020b06017f1905032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e0707290800,463) else (0x2d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad70040201b430a302f210306b0602338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b377030334e57202032f34bd026b1005022d35b0020331d90187020334dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe010433df010535b20e79030434b9010634a90e7801070140070110010308023e030131d901870803030233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a68212f290900,448))) else (if page<32 then (0x1b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c7087804023397022051040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001802c0300,364) else (if page<33 then (0x400808030134a217092048380a063109002f8602e012030302df0b07317805012d2e31d902d10e340e2851090101f00f03020438060101ff06030731050131bd1b02cd02040805232050280b015b33b301866a0708060433b301866a0906031e070201f00f03021c050201f00f061b04027131e60207029031d00185030702eb32c21303075b01e332c4116b0306052d33b101f0030731d001856b01020c06040192020b0109050301f00f020501f106080306050301f00f05030401ff030204040332f37c010e070218070201f00f050517050235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f09040432ee080188070218011f080135af7c02067131e66b0f09050434b96a010d01070218080301f00f090315031d070101f00f0622040231ff01866a0f031e060333b301866a0e01051c07080201f00f090318041907011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f04022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e061c4e220e1208022f85028b0180401f20030e0801019e30b208565f0625160911063f050c0e012f86028a019f08191f29070232c5680282020118031e4f0908100f090e0235ad023c7f040430e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a080202e93383340f104021070234881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a07300800,614) else (0x36d822021d0201090701452d99067a0605012d33eb01800d02200e3b080401804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da350a0e04052ee902e73f1107090712560901019c32904f030230a103a3020333ae18370302019d2f8602f04b0403019d2f8603902b1f0502019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603b2030402bd019d2f8702e24f2810300801019d2f8603bb1f162a060102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c330603019d2f8603bb030402e05b1f0303019d32b810180403318e07090f20091916080332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b070133c43737030235b208061032301e20080201f831ce184f040332ca010433c6010532911837300709060101800808310400,488))))) else (if page<40 then (if page<37 then (if page<35 then (0x1f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f51506010f60070131b601c03828015f0601101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060231d702e00310080720070431b601f803030f050401a33f070710050331b601f80303120d060302b803152a040501cb380717040432f9093a03061e21070704053f070304090712070201b718290601210f0702019b1c190703170502080a0a0201c0380728080502182006010512010908070a0201c038072e020502101a06010e050531a501b137081011060331a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219080332ee08080511191107090f0a470a0d01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e041d020109320800,510) else (if page<36 then (0x34b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a2906025c32c901800606730e0310090301fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c050235aa40481e2005025c33c6211f51171e07020401022f33a3020196026401020c090435901b027c0e050534b96b020b0135060336d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e01050c1060360800,516) else (0x32fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840050434b306111030191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334ab08066a16050334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b33cf0e01202029161009035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f12060132ff05124058050234b80a0840283006022e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070232f70805019304032d33a901ff03052f33ab018d720819060334a20f31480f05040199070701071206035c2d33a901807818060434a217294804052d33a901f80711050433d801857a080905042f33ab01f8070f0210170a370a00,535))) else (if page<38 then (0x8200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d07012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705032c5b32cf01f804065b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d060101990707080120060234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06380a00018733c82020018a050103af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a5380654370500,497) else (if page<39 then (0x1fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060135af027a0212060a0219070a0133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30390400,490) else (0x5d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070231d20201be02201f060332ec490e10040301b40101f62ecf019001cf290711480a0102e608080511190a0707090f0a0c021801a8182709010e09011701470c01019d2fd502023801c003041f021e020711263a1001019e010532a7010431e641102831050101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e303c0a00,504)))) else (if page<43 then (if page<41 then (0x33d801857406040435ab027e05040401fb0411030301f807050c04032f33ab02072d33a901f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af01891214040201fc030903150f0c070134a2110f20411f060333d85101930418050233846e041f04032c5b32cf01f8071107071109022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f020501050c101d030e070302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a26190702010710090202ce040f0f1a18060301fd16290502110960080134a2070e221917060233cb0103019d5a2fdd01f908050202a4161019070a15070302a515101905020a100502590b0101f72eac018b0284040f090405570a012e338f0818040230f301f9261907050501991629050202180f5109011001b0102f0501031018500a0132ec30140c0718034e400900,544) else (if page<42 then (0x19e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021504050f040b0818101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133ad0293141640050333af02910a441c050335b10402082b0f0c1015080a0202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af7c070e04022ff602cf7c0c0905022fd9029010203710062a0801463e7b122a0901060b10160711270e01021e0202041c020208180202101020030101fc03030618050235af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a060134c9070f020707190701019c2ee902fd09202048070235af7d0c1208180601318a0180080632050234a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f906111017410800,481) else (0x3386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101e01008070302440700038a0180410300,332))) else (if page<44 then (0x8021e030110010308041c030101f708060a1805011010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030334e801045b34e60204348e010435b2010533cf019707030333e76719060110060102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d050333b20a062b100f090116200a02081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a502025b34e5220180040133a106122a6f050101b530bd02c601406106013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e40080131f0018801b608330e21013f090132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c0701368b072807091906011101112f3f0502110140390612060101e0180703040612060103020c070131fe01e0030d5001261009480a00,423) else (if page<45 then (0x31fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06013201ae0b070a03031009160a02080d0230e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040132c51b02ce018c02081b070101f00c03091805011802ec019a030230b601a8070a07020803040f09080e0208311411011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd0273040335c0423703030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b9010634a906087801070120080133c8160a08711f060110021e490400,470) else (0x2ab0e0a080f05041820090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e0601380a070201f00e0105410206022d30b51b018301ce12100f4109030f050119040633bc06110416100f0901390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d070301f92fa801e0244316200702600103041c020210100202700103100103040c04030132e002d12e4f0408090117030a012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a440c454c0700,434))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x33f83e2f0302602002021b02d10189030331d501e0100f4101160703101010030130ed0196019a1f0702011d1a052a110f0d010180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001031001030240020201bd23100e014006010e022003012f01e332d57a02021e07011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22404e0b00,383) else (0x35cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a3046710510500,371)) else (if page<49 then (0x7c04020202022003011801011c01021e020403011e01021c04020202025b0300349d01022d349b02022d3499018003010e1101053b3f060101d001fc020401807c02012105012f35831e621e050102e0150261190501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180560400,359) else (if page<50 then (0x1e01f03060833023b080133ef01045b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a0a023d120601d6040d070208010203010f1a05130127130134c20103135a26030130fc02d30e0a6805023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f08294908060a080106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eac03ad024104012f33ce20403e5b0600,480) else (0x34b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f02060f06030705050501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c243d090101e01f0603083506020196019a0e110403020b08050196019a0e1107020803080546019a1f07020902131a053b600c00,414)))) else (if page<54 then (if page<52 then (0xc010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f0104039b0104039701040393080402640500,378) else (if page<53 then (0x180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07002d35b602013481010133d30101019d32e6020132d00101018801010180010135aa200472040133d010205e04017132a30241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d101f80e081002200f310e0a0134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c0301018b33cf050182040201e532fa2b03030d235703022f34bd021c0e0c02043709022d35aa020334e57202032f34bd026b04030808080301100206030110040202020204030101e333cf0e7907016907006f2ee50202592ee3018068040001b733d4018c030101800101060210670400,389) else (0x33de2a0a390204780700018001010206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020035e1010101e134d50201358d01022d358b02022d3589018003012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f0400,401))) else (if page<55 then (0x1e010080703050102d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6120f1b2808100180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090134a301021211051e1b01230a0134a30e08120f12070721100a0134ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b82a0a390204780700,510) else (if page<56 then (0x1e019060533050330e21b01833801a503100f2909040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d060502ba100a160a0709050a090316121703070710070809031001d010080a0706032e070a0301a708120906330604029f380705041808050909020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b060302b61e122104045602eb0e01091006040f0707050b030806080205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c03008070301860600,515) else (0x180103080802020602020101a004030802100f07032f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de02100803060401e01009020405031b01830401d90e05080403410a0231a701de02100b04033e08025f010b019907070802100f1130090231f3018801b60812080707050804030d0b04110704018801b608021f020f0f080301c0032e030401b728080a04045001a807210f11010e08030106120f28050401910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807060301f10703042105020804030d09020425080301c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e060402d9200107071006035b32af019f1f04052ed7019a01b807183a06040198019f0718023806042f8501b301c01721050401cf0108019801a60208019f1802201805045b32af01b707231706041001c0020701a618022804061001b0300804063e010701af290a03070607070907050312170906010606030703021a040803020c0e021e1a070502840e1122040602d7021e021805060401e0050207102206010402110b0201e11707050c05025b30e11b018301ce120e020f38090101870d00,545))))) else (if page<63 then (if page<60 then (if page<58 then (0x1c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e120070305308a01c0200804030907080302ca3f070307100106080301d70a1a04040302ca460307110303070301ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e19071308050201af181910040401c02007090f0503200b05070305030708013801a81b04050330070301c020020501af18191004041c140c0309040f070302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238080201870400,474) else (if page<59 then (0x2bd310e0304101117030502bf0611020f0811070501e920020602d0090f1108050502fa010602ee010601ff030e0b2a0506100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a050212090130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509130602029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09050301b7093f0315050202bc010838019f09100f05053801ab0d0b04191007030f05230305190f200304190f02061009061907090f0a01870900,466) else (0x2bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f12050433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba150901112706020c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c1428050207080622081117070202d10806123005032d32fb01c038040432a101be2119040401cd01db070305070f211104060e10019f3b06010707080301f107030410050201f10707050b050201c807180139050301c901076001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a618022f050402c9310e09071201870700,492))) else (if page<61 then (0x7061b3804041807080429050434a3070708021021170804029c3f030e100706031f1a030201091504080302b81807201f02060302e9600301030e060138060107070310010d090101c020180705050201c0201f03041c1c020202120b070401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336090231b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d07020f29070806030b0101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202b1070831040402b8081021090e2201870800,518) else (if page<62 then (0x10100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b0316070401c103111020040807031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0901070106090802182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af120620110710080201e3028d432ec70830025e019f0f21290c032f850107028f432eac01b301c00505432eac23019001a61a060531f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707031001b01028070907110801321404030a041007011801a83f05040107070504090f0c01050304030e1f060302c910200f040501a201b20e310e030d070301c03807030e01880600,537) else (0x34c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a012101fd020903070e200e240a0102c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac0730030402ba29070908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0102bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230100801890400,436)))) else (if page<66 then (if page<64 then (0x300103100103040c020202bf0409131112050504090101c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c140c0321090132fa0105300f04031a080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301cf18020601e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f06018b0700,422) else (if page<65 then (0x818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c0202301004018d0400,367) else (0x2f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b371105011b01a401a10a0203020a03042a0f0c0101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d018f0700,454))) else (if page<67 then (0x2d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080120200202018731fa020301f72eac038a03033010020233ab070920040101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d329709080402071101061819071801910900,387) else (if page<68 then (0x240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b080101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c10070102b30428070e03010f080102ca0106051c01110a04060c060a0d01241d020109120109080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd38040301950500,374) else (0x2b70718030333e801045b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060132d801e00e0a07052b070101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f0622190710070101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd04182024060201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c300601122819030102b93807030e10060102ae37041408050201c0201f03020401980700200102084001970300,411)))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then (0x2a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101fc03041e1f210601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e41070131d702e0120302349101031808020233d001045b33ce1f014001990600,388) else (0x1e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101e101050f0d1e06070301c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915019c0700,431)) else (if page<72 then (0x2b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c20030618070104111017030e06020703021c1703020c0802018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429019f0800,435) else (if page<73 then (0x380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a704040402041e070202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70930030401b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8080403212001a40700,335) else (0x1e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e070134e301032d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090102b0010732ab01f8070708122107020201020199070f1220010e0701291001ec030d170409100406090c016f31e04003020838020230100202019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f03020736060240010310020603014001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c10100901122809030101c0300f03020401a8070010010208010202400201202001a70300,444)))) else (if page<77 then (if page<75 then (0x3e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01014e0201fc0104142b0d08013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a171010050202a40a030f2005100701339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e030110010308043c01a90400,386) else (if page<76 then (0xa010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030102e01228030110200202021e0202041c02020818200301018731ca0203103010030112190f030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110010302083803011001030220020208182003013001023e021003010c010101ff050108040301fe010504053a060240010302080801af0400,370) else (0x1f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e070301990707080207070220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101fb04111004035b31cf01f906110e0217080201ff0819030c080901b80800060240030101f80304030e310601080103021030030102a4020d062d05012d32ab01f80711050332ab01f80707080210070231d101f80711040402b007070a0e02210701080103022002021010200301020d060a04021d070101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a07070220080201f80705130a1f0101b7080003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102001b6060042010140010101fc03123804012501f8070315072701b30800,501))) else (if page<78 then (0x1ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff0405080b0520070101fc031216040201fc030319040301ff0301180c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc020121040201f903031e032006014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f107050c07072201b80800,425) else (if page<79 then (0x10100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c102001c00700,327) else (0x181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a81003022d34b202032d34b002030808020201e333ce0f030334aa010502b70708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c8070010010208010202200201200102080102021001c70300,337))))) else (if page<86 then (if page<83 then (if page<81 then (0x2b0010502ac010502a504031110050102b1180506040134a90e1101050501349c01022d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400,322) else (if page<82 then (0x80810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f850102432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b40403111001d40600,350) else (0x4b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d029132fa0c04025b34b902033385010334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e1040034f301011c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c1001df0400,310))) else (if page<84 then (0x1f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034e301013381010132d3010132960101019d31e6020131d001eb0200,307) else (if page<85 then (0x1c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f902970200,278) else (0x1b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd02bf0200,278)))) else (if page<89 then (if page<87 then (0x34da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b802dd0200,278) else (if page<88 then (0x18e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff0200,276) else (0x5901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a102000192039f0200,228))) else (if page<90 then (0x3801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e03cb0200,216) else (if page<91 then (0x2b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b03f10200,254) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005901012b35c902002d01b602015901012b35c702002b359d0200,88)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5843 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5843, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5843,0x364624a07803ac1b20c10548264060011,43,0x360047980ad07c420ec6c80d5d120e31b0a4389112b645528b690d4c29325b3095992cc26ac5280a5514bc2d7e5ae8a620c2d261223741ef05be0336004cb5496aa1fb05ab0a60891211aa327065e0a2a⟩,
⟨5844,0x1f00eb06401c80e205a02c01240820370100044018008,14,0x52f08fb1ab456b8b6914f829f8086868716cd298a5afcb5d14c4⟩,
⟨5845,0x6b2049410007c03c01d60e106d83200e40580180074022005,41,0x11542d305068a3a8c5b171836cc17e009d042e28f4ad9151629f82c44b690d8e1a94352c6a796d4188852e8a5e93fa2d845afcb5d08d5193832f006c83de145401bc6ae94bc00a82b58a6216c0⟩,
⟨4357,0x3ac1b20b1,34,0x89e96d5228444d064b8d6c2d8a5b4c2df019b00260f2cb5496aa2d58530448908d519384bd451512ee24b242089739105248a30b47ec0cbc2d7e5ae8a62087b⟩,
⟨4677,0x1b7e07e03e01e00eb0380160092041,14,0x51e95b2162236ccb690d8e1a94352c6a794bc2d845afcb5d14c4⟩,
⟨4839,0x24a07c03ac190072038816009201d00a0044018008,10,0xa88830929ee5b5010d08d5193832f01ef0a2a⟩,
⟨448,0x6c882000f807803ac1c20da05c02dc1400990380160092041018008002200c,42,0xb4b01c0281a3bc47220395168c1cc010700ab016854c0a7e0b112da436389228d4a1a96353ca5d14bd2d8435746b616bf2d745310a5e0ea51bba005402a00132d525aa8b5614c12d785b00b628fd8⟩,
⟨4846,0xd3709281f00eb05882a009201d,23,0x5b386c7014205a81738096873029785afcb5d14c410f628a846a8c9c19780bdc00996a92d545ab0a608fd8⟩,
⟨448,0x6c884940f807583841900b104c816003a011,32,0x3805b5492c92ee25ce015056b087b25ea29c453b13832612327065e0d6c2d7e5ae8a6200d907bc28a803780132d525aa8b5614c12d785b00b628fd8⟩,
⟨4839,0x1babd6407f03c010007583841b00c9050010403a011,23,0x17685a30db3279651d46458c5b013a5458b6914ba297a32f0b5d14c400265aa4b5516ac29825af0b600fd8⟩,
⟨5843,0x1bd7dd56b1c1f00800340160082037010007402800c,4,0x11f60c28ad91516⟩,
⟨5844,0x49417904001c406e03000e805002200c,14,0x18186070c500f8817e15492a2256c4ad815ad11ba17541ef0a2a⟩,
⟨5843,0x375424a0fe06d83600f807803ac162096048021c0f205800e805002200c,27,0x295c52116d42da6342c52f0d4a1de2414c95992cc2d8421ec53b138311aa4c2464e0cbc07bc28a8b6714d329785afcb5d14c4⟩,
⟨448,0x364424a07c03ac1c20b104c82400b001d,52,0x16e173868a873028424f4492c96d31ab44b9cb33167f2c2c5a54b0c95eb2bd857a8af48ec8038001bc1e594ba29765b34a62910525ea29c4515138311aa35b0b5f96ba29883a946ee9309193832f006c80132d525aa8b5614c12d785b00b628fd8⟩,
⟨448,0x1b2212503e01d60e105882640b001d,39,0x50dca3493ac1c76322c6460f6e2ccc41f0b1d10952bd657b056b0f4025dc38f884101c029405afcb5d14c4220a4bd45388a2a27063a946ee96aa2d585304b5e16c02d8a4c2464e0cbc⟩,
⟨5843,0x8c02000eb07403841b00cc0648280122088,9,0x13a419163db884a94a0197858c0b1e1669⟩,
⟨5845,0x1b2212503e01d60e10588264122058,52,0x2ab454b8149814f0ee8016456d8177248a2b58b69873020f82d00847105d1c7c420897a8a771aba35b0b5f96ba298852f000996a91f3657b02738ddd2d541544b2411952d323e748610fd814ec44145388a2a270616f80e016ac29825af0b6016c5⟩,
⟨5846,0x6c884940f807583841900b10540274132090,67,0x3ba84a70e6621584090a1e943722c450948ce0fe41fcc3feca0294212490414c90292b325984d58a5014aa297452ecb5f96ba29884bd453c08d51f3657b4b3796812bf657bcaf495d32bd45858af604e70aa24654b4c8f9d21843f608258ea51bba5aa8b5614c12d785b00b629309193832f0538910514ec29dc5151383⟩,
⟨5847,0x92833c19a0c603ac1c20cc06402c41520a504e8264120087,31,0x41606460ee61c043fa0807935629544bd453c0f9b2c6c5948b348f9d21843f608258ea514e2441453b0a77145449649c18e441de24c2464e0cbc⟩,
⟨5846,0x364424a07c03ac1c20c80588274132090,49,0x11621c0445dc647919a2dae3d549e48ef11c884964b6b1356294052a897a96362cd259bc7ce90c21fb057ecaf795e92ba657a8b0815ec09ce15448258ea51bba5aa8b5614c12d785b00b629309193832f0538910514ec29dc5151383⟩,
⟨5847,0x364424a0ff06682000ff075838417c09b,8,0x22c44730a22937026d64d58a5d94bd⟩,
⟨5848,0x6c8849421d0fb078035010007f03e01d60e106f83601920a90500274136099,34,0x64593b723380704a1b903e238e3d048b1147e22ee4d58a5516bf2d745310752801500265aa47ec15ef1c8a3bc49848c9c19783774b5516ac29825af0b6016c5⟩,
⟨5848,0x6c884940f807583841920b10548274136099,53,0x10ac129c48307718e3b287a50dc8ce1176191e5b60a5016bf2d74531053b88d52612327065e15ea2bda58f0b3496872c2057b08ca96991c8a5b5caf795e909ce3774b5516ac29825af0b6016c50aa25a7c7ce90c21fb029d88828a7114f028a89c192f5⟩,
⟨448,0xd9109281f00eb07082c4132058,49,0x11c7286e45888ce0c83191632309e890532db05b5882596d52c2c57bcb3495ec2bd23e7427390c20b7c07007528ddd2d545ab0a6096bc2d805b1495992cc26ac3f60b5f96ba298844142a892f514e229dc53b0a2a27064c2464e0cbc⟩,
⟨5845,0x5e00fa07903b0160082038,3,0x25c06bb8a64⟩,
⟨5849,0xdd588c02000eb070830417807903b0160082038,17,0xa6812e050d86be146a26c851d49ae8db32daa52f0a5d14bd2b645b48b4c969f⟩,
⟨5849,0x3757b7d11804001f00eb070830417c0bc03c8160082037,12,0x26e424e86bf16d92d3e52f0a5d94bd2d7e5ae8a6208dd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨5850,0x8742000ff07583841a80be,8,0x28d850c49b8136c297852eca5e969a⟩,
⟨448,0x9281f00eb07082c4132058,51,0x1d143980d5f15ae25bc46b8a651b6e5b68b4a13641b665b546bf10da1c8c39107a010c421943a947640fa01f3a3720b0f15ee2db256c8b690d902d985b2c0e00fd8297452f443d910525ea29c453c0a7714ec4e0c98488dd11aa327065e0a2a⟩,
⟨5849,0x1b2312507f83300f8075835c1620a804b021c0b8018,18,0x3a4872e2d685ab026e151614d05b486c816cc10f6441464e0cbc14e229d85151383⟩,
⟨5849,0x24a0fe83f81f00eb07082c4132095,44,0xb7c5ab097714c115ac5af0b6016c52db2316c647947e289a43687230e441e803a9476416682d345a086e4161e2bdc5a60b4a16991fb052a8a6211050aa24bd45388a7814ec28a89c19309193832f086510c2⟩,
⟨5851,0x353824a11883e01d60b1053026410e01d,19,0x4bb856b04dd1d905848af714c4220a15445388a2a27063a949848c9c19785ab0a6096bc⟩,
⟨5851,0x6a7049421d07f03e01ee0eb07082c4132095,33,0x11822806323c64616692cbc5b6ca28947e289a252ca55110514e228a846a9309193832f0862138b2db24e0c97a90d02d04370c7ec05be2d585304b5e10c2⟩,
⟨5851,0x353824a10e83f81f00eb07082c4132095,45,0x3cb1e6402c056b05ce1a2a4bb83980f4002783bc477b8e460dd44368b6d85be2d545ab0a6096bc25664b30a5014c410f644145388a7814ec4e0c46e88d51454432886210c22c3200487528dc31fb04c2464e0cbc⟩,
⟨5852,0xd6489281fc0fc07c03ac16209c,34,0x1ef03cb0b7c5aa8b56072e24b242386a60d0a0c5e1d2449a09c411e655285328db31b6e5b486af8d902d9835b8b6294a0295421ec9c188dd11aa327065e0a2a⟩,
⟨5849,0x12503f81f00eb07082c4132095,31,0x4bb87220ad61e803b207528dc92d5216f8b5516ac2bd25304b6d96bc2d805b709c596d91fb0531088292f514e228a89c19309193832f086810c2⟩,
⟨5851,0xd4e09283300f807582c413201d,21,0x12ee1c882b587a00ec81d4a3724b5496aa2d585304b5e0fd8298844145388a2a27064c2464e0cbc⟩,
⟨1244,0x6b243300eb06c02e016e0a805002640fa07902c810405001d,18,0x57a85df15ae13707640ea51b925aa4b5516ac0e5c1cc07ec05512a2c5b48b6616c5⟩,
⟨1244,0x24a0cc03f01f00eb05882640b201d,37,0xbd30bbe2fac51b88ea1a14353092c84dc0e9256c86bb8a641b665b486af8d902d9835b8b6296c02db6175469914a0295452f043d910514e229d8515138311aa4c2464e0cbc⟩,
⟨1244,0x9281f00eb07082c4132095,44,0x2861cb8b628e442d802b5c7a016bd2d783b20752928e1b92004cb5616a90b7c16f026e138b2d2857a4b6d16d92184431086812b325984d587ec16ad298021ec88292f514e229e051513832612327065e01c0⟩,
⟨5849,0x6d4b64797712507f01d60e105401e406001c,12,0xe921cb853396ac0b785aa8b5694c01454327065e16cc⟩,
⟨5853,0x1b52d9189281d607902c80c0052005,19,0x154229826c18561e6c3a4812d294052a89c1930911ba235464e0cbc145454c0b6916cc⟩,
⟨5854,0x6eac3fc10007e03ac17c08003c81a0070037,6,0x9b90d7e126825e4a5d94bd⟩,
⟨5849,0x6d4b64624a0ff07f03e0100075838417c0a803c816406001c,30,0xa1093d11a982b5c6850afb1a2a5b7853391950b7c5ab0398072e2dba004cb5496d91fb05280a5514ba29764e0c46e88d5193832f051516cc⟩,
⟨5855,0x6a744941fe0fe07c01f00eb07082c40b201c,47,0x3320499081f086025e01e58b471af816f0a069364234a5b786850a5e1a98496484116d92b645694b690d5d1abe3640b660d6e2d8a5b0069914a0295452f0a5d14bd2d5a530043d92f514f029dc9c188dd11aa327065e0a2a⟩,
⟨5849,0x1b52d9189283fc1fc0f803ac1c20b103c81a40b201c,11,0x353092c8d0a2db25280a55087b25ea29e05151383⟩,
⟨2641,0xd9189283fc1fc0f803e01d60e10588164038018,37,0x5b32afa2d74abb89bf09bc29446b10c3d18182fd46af96d915f65b786bb89c42b7e299c6d996d21b205b3097a8a7811ba235464e0cbc145446542df16ac29825af0b6f9383⟩,
⟨2663,0x1e008003841b00cd064828013a060,3,0x322c9e5919a⟩,
⟨5849,0x3645a9c118067033210007583841b00c105e028013a09904a01e40d2059,29,0x143723383f907f30ffb2da6299c71d8e4515ac2bec68a92b3294032f0b5f96ba298858f0b348dc92d525aa8b5614c12d783f60ae995ea⟩,
⟨5848,0x24a07c03ac1c20d106482c413201c,36,0x2db0414c2dd93d1212a4acc9660a771f3616f8ae995ea2c2c57b074a8dc92d525aa8b5614c12d785b7c528969f2d325a047ce84dc1fb029d88828a7114544e0c0e00551⟩,
⟨5848,0x12503e01d60e106482c413201c,37,0xf0b1ed650d89d2119c2340322cb6c0a671c8a5280a5e0cbc25ea58c0b1e16690b7c3724b5496aa2d585304b5e16df2d3e5a64b408f9d09b829d88828a7114544e0c0e00fd8⟩,
⟨318,0x37521fe0b804001f80f007582f8100079034013409203801b80c0052005,19,0x2d884138db2199e04f80940adb1a945b38a6996de294052a8a5e16c22d7e5ae8a62012d⟩,
⟨318,0x12503e01d60e105882640f201c,59,0x29b4a98013e2b4254b00a096d92d8421ec97a8a7814ee237446a8c9c19783e6c8ca80131d2a3724b5496aa1ab635b0b5f96ba29785b34a628ad6298842385a016482d8a1cc084116d62db029442a885be2d585304b5e16df2d3e5a64b408f9d09b83f6053b110514e228a89c181c0⟩,
⟨318,0x9281f00eb07082c413201c,45,0xadb1044297c3bb8db31a965b386c78d8e027c1cc05a0108e21042b58b6b16d82d8a29448ca85be2d585304b5e16df29785b08b5f96ba298821ec2a881c02c905a04b4c969f1f3a13707ec0a76220a29c45151383⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2641,0x34dc24a07e03e01e00eb03c0080022005,18,0x570a5f1b66352c6c78d8e25664b309ab14bc2d845afcb5d14c41454235464e0cbc⟩,
⟨5846,0x1ba912504741f80f807581e40ec068,20,0x1af225e0ad70db214da5b48a89151629785b34a6296c22d7e5ae8a6208dd11aa327065e0a2a⟩,
⟨4846,0x6a704941fc0f403e01d60b104c816409201d,56,0x14c825e46d98af706145b5857d8a511ab611809c586bf243c35f870e80d91e8201bc1ef0ef11c883a9400913c907965aa8b080dc324b24208b5615ec2bd24bb8a6096db2d783f60a5014aa29785b34a6296bf2d7453109c192f52612237446a8c9c197817545150b13⟩,
⟨5848,0x3757b7d11804001f00eb06d02f817808003c81a0070037,18,0x49d097826d835f0a1b136426ba5b78a5e14ba297a5afcb5d14c42d325a7cad916d2⟩,
⟨4846,0x24a11803e01d60b104c816409201d,28,0x26ba50d86d98a6814c85b6057d8c441b205b30b658af82d8a5b0097714bc25ea29e053b938311ba235464e0cbc145459bcb4c969f⟩,
⟨2664,0x9281d60d7058826412808103c81d00d001d,36,0x1b2114c09680120e60370c92c8db62bd23528b6496be214429a09b610ed2d845afcb5d14c425ea29e046a9309193832f0b4f8f9d1fb029d88828a712706299452f0a2a⟩,
⟨5849,0xdd509281d60b103c81c00d001d,22,0x5a001307965aa42e716aa0e605ab092c908e29823528b5f0fd82d7e5ae8a62087b2706235464e0cbc⟩,
⟨2664,0x12503e01d60e10588264102079,31,0x50d89ae946c26e036cc6db96d914d030a46158a6414bc2994a5e14bb297a4bd453c0a7703805a64b4f8f9d09b83f6053b110514e228a89c1813e⟩,
⟨5855,0xdd588c02000eb07082f817808003c81a0070037,18,0x6db936c127050d84bc146a1af851d49b2135d2dbc52f0a5d14bd2d325a7cad916d2⟩,
⟨5856,0x9283c019e0a003ac1c20de0588270134096040012003c010,22,0x84a8ad707964a3840105f81918435495992cc26ac530043d910525ea29c453c0a2a2706235464e0cbc⟩,
⟨5856,0x375624a07c03ac1d00e106b82c4132080,54,0x7998e3e15ae0f2c94708020bf0471c9e096e007bc45642e2862f1b8657bcafd88f32bd236dc851136c21da514495992cc26ac530043d92f514f04c2446e88d5193832f0b1e16692d3e17902ea92ee027c3e7426e0fd814ec44145388a2a27060700aa516d2⟩,
⟨5857,0xd3787c02000eb07081e40d2048,15,0x4f44a100d4f1a145264b628d5f2d802b5cb5e8d6a2d785280a550d15⟩,
⟨5858,0xdd5e9b83f81e008003ac1c20df06c03441920a0040010406e01d,23,0x3530b6280ad07bc4b9c6d983cb28ea4f4484a942525664b309ab14ba297a5b4800996a92d545ab0a608fd8⟩,
⟨5858,0xdd5e9b846010007583a01c20df06c03581920a0040010406e01d,17,0x1436275851a47840c8b2dc452f065e163c2cd25a646e496a92d545ab0a608fd8⟩,
⟨5859,0x34dc24a07c03ac1900b104001e40d2048,15,0x1cc03a492591abe35306b716c52d80343856b14c410f64e0c64e0cbc⟩,
⟨5856,0xdd589281f00eb07082c4132079,40,0x796027484a8c5b1918323cb7116e300265aa4b5516ac29825b84b700d152dbe5458b6912f514f029dc46e88d5193832f0b34968125dc04f87ce84dc1fb029d88828a7114544e0c0e00a68⟩,
⟨5858,0x6ea81f00eb06082c40f2069,12,0x24b235283980d0b0f3c5af8b6714d329785afcb5d14c4⟩,
⟨5860,0x375224a0ff07802000fc07c03ac1c20de06c02f81400790340074022005,14,0x49c0db62dac545804e8c5b191e4dc0a5d94bd1454235464e0cbc⟩,
⟨5846,0xdd4892823a0fc07c03ac10007903881a003a011,10,0x1f109e72a905b58a8a08dd11aa327065e0a2a⟩,
⟨5860,0xdd509283fc1fc0f006d81f00eb07082c415209604001e40b201d,65,0x82c173856946678db119ce35e46be0b8c146e50505e48bd219162fac62d8309013a5b58b720a572da801bc1ef03cb1de24208a5014aa2d9a531443d910525ea29c453c0a7714ec28a846a9309193832f0b6496c22d8a5b38a6994bc2d7e5ae8a620ddd2d98036400996a92d545ab0a6096be1fb05b64b711383⟩,
⟨2664,0x9281f00eb07082c4132079,56,0x28d250d86460c8b18f438ec84a96d320f8414cb720d542db25b88b0b16191d4a3914af615e91bba2b58b6d96aa2d805ab0b6294c12d985af8b700a6825664b30a5014bc29884bd49848c9c197858f0b3496992d3e4bb809f0f9d09b83f6053b110514e228a89c181c0⟩,
⟨318,0x4940f80758384162099,49,0x1436275851a47840e3b1918322c83e109521040f2c72296aa1b865ab097395ec2bd2530456b16db2d785b00b628d8f1b2029a0977013e2d3259a4b1e0f9d09b807007ec14a0297832f0b6116bf2d74531088292f514e229d85151383⟩,
⟨448,0x1babca409281f20eb058826412201d,58,0x6a86de19a204d834d07961a985b14b60012d2d781cb894716b40bf017145348db311e64d246db93192d2a39e0b4d168e2bd457a47a00e3e1d4a03646e4801325664b309ab0fd8294052a8a5d087b220a29c498488dd11aa327065e15302a945b482f205d5145442088471383⟩,
⟨1244,0x24a075836014009f04e0264122088,10,0x73c0dc32bd23d0087513561fb04c2464e0cbc⟩,
⟨448,0xdd589281f20eb058826412201d,45,0xd7f14c0297c40104dc1efc2b5c16a87961a985b14b6016bc0e5c0bcc94716ac2d9e5aa8a5f96a90380423884112b325984d58a5014aa298021ec8828a7127064c2446e88d5193832f05150d972a605528b6905e4⟩,
⟨1244,0x359224a07582040f0071,8,0x1afe298052f8a2a27064c2464e0cbc⟩,
⟨2664,0x4001f20f10758384192099,7,0x5a006e394201dc44fa89e88fd8⟩,
⟨4846,0x33a224a09404001f20eb0708264102030,32,0x3aa000014f81430f282b5c5340d4c09b81cb841d8d322612237446a8c9c197828a86cb96b405e65af4a4c96c52d805af0947135625664b30a5014aa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5849,0xce889281e20eb07082c4132005,18,0xa18ad70e5c29a092c887b14544e0c97a813e2d7a5b14b6016bc251c4d5895992cc⟩,
⟨5851,0x1babcbb89281d60e1058826411001d,67,0x20cc5860add13282b5c06b0e281a98414cb6c8b8d01b236dc6c10e6200244c64b4616162c205a547cb8dc32d3457b4af615ea2bd23d007ec14a0295444145388a7814ec4e0c46e8d970baa0700b5a16c52d805af0947135625664b30875080225dc5ab0b551530027c4bd443d8a2a11aa53002f2154a2da44c2464e0cbc⟩,
⟨5856,0x1b2312503e41d609004301c406001d,13,0x3de0c880f286e40dc91fb05aacb5694c014544e0c64e0cbc⟩,
⟨5860,0x67441d6099044821c082030,14,0xa18ad70e5c391472200122d7a5b14b6016bc251c4d5895992cc⟩,
⟨5851,0xdd5e5dc4940eb07082c413201d,25,0xdc114d049646a615cc2dc0370cb7216db2d8a5b00b5e128e2d585aa895992cc26ac3f6043d8a2a27064bd40e0013e⟩,
⟨5856,0xdebe5d84940f107583841b80b1048022404000c,33,0xb8d2d782e083981649016e599068a8c8b19142f2410b821f1c7a392816494bb27f432f043d910525ea29c451514fc2a600f2c0098dc92d523f6092c9383⟩,
⟨5861,0x1babd9189281d60e105882640e001d,41,0x62f14d223cc6db8d8226325a54b4d15ea2bd23d00b700d4c10f64414538938311ba23546cb954a0baa0f780378ea51b924c2464e0cbc18b6027400996a91fb00f2cb6d81c0027c28a8a8b16d2⟩,
⟨4839,0x3757ac8cbb09283320eb07082c412001d,30,0x10f805417922b5864592e72ccc5a54af595ea298832f043d910525ea29c49c194fc07bc01bc62d809d00265aa47ec03cb14545458b6916c0⟩,
⟨4839,0xdd589281d60e105882640e001d,40,0xee202dc39816e01c882b587a00ec825ce5af0b6016c52dca34c8b5f96ba2988441453893832a600f780378ea51b924c2464e0cbc18b6027400996a91fb00f2cb6d81c0027c28a8a8b16d2⟩,
⟨448,0x6eac4940eb07082c413201d,29,0xe4420a63d00b0c15ee2d3e19006aa12e71d4a0f786e483cb2d525b6c0e005d525664b307ec087b220a29c451513832612327065e013e⟩,
⟨1600,0x1babcbb09281d60e10588264120089,61,0x5f3286c0f90a25062f215829a447989c4129c4c746db8db321b84c648ca92052c3257ecb4f96992d1a57b4af515e91f3a139c86105be2d58391871e8e442dc83a946e483cb2d524acc7ec14a0297821ec882855125ea29c453c0a7714ec4e0c98488dd11aa327065e0a2a027c5528b6901c0⟩,
⟨1600,0xdd589281d60e10588264120089,45,0xc8f22ee467ca1a133121da2518851104a2bd25b00b4696691b8c370cb5e0f9d2dc84a3886116ac0b785aa832012b325984d587ec14bc2d5a530043d910525ea29c453b8a7614544e0c46a9309193832f009f01c0⟩,
⟨4839,0xdd5e5dc4940eb07082c4132090,65,0xbc9191620a08cf8b0c263a2b5c86e0e281de2414c6a616d91d4a00486db96c52c2c58406e1961926324654b6015ec2bd25a7cb4c968d2cd25af079b8f9d25dc4a38b5a10c22d5816f0b550d3225664b309ab0fd8294052a8b5694c010f6441497a8a7114f029d851513832612327065e013e2a605b480e00640⟩,
⟨4846,0x19d112503ac1c20b104c824011008704001fc022005,45,0x82808562c306a60ad72d8a38a0b6010532d785b6494716b41a644acc96614a0295421ec97a8a762c205858af6168c2bda4d2498c969a2d2a57a89ab013e29745a38af48f401d4a4c2464e0cbc220a29c45151383⟩,
⟨5849,0xd91e9bc3f01a808003f01f20d806082e016e0b1054822010e08003f81a80d0011,7,0x10ac4140ad71a9838a092c887b⟩,
⟨5851,0x35921e008003841b00d0050027c13a060,3,0x46706430c8b⟩,
⟨5856,0xdd5eb244941e007e03ac1d20e1058827c13a07f,26,0x67d8cc8105820986a612ea17925b6c6ae8d6e2d8a34c8a5014bc197821ec88292f514e24e0cad296d214d236cc5150d15⟩,
⟨1600,0x6eac4940eb07082c4132090,70,0x85614b6129c43709060ef10e605af0b6016e0016e3454985915b1e5a43082df067c2d584bb83178a69138836cc47993491b6e4c64b33168c2d2a5a68b4716192bdc57acaf695ea2bd23d007528dc900260f2cb5492e70c804d587ec14bc297421ec88292f514e229e053b8a7627064c2446e88d5193832f0515013e2a605528b6901c0⟩,
⟨3885,0x4942300db04a01f20eb074838416209d04b0244052005,31,0x50d898e919c2340437064586ea212a04d89238d15294052a8a5e087b220a4bd45388a782612237446a8c9c197828a8841108e270659a4b37968d⟩,
⟨3885,0x6eaf53824a0758384162099,47,0x5043b8814f15ac5b4c79696192bd2417471f0ea51d2a3e6c7ce8dc900264308b5485be2d545ab039814c12d7834c87ec16bf2d74531043d910525ea29c453b8a7614544c2464e0cbc027c54c0b6901c0210442383201383⟩,
⟨4839,0x12503ac1d00e10588274132091,22,0x645900223403f9089116691f363e748610fd82978441497a8a7114ee29d851513832612327065e013e⟩,
⟨4846,0x6eac4940eb0740384162099,49,0xd519a21b7802a8699026c09d009687960e5c4a3800996ac2d5216f82de12e7138836cc9c212b325984d587ec14a029545ab4a60087b220a237446a8c9c197828a809f15302da407008410d4c2d8a423832013831abe35b8b600f2d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨5856,0x1bd7d91e9bf29024a07c83ac1920b104c81c40d0029,30,0x6a866f1b041910b4a805519a257b8af506de04e81a687640136025a37240098fd810f6441453893832612237446a8c9c197828a86cb9530⟩,
⟨5856,0x6eaf3a224a0758384162099,57,0xb7b1698370c5a387482bd24174b4f96992c9c41707cd8f9d218416f0b5496e0212a2b5c16a872e05e64a3895992cc26ac3f60a5d93fa2d5a530043d910514e229dc53b08dd11aa327065e0a2a2a605b480e0108209b83530b62908e0c804e0cb600f2d1b2e04f868a92ee⟩,
⟨448,0x375624a0758384162099,44,0x16f62d304111095168e491c82e966f2c9c3e6c7ce8dc922224308b5485be2d545ab0b700d1525dc13706a616c52d803cb484710820c8007007ec14a0295452ec9fd087b220a29c453b8a7614544e0c6cb813e⟩,
⟨1600,0x8c02000eb07083601a00c90500274110087,15,0x3c2c7b594362748467053394a0297858c0b1e14691918322c65e1669⟩,
⟨3885,0x49423007803ac1c20c905882a0132068,52,0x223450d84a7131d21b81ba809e064028d23230645909520a6585890296192bd857a8af48ec81c8a4acc96614a02978441497a8a7114f029dc53b138311ba2354515013e00265aa47ec0ea51bba5aa8b5614c12d7c5b300e01309193832f0b34968d⟩,
⟨3885,0x24a11803ac1c20b105402640e2068,42,0x82992e72c2c16f8af605ce1d9a053c9238ad61e5a5a34b3792b325985280a5514c4220a4bd45388a7614544e0c46a8c9c197804f8b6016c51bba5b3000996a92d545ab0a608fd80e605af80e00d54⟩,
⟨3885,0x12503ac1c20b105402640e2068,24,0x1c7c414c7a016182bdc3cb46aa12b3259844145388a2a27063a946ee96aa2d585304b5f16cc03804c2464e0cbc⟩,
⟨3885,0x9281d60e105882a0132068,65,0x1436238e46706460c8b25d44c2c8ad867c0c5e23cc53489c41b6c36c898c91952d3e5a64b348f9d209643082df05ce2a6002dc0a203cb14d042386a50f2d0e6052f043d910525ea29c453b8a762706237446a8a2a027c5b24b6116bf2d74531000996a91fb03a946ee96aa2d585304b5f16cc03804c2464e0cbc⟩,
⟨4839,0x24a11603e41ee0e905902c4152094,7,0x42b0a5b120c14ee29d85151383⟩,
⟨4846,0x7e03500f907403841b00c105b82a4110087,2,0x90c0e1d⟩,
⟨3885,0x4940eb07082c4132068,71,0x20b46d90db629f808681ef006f0b7c430897392ee0856015056b1349129c38a098c90dc2d185840b4a969a2d1c5864af695ec2bd457a47a00d4a07963bc4722125921043cb49ab14ba10f6441497a8a7114f029d8515138311aa04f86b696c92d845afcb5d14c42d805b1400996a91fb03a946ee96aa2d585304b5f16cc03804c2464e0cbc⟩,
⟨4839,0x1f20e807083601820b70548280132087,8,0x2c204bb8af6168d1e803b007220ea5⟩,
⟨318,0x24a0758384162099,33,0xa6815ac35283bb87970e604b9c68a8f2d1bba5aa8b6016ac2d9c5b14a6094d32d985af80e0013e29785afcb5d14c4220a4bd45388a2a27064c2464e0cbc⟩,
⟨448,0x4940eb05882640d2029,69,0xfe421a016f899e0ffb01385a30afb15d3168c50d8af715ed2bd44f301e58db31c763b207228ee2211c4348769138415ac35306c801430f2c1e6c95994a0295421ec88292f514e229dc53b0a2a2706521c6ae8c6c29785b0064c15162da45b3064b96bf2d7453100098ea51b925aa4b5516ac2982325809f0fd82612327065e0d15⟩,
⟨448,0x24a07582c4132069,43,0x38a0b080ad61b2057b05860d0a2d1a3d006a60ec01c88496439801c01a2a5280a55110525ea29c453b0a2a2706521c64b96bf2d745310b600c981d4a3724b5496aa2d58530464b013e1fb04c2464e0cbc⟩,
⟨3885,0x36fdb52d91ea734dc1fe0fe07e035010007c83ac1b00c105c02dc15208803881a006e011,25,0x8e819a0264c0c400cb15ac36dc6c10e282632365c9ab14a029545310ae316d22d98004c6e496a92d545ab0a608fd8⟩,
⟨3885,0x24a07582c4152099,56,0x14ae5b7852f0d901e5a5a30b0816952d345864af695ec2bd457a47a00d4c07963bc472212592104441497a8a7114f029d89c188dd11aa28a8a438d5d18d852f0b600c982b645b48b660c972d7e5ae8a620ea51b925aa4b5516ac2982325809f0fd82612327065e01c0⟩,
⟨318,0x12503ac162099,68,0x1b0433b406a845d1332264c3f407c006345a546a615ea211c334002800551d901b3036f03cb0d3209d056b0136016e04b40a187301e5a07006e480132d525aa8a9816ac2da45b00a608d5d2d98326064b0c6c192e521c09f08dd261223545388c9c270628a869912b325984d587ec14a0295452f065e16bf2d74531043d9105⟩,
⟨448,0x36a5b2307581f40e206801b80c0052005,14,0x3548ce319d00170668026c0d321d84a5014aa2a605b48b66012d⟩,
⟨3885,0x6f5c0fa0710340194088024,3,0x1aa46718ce8⟩,
⟨5856,0xda96c8f4800eb03f81f40e206801c00c0052005,21,0x7c00fae1fa041d06cd19f63340796805c04d804d895992cc294052a8a9815a52da45b300968d53⟩,
⟨5861,0x6f5f4819d0133092c39c0eb064824410e07f03e81d00e206803380f0060029,41,0xbca238617702fc05a81378302c2ff89e60d900d94366902f1e14397c1c88aaf0fd0504c5c787c016501f5c5b1083a19f64acc96614bb297a4fe865e16bf2d745310adf8c46179220b86a995a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2094,0x36a5b23d4e03ac1820b7058826412208703c01c40d0029,46,0x5cf8b8f10742ca0671818f19a05b944c1897a2dc02b5857308d5038020b86a98db726323608b4f964e1c08380c71f1356294052a8a5e94c4197821ec882915622400048ad296d22d9852f8a38911729825af009f0d90⟩,
⟨203,0x1b52d91ea701d60c105b82c415009904381e00e2068,27,0x2b580658e452d2a3850b0a1053079620b86ae8d68297853100090d54297c4a4839592cc25665ab0a38911729825af009f0d90⟩,
⟨2094,0x66884961b108003e41e00eb07083681b00b70540280132087,11,0x491c722930b2cd83850b0c1615294052a8a5e1120⟩,
⟨203,0xd91ea701d60c105b82c415009904381e00e2068,42,0x81f0f2422ae32306408640212a491caf7930b2cde59a4af595e91c0613a871f1053105c4e20a4380cb1b204acc9661356294052a8a5e0cbc220a15448ab11201d4a3550b561471222e5304b5e013e⟩,
⟨2094,0xda988c033417807583a01b40d8064828013609104401e40d0038,10,0xb698c811b7a42544bb94871abe4d58a5e0cbc⟩,
⟨3432,0x92c4481e00ef07201d60e807083601aa0c90500244110087,12,0x2310321479213ac273639987b70f33212a4acc65e0e92⟩,
⟨203,0x6c8f5380eb06082dc1620a804c821c0e2068,64,0x26ba4d986d98dbd03801d2446a8dfe193035a041714361c76492caf796992cde59a4b31963c2bd657a470184e509d40b2456b03cb04d80b5005a076a1b2e032c096911728e21cac94914c12d784acc9661356294052a8a5e14c4197821ec882855122ac0bac2b3013e2240004875295302b645b48b660d54⟩,
⟨2094,0xf003841b60d80680280136060,3,0x32248bb9176⟩,
⟨5861,0x19907583841b00d406483041500a004d8244110087,23,0x32049d193881ed641f07858e3b286c4d58a5014bc2bdc57bcaf4962c2bd458e8af6082e212a5998af58cbc⟩,
⟨4220,0x12586641d60e106c03241820a80500244110087,24,0x207c3c908ab8c8c0c8031e89c4107c1ad05b94417109525664d5865e11562bdc57bcb2f95e92c7457b0b3315eb⟩,
⟨5861,0x4600f907903a01c20da06c03041700b7,2,0x9859388⟩,
⟨5862,0xd6487803341900c604001d60da06c03541a00a004d8244110087,11,0x39708ab8f25233e323064592b326ac326065e1441⟩,
⟨5863,0x6eac4961f60db04041f00eb07083581900c105b82c415009603c81c40d0005,22,0x56b872b15cc04e841286ea11aa230449a144d27124e289730dbd25664b30a5514bd197821eca9816d2⟩,
⟨5863,0x6eaf53a0eb06d03541820b705882a013209104381e40e2068,44,0x1aa036cc4110ecc17924e605a396e618f45b9ca20887b22ac0048b0c95ef2d0457a4ae9962c2bd45784b3315eb2dca491c83e013e29403550b3695ec295457b87a00e3e222c3a9464c16c01978448088294bc⟩,
⟨2893,0x1b23d4e892c3800eb06883041700b705002440f20710340140060005,24,0x262a36dc8ee882b1b662e705a68cd003202e345a3909b21325280a5514bd2b4a5b48b660c981978357c6b716c0⟩,
⟨2893,0x1b23d4e892c4601e00e006682000eb06d035c1820b805b82c414009103c81c40d0005,19,0x2e7c4158b8d1b6e5060a290c8c169a2ee89ab087b220a4558ad296d22d983260b600cbc⟩,
⟨2893,0xd9183ac1b40c105b82c4150099048821c0e2068,53,0x16e00ed41caca5f0ad715cc209446a89341b6636dc9c4938a1b7a2d34a1b16e71b205b9495992cc297852f443d912000245b306af8d6e2bdc57bcaf496292bda5998af5924720f804f8a500d542cda57b07a00e3e220a445864c16c0019632f075294aa⟩,
⟨2893,0x6c8c1d60c105b82c4150099048821c0e2068,26,0x5a38822271236f484c8bc9191e20b88bb9176169a5998af58f401c7c21ec8829156027c3a94b66111619305b000658cbc⟩,
⟨3002,0x3757a9d0f007381d60db06303041620a004d82380e2068,14,0x412138a1b7a2f245c40c8f105c45dc8bb087b220a3260b600cbc⟩,
⟨203,0x36460eb06082dc1620a804c821c0e2068,36,0x237240788ab8bba1c7a39288610f401d2a59a0af596492bde57ecb0c16172c2a584c8298b4d222c3260b6000cb1aa84acc9661356297832f08829156027c448075296cc⟩,
⟨2893,0xd6488b41c20da06c03041740b704d826411c087,14,0x81211c72372455ca1c10c221883a54af995ed2bfe44807529116⟩,
⟨3002,0xd91eb244961fc0fc07c03d01c008003c41d60e106d03201820b7054026412a068,27,0x4ff8a0988d5280a505849a14201b2a49206c80db726144c546d9943814384e2c86210cc21a05280a5514bd22402a00b661116⟩,
⟨5863,0x6c8c46010007f03f01e20eb07083681a20b70588264100068,13,0x8d512684ff86c8141322445014a0b12ea297852f409f16cc⟩,
⟨5864,0xd91ea7446021d0fc07c03d01e00db04001fc0fc07883ac1c20da06b832016e0b1054029814009904382000d003e,39,0x275c5ce893319a0063c5c688c026002d1ca0c145318c649206408c8c28425b9c9ab14a0295452f0a5d14bb197844148ab013e2240004875295c62da4357c6b716c02bde36dc6d996cc⟩,
⟨5864,0xd91ea7446021d0fc07c03d01e00db04001fc0fc07883ac1c20da06b832018c0b705882a014c0a004c821c0d003e,40,0x13ac2e744998cd0031e2e345a3941818c6320487388c026004ba898e930b1b2036806ca96e826ac5280a5514bc197844148ab013e2240004875295c62da4357c6b716c02bde36dc6d996cc⟩,
⟨5864,0x6c8f53a1e007583841b40c105f82dc1620a804c822410e068,45,0x14051ff6322c7f2919f2dd046548ab91b925c84c544f512b3197842387250e462c3a3e747cd8fd82bde57a4ae995ea1d2a2ee8b40166e2c525a60b460b4d1c7a45589ab0e452d804ba06a600cb027c441488b1120⟩,
⟨5865,0x5f80fe07d03b01b80bc03e,3,0x36804eb89d6⟩,
⟨2893,0x3647a9d0f003ac1c20da06082dc1620a804c822410e068,77,0xad7154c1cac36402800dc02370b748b9d19a0063c5a38c8125d44c2c5c6947e1afc36dc8e18c63117e3b9c8e610241b664bfc8ab91dd14384344b7415ef2bf657a474a8f9d17745a18b40166e2c525a60b46161d169a39147230e3d05924acc96613561fb05280a5514bc197821ec882915622402a0009f00121d4a54c0ae316d22d984ba06a600cb222c357c6b716c0⟩,
⟨3002,0x4001fc0f707883ac1c20df06d02dc1620a004f8264110087,27,0x23549ff094b190238089750a68261651f8a5514bc297a32f0b1b16871c06455809f1356224057bcaf48f40220a3a94a0991c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5863,0x364623008003f81f80f107583841b40d105b82c4132068,9,0xd901b2a4488b7392ea297836dc6d996cc⟩,
⟨5864,0x11804001fc0f907b83c41d60e106f837416e0b10500264110087,15,0x46708ab943617744c749ab14bc22ee455809f15ef2bd23d008828ea5⟩,
⟨5864,0x36460fe07883ac1c20df068030416e0b104c822010e078,41,0x8d527fc2528a0981ca143850608e393691b10451cb740d90297a2a00847001500243844af515ec2d1a57606459669190257bcaf48f401d4a32f0a5e12e81c06441488b1356224645dc8ab013e⟩,
⟨5863,0x36460fe07e03c41d60e106f830416e0b104c822010e068,39,0x23547188934249036546cb96e81902322ca1096e71b665280a5514bc297452ec65e0db72d98496497416302c7859a4b3796811c064d58891917722ac04f8af795e91e80441488b0ea5⟩,
⟨5863,0x1b2307f03c41d60e106f830416e0b104c822010e068,21,0x11b922ae47748d296e72bde5a64af48e111c063d009ab14bc220a45dc8ab013e224644589740ea5⟩,
⟨5864,0x36462300cd03c41d60e106f830416e0b104c822410e068,50,0x8ab919f238650605a314131902322c59412ea11aa021c985876108f4364013600b4025a0f2c395929215ac5af05a692b325984d58a5e14bd19785ae8a62087b220a45dc8ab013e22464458a9816d22d98423892c92e800240b247229669⟩,
⟨5866,0xd91892c46010007583841b40c805b82a0132069,18,0x6af8d6e0f365b003958ad62dc22c3c6c811221a2a4acc96614a0295452f0a621681⟩,
⟨2893,0xd9188c01e20eb070837c1820b70588264112087,36,0x286c4c286c810c421a002d074a83cb2bd61cac94915f12d785ba05a696ea2d1a59a495992cc297821ec882917722ac04f889191162a605b48b66108e24b24ba00090e45⟩,
⟨5864,0x8c42000eb06d03601820b7050026c132040,11,0x46e48ab8a1c218443307ce962a2be84d587ec1123⟩,
⟨5867,0xd91892c46010007883ac1c20da05b82a0132069,5,0x13d128405ba868a9681⟩,
⟨2893,0x36460f107583841be0c105b82c4132087,21,0x10d122ae57bc98a91cc2bd25b9c7a00b4d1d4a4d58b7596e8222c2a0088292e824b245dc8ab013e⟩,
⟨2893,0x1b2307883ac1c20df06082dc162099,38,0x3b50d90050229a03970dc105925ab07a412922d5457a4ae616a91b8637245a696eb2dd04ba092c908e1a644acc9660fd8298021ec882917722ac448c540013e222c54c0b6916cc⟩,
⟨5863,0x6c8f4df9d111806c02000f0075836816e0b10540264112068,21,0xd9022441da892382811efc1cb88298d3225664b30a5014aa297821ec09f15302da45b30b3782c9⟩,
⟨5868,0xd9184001d60e106d030416e0b1054826410c071,45,0x11dd262a36cc6db8d501aa20a2057c0d900856448856b83ca1f1e3e248410d3229785aacb56887b2d985ba054011562c52371c62282c91e9057a46e194c0220a445889196c02d784a48b548dc91fb04acc09f12cc⟩,
⟨5863,0x6c8c2000f007583841b40c105b82c4132086,30,0x3cb16e70e5c5bb0b560f482d9e4a48b5515e92c2e52fcb548dc31b8e372495992cc1fb05280a5514c022463530b7411161500455809f1105⟩,
⟨5866,0xd9184001d60e106d030416e0b104c822410e071,10,0xb7500cb1c8a3910b7411161500455809f1105⟩,
⟨5857,0xd91892c46010007583841b40b704c81c40d2040,16,0x13e61cacb5a16e11a141e545850d902244345495992cc294052a8a5e1681⟩,
⟨5869,0x8c04521c00ce066831c18c08003ac1d00e106f83041700b705882a414009b04b022010e040,26,0x80a900f216a322ca1b0fe52192485c90f01ca0396455c70e89f625984d58a5e0cbc220a45dcb348015002458408410ef1⟩,
⟨458,0x49610007583841be0d806082dc14c09e04c8240110087,26,0x8d79414262a322c86881ca0396455c96613561978598cb3496e8150045dc8ab0015002457b0aec15ef2bd23d0088b0ea5⟩,
⟨459,0x1b2308003ac1c20df06082dc162099,41,0xee728fc4bfc93a0a1c1c0447308dc81ca2dda3bc484100cb2dc257d8ae995ef2bb05864af615ea2bd238447a016ea1d4a5b9cb4396362dd052a8a5e110522ee45588918a80027c44586a60b4d⟩,
⟨5857,0x6c8c1fc0fc07b03ac1820be05b82c41520a004c82000f2071,36,0x2c322304af48ef11d4a3b206e48ad707942b9821b08d5105024d0685128e2d6827cc8410d3225664b309ab0fd8294052a8a5e96ab2d5a530043d9105150004f86db96cc⟩,
⟨5866,0x4960eb05401e40e2069,8,0x19961cac67c0cde0f2a34c895992cc⟩,
⟨3912,0x1b2307f03f01e00eb06082dc1620a80500264100079,29,0xf7e15ae3d20829929215cc2094af496172d5223546e18dc71b9224d006596ea25664b307ec14bd298032f043d9105027c448cb660d4c⟩,
⟨459,0xd9183ac1c20df06082dc162099,25,0xe441c063720b43947e2dc23d206c8138927144b989c40dbd039635305a693561fb052a8882917722ac04f88919116⟩,
⟨2893,0x37561f60db06a02020f807303841be0c105c02dc1620a904b022010e079,12,0x1c3a345490a093421b42304a3f138927144b986de8ef1⟩,
⟨5870,0x6eaf6440f8075837c1820b705882a4132079,42,0x86d12ff28fc28708e611b903942d34a550a8021043bc47610ec329785a1c701915626ac448ca3894c12c3257a47a00e44220a445864b8cbc2d7e5ae8a620ea51bba4a48b5e16c02d8a4acc09f12cc⟩,
⟨5871,0x364424b08003f81f00eb06e83601980c105f02dc152099,41,0x144d28823b9c8c112ff22ae477450e10d129542a007788ec329785978b438e0322ac4d58891947129825864af795e91e80391088b0c9719785afcb5d14c41d4a377494916bc2d805b1495992cc⟩,
⟨5872,0x6c8833418e08803ac1ba0da068829814009e04d8264120087018006c022005,25,0x10331cb24f3456b0054286e08488ce05f822ae4b309ab14c12d785b005e48071168c500c64b8cbc2d7e5b14b5d14c4⟩,
⟨5871,0x6c8822010007c03ac1bc0c105b82c4152099,47,0x5bbc9b811b92de0500c6460c8f297652f443d856600265aa47ec10821de20ed43cf96692d3e380c8ab1356224651c4a6095d82bde57a47a00e44220a445864b8cbc2d7e5ae8a620ea51bba4a48b5e16c02d8a4acc09f12cc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5873,0xdebed4364424b07583441820b705882000fa07902780a003a00e,50,0x1fb888d0dbc1bc8667845b0fa42d8446f0b4611aa4f2c9e909bb15ac15d002a0058010008405e494a0295452f4b61087b0acc325c65e16bf2d745310a5f14fc2b7e35dc06c806f076a530400996a925245af0b6016c525664b307ec05d6⟩,
⟨5874,0xd64072038811007583741a00cc06302c411004f0088038018005,13,0x5415ac08407b5842e27482d18a5016ba298821ec88296c0⟩,
⟨2213,0x1babd9169003d019908083c01d60c806082a413e096044021c0f205a,15,0x24b857a08a515ac4f24a5014aa2d805b149c40c9719785afcb5d14c4⟩,
⟨2213,0x1babda86c884961e80f0072038819908083ac1bc0c105b82c41520a004f8258110079,52,0x11aa2ca049a0b6c1a2a3dac7b888a52de43224b78806f1718504c73303950b503b98812061f297a4414a5f0c461bba004cb54929225664b307ec1259076a1e7ca6096bc2d805b14a7e16d22bf657a46de92e6271436cc9c48c9719785afcb5d14c4⟩,
⟨5873,0x4cc24b0f007203880eb07083781b00c90500274110087,6,0x718919a19124f48a5e8cbc⟩,
⟨5874,0x6eac4961f60f007203881a80cc83f81f80f807583841bc0d806482f81700b7054828013a096044021c100079,14,0x86d144d242838ec70e8d1512682354b7894a029543bc4b0c95e9⟩,
⟨2213,0x1b2208083ac1bc0c105b82c4152099,59,0x24b857a08a715ac4f24b791157114a36389c4938a25cc4e206de94a0295431187610d4a1a9e35746b614bc1a9627cc54016c224b258c0b1e16692cde5a1c701915626ac448ca3894c12bde57a47a00e44220a445864b8cbc2d7e5ae8a620ea51bba4a48b5e16c02d8a4acc09f12cc⟩,
⟨2213,0xd9103ac1bc0c105b82c4152099,58,0x82c0ee6237238a0b7814032dde323064788a510f6159800996a91fb042087788ec229780ed43cf96522cd25a34701915626ac448ca3894fc2da435284f994c115004964afd95d82bde57a47a00e44220a445864b8cbc2d7e5ae8a620ea51bba4a48b5e16c02d8a4acc09f12cc⟩,
⟨2893,0x1babdbe87d836c1a808083ac1c20df06082e016e0b10548258110087,8,0x1b1c2d349c414aa29785afcb5d14c4⟩,
⟨2213,0x6c881d60c105b82c4152099,54,0xb770d4624e83808b7681ca169a2294afb15d32bde5760b0c96872c6c57b0af515e91c063d006a58d4a1d863b087788e4413e649648411356295452f0b61110522ac448c5401116192e32f0b5f96ba298851c4a608ea51bba4a48b5e16c02d8a4acc09f12cc⟩,
⟨2893,0x12588c033219008003d01d60e106f83601aa0c105402801380940488238110087,12,0x273042d463d0f2520f84acca500cbc2c6059a4ae995ea⟩,
⟨5869,0xfb06d81fc0fc07c03ac1be0c105f02e016e0b2058825810e07202b80a4022005,24,0x12f036546bc8c0e2dc43568ad78db21b6c5b48a96953001601ba83b090da116e51f8a55087b1ab652f0b6694c5⟩,
⟨2893,0x3644100075837c1820b7058827c132088,61,0x133117745bb41e59053169a4da497f8a1c150035b000996a91fb01cac4528e0f2d0e5a34b0c96162bd846208ee8e11239850dc60011c7186c311880f103e237252f07019356224657ec8ab1471298257bcaf48f40220a445864b8cbc2d7e5ae8a620ea51bba4a48b5e16c02d8a4acc09f12cc⟩,
⟨3002,0x22c0e606d81ec0eb06e03541a00cd05f02f01700b70590290128087,8,0x16e62d084a893ad116e42b0a5d13fa⟩,
⟨2893,0x1b22075837c1820b7058827c132088,70,0x5940b6611aa42d44a493031774380883e0f241e38414ca3f1476284e4ba09729388169a4078a099437207c470c8e391cc295452f470794bc2bda57acb1b16482d0e380c8ab1356224651c4a6095fb2c3257bcaf492052bd4528045296162bd83d008829116192e32f0b5f96ba29883a946ee92922d785b00b6292b32598462009f11b9⟩,
⟨2893,0xd9103ac1820b7058827c132088,59,0x5134a208e652244460897f92ea28064dc050e0c8c191e4ba08298e5c20482d348ee91b9231052a8a5d94bd1500229470894bc2cbc59a4b43969f1c0645589ab112328e25304afd96192bd25858af60f40220a445864b8cbc2d7e5ae8a620ea51bba4a48b5e16c02d8a4acc09f12cc⟩,
⟨3002,0x1af4d6465d83c01b007583841bc0c105882a014009d04800a403e01b,32,0x29f0006010900db02ee01c456b0be7168c4f445e4919c28063230647805325d00f2c82992b3259832f0b5f96ba298821ec88296c0025a004cb548fd8⟩,
⟨5869,0x92c4421e00e004001f80f807583841bc0d806082e016e0a40500274128091,18,0x46a894d27fc42a4a09943d2136467050e0c8c191e5280a5e8cbc15004174afb1193⟩,
⟨5870,0x24b11803e81bc0d806b833016e0b304b024411e087,7,0x23549ff094e2826439c72f8e66⟩,
⟨5871,0x1e00c803841bc0d8068028013a09b0488238110060,3,0x402478e0c89⟩,
⟨5872,0x33810107083441780b10500274128091,3,0x3f948011426⟩,
⟨3002,0xd9103ac1bc0c105b82c4132088,67,0x42a4b77143d09cc4670b778c892de05bb4b72924720ba41f08470bba295452f42a885662d5830d8623072b1c22383ca5e16692cde57d890295ea29402294b0b15ec0bf0464c861119522ae2d34af795e91e803a94b4c8e03220a445864b8cbc2d7e5ae8a62115626ac377494912b32598448ca3894c12d785b00b62813e⟩,
⟨5869,0x1b22075830416e0b104c824411e088,60,0x21522534a1e8a1c11aa4670a3b13fe1fcc504c7fb0e5f297a2a007089205232a5a645dd105d2bec57a88c990c222ae2d34af795e92dca491c83e0f401d4a5280847166f29542294701911622ac4d586ee929225664b30a3894c12d785b00b62813e192e32f0b5f96ba2988448c88294bc⟩,
⟨5870,0x8b03bc1ce0db03f81f80f807b03ac1be0da06802f81780b805b82c814809e04b025011c087,13,0x1031235e5a98a208ef712a250fc86d08b721585280a5d93fa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨326,0x1b2207583401820b70588264122088,86,0xa30af4003a036c6078be709cc42d498196ee28fc4e289730dbd191640241a88f1c1a6421ec2a896ac186c31180968e0f2bda5938b3196692d0e586490291952d322ee89cc105d2bec57a88c990c222ae2d34af795e92c605b9492394a0211c59bca550e0322ac4d58a3894c1224652f002c8ad620f83d007529116192e32f0b5f96ba1bba4414a62072b114a004cb5492922d785b00b6292b3027c4b307ec16ed⟩,
⟨326,0xd9103ac1820b70588264122088,32,0x1fcc509480101462bec57a88ab8b4d26ac51c4a6095ef2bd23d008829116192e32f0b5f96ba29883a946ee92922d785b00b6292b32598455809f0bba⟩,
⟨5869,0x9984960fa07883841be0d1,3,0x4ff8a141405⟩,
⟨326,0x6c881d60c105b82c4132088,52,0x283050dca09919c27fc322c64096ed11aa252850e01ca25d0414c0a30bba2326455c5a696162bde59a4af615e91c22380c7a01356297852f4882915622462a0088b0c9719785afcb5d14c428e253047528ddd25245af0b6016c5256604f896608a5⟩,
⟨458,0x36440eb06f834019e0c105882a0132090,36,0x25d0414c6459616233857b0b3485be1d2a3e742e590c40bf050dc8e194181fb044148919116192e32f0b5f96ba29885ab0a3894c11bba4a48b5e16c02d8a4acc09f12cc⟩,
⟨2893,0x1b2207883ac1a00cd06082dc162099,46,0x868130a1d2a50dcaf59248280e57c4a108c8b19025a34b40966f2cd25ba09741356294052a8a5e14ba297644148ab11231500445864b8cbc2d7e5ae8a6214712982229472281461bba4a48b5e16c02d8a4acc09f12cc⟩,
⟨2893,0xd9103ac1a00cd06082dc162099,38,0x80f12e61d2a3204af595ef2bf65860b0a961320a62d349ab14bc220a45588919116192e32f0b5f96ba298851c4a608ea5114a38f871e81461bba4a48b5e16c02d8a4acc09f12cc⟩,
⟨3002,0x19a20d8837c1b40d806082e816e0a6050026c132087,15,0x50f07739157218843282738e952bd657bcb0c96162c2a584c2a89123⟩,
⟨2893,0xd9103ac1be0d006082dc162099,66,0x6d801717982a94a95952a04cc02bc68a94210ec223540bb807127fc2d185a684291718504c0e514ba297652f443d8d6c188c04b439580132d523f6016483cb15ac3914b4096e825d0414c5dd0e462d584d5871f01461bba4a4896608a52566445864b8cbc2d7e5ae8a620a8028e25304b5e16c02d8a455809f1105⟩,
⟨5870,0xcd103ac1b80d80660304140099048021c02a005,13,0xffb2ba63f948c995ea0b7c3a547cd80d909004acc7ec1123⟩,
⟨2893,0x6c881d60df06082dc162099,65,0xaf7029454b8aad96d2002c006800d80872ddc05dc03888d5168c5b94b769425280a4ba85e48b4d2dd04ba08298bba1a644d58a5e14bd220a45588918a801ad8445864b8cbc2d7e5ae8b561471188c5304096872b114a004cb548fd8059239181e58e3e15ac39140a30ddd25245af0959813e25985310b6016c5⟩,
⟨3002,0xf807581c80b4050026812406e02900a0044010005,16,0x15ee0528a97155b2da4005800d001b010e34c8b5f96ba298804b40388177⟩,
⟨3002,0xd9103c41d60d106082dc162099,57,0x119c17ce16f806d80d91774323c46a966927fc2d18a0996e52dd05014a0b12ea25d052f0a5e910522ac448c5400d6c222c325c65e16bf2d745ab061b0c4628e2530400996a91fb01cac45282c9079638f856b0e45028c377494916bc256604f896614c42d805b145a68bc9⟩,
⟨5869,0xcd106c41d60e106d03601820b704d826411c087,17,0x11b922ae40782738e952bd657bcafd96182c2a584c9ab14bc0aa2448c88b0ea5⟩,
⟨326,0x36440eb06082dc162099,32,0x2cd23230b740bba25d0414cb768b4d1c7a38f80a308a51bba51c4b56129229825af088b16c0192e5b1495992cc19785afcb5d14c4220a4558540013e⟩,
⟨2213,0xdebe5d84960f807583301900a804801e40d0030,18,0x640af8168e5b006230ad72d781cb839580b400260f2cb5492b325983f60a98155c⟩,
⟨2213,0x23007883ac1c20da06082dc162099,33,0x7470e5c2b5cb5612922d5422946c816e5280a4ba89e88c8c2dd64ba092c908e1a644acc96614bc197821ec882813e224654c0b6916cc222c072c0a31669⟩,
⟨2893,0x1a6f07583841b40c105b82c415209904802180e2068,22,0x21b08d5105024d46db938927144e206de83ca2dd837246990fd8297a5aacb5694c010f604f8b660146⟩,
⟨3002,0x1a6f11804041d60e106d030416e0b1054826410e068,52,0x16502db0a098f6b18e432249e48bc817924f08a2688a711aa20a0b7089351b6e36409c4938a25cc4e206de8d3226ac5280a5514bb297a4fe865e087b22ac04f889196cc039658f0b2716692cde5a1c6a608a5028c5af072215e91d8252f088b1105⟩,
⟨5867,0x24b0fe070033410007e83ac1c20da06082e016e0a0,6,0x8dc915723ba46949ab1156⟩,
⟨2893,0xd3788c01d60e106d030416e0b10548264120068,35,0x4c646db8d901aa635404110db32dd62d1ca018bc9191e32305dd15ef2bd23b047618b4d297832f043d9105027c448cb661116039659a4b4c969f1a9822940a316bc⟩,
⟨3002,0xda96c8c4600eb07083681b00c105c02dc0e2069,7,0x3640b728d0a1a2a5280a5514bc⟩,
⟨2893,0x33a223007583841b40c105b82c4152099,13,0xb4d21044a389ab12b325982ee8b5a0d4c114a05188919105⟩,
⟨2893,0x19d111803ac1c20da06082dc162099,17,0xf481b204e249c513881b7a5b9c0658b4d17745ad08829123222c35304528146⟩,
⟨2213,0x11803ac1c20da06082dc162099,20,0x1b205b94b750d1501963724b5496aa13e65ab05a68d4c114a3f60a5e110522462a0009f0146⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2213,0x3ac1c20da06082dc162099,19,0x414c9740e441c7c5ba07018dc82c30229495992cc26ac3f60882915622462a0009f1116⟩,
⟨2874,0x6f5f4df97611883ac1c20de05c02dc1620a80500270132029,43,0x40bca098b3a280a2ca05a388d5010e1d847fc83cb20a609b071e8e4a1c7c0b243ca0ad709003d007640f9d2c30575caf70d3225664b30a5d94bd27f432f043d91052a605af07528dc9025a004cb548fd8⟩,
⟨2874,0x3ac1c20c105b82c4150099,31,0x3d206c8138925d04e289c40dbd191e59a459d072e1978441489196d22d9844580e5814628e053008d1117622ac4a38a3888a5027c4d5895992cc⟩,
⟨459,0x1d60e106082dc162099,35,0x5b84a268d9027124e2897313881b7a323cb3316822bd657a47a00d4c1c88496459d0ea51b925aa48bb147028a222940e591161fb052a8a600cbc220a455809f0146⟩,
⟨2213,0x6c8f3a00c105882a4132040,3,0x35304f99259⟩,
⟨203,0x1d60c105b82c4132071,20,0xf2c032ca5014aa290e3724b5492921fb01cac45294c1028c2a009660c96039632f0959813e⟩,
⟨2874,0x36a5b2311804001d60da05b82640d2029,7,0x3640891079b1a2a5280a5514bc⟩,
⟨2893,0x6f5c3980eb06e034019a04c0120050010005,7,0x701a88aa216782d08a5d13fa⟩,
⟨3912,0x1dc07e03e41c00dd06d02b014009b04c824011a087,6,0xaf595d41d9e3fe48c29009⟩,
⟨203,0xeb06082dc162099,63,0x4eb09cc8b341e902d345a3008715ac4ba86da93ea224436086c8047a016802bc59d16992cbc5920b1800532dd00f2c974108e1a98032c096872b114a372400996a9222e51c4b6012922982326064b1487039654c0b6916cc028c4acc9660fd8294052f0a5d13fa19785ae8a62087b220a4558540013e⟩,
⟨326,0x19d112584a01d60b605401a0060008,9,0x76105021cb8466128e1a644acc9661356⟩,
⟨459,0x19d10f004a01e20eb06e834019a0c105882640d0005,25,0xc8622f80f2ca03919a222c5b000298c962d780518397128e25664b309ab14c0197821ec882813e0196423892c92e8⟩,
⟨2874,0x674049623008003ac1ba0d806682e01500a004c8044012005,15,0x3208af78c962bd21cac7a6805305924acc9661356297832f08bb1156⟩,
⟨3912,0x674049623008003ac1c20dd06c034019a0a0,14,0x2fc11c70b9650d82df0c8c280e4668a5e0cbc2cd245d88ab16ac⟩,
⟨459,0x8c02500f107583741a00cd06082c4132005,30,0x136012d0ec21cac4670c961e902ce81e596aa222e5ab00e592b3259832f043d9105027c448c065908e24b259a468a942125d05a04a5d14bb⟩,
⟨2874,0x34dc24b09403ac16c0a803400c0022005,7,0x2bc09687610e56233895992cc⟩,
⟨5857,0x19d00f004a01e20eb06e834019e0c105882640d0005,23,0x16f82e5919f0bf050608e18c8c2d803258b5e0b3a07965aa888b96ac197821ec882813e0196423892c92e8⟩,
⟨459,0x329023009403c41d60dd0680304162099,35,0x2b5c718829f05920518397128e2dc2504c9ff01cb1a2a508495992cc26ac52e8a5d94bd10f644141758566027c4c24065925925d058c0b1e16692d02004c6e48fd8⟩,
⟨5857,0x4cc24b07d03c41c20d1,4,0x27fc504ca029416⟩,
⟨459,0x194811804a01e20eb06e8304162099,31,0x1dd859d0ad607965b0039592921aba326064b0c6c192e5b849ea01cb25664b30a5e14bd19785afcb5d14c410f604f898480cb211c49640098fd8⟩,
⟨458,0xdd508c01e20eb06e8304162099,24,0x282607289ff0c8c1e905b8488b8c9729825b30b5f14bd19785afcb5d14c4220a04f898480cb211c49649741669⟩,
⟨458,0x8c01e20eb06e8304162099,33,0xd15028c508415696e10e5c3258b5612922d540f28b5481cb2a605b480e512b3259852e8a5d94bd19785aacb5694c010f604f898480cb211c49649741681⟩,
⟨459,0x9984961e008003c41d60e106e0360182099,5,0xc8b2dc24458a5e8cbc⟩,
⟨5863,0x92c1d60e005b02a0120030,29,0x7c001621b5066800b00164004ca98076107965aa4b69072b119c4a48a5f16cc192c325ca4392b325983f60a5014aa19785afcb5d14c4⟩,
⟨5868,0xd37099849610007883ac1c20dc06c0304132090,50,0xa0993fe205e3fc88b413991438455c7228e3d1c9443108660ff909ce5910b1696491c063e74b1515d72be857b8b3296662cc859a40e59356294052e8a5d93fa0aa245588918a80222c5b84a5e96ac28e253046e496a925244acc9660fd8⟩,
⟨5868,0x34dc0f10758304162099,76,0x17a405e8b66002d2da454aca980b3a16503454a099421181e40bcb3f94312c92599cb320c8c22d028708ab85be1c7a392886210cc09ce380c7ce962a2be857b80e516ec025a372400982ad07965aa462314712d581cac94914c125664b309ab0fd8297852e8a5d93fa19785afcb5d14c4220a15448ab112315004ba088b16e12dce4964847087b2612032c09f14bd⟩,
⟨458,0x1e20eb06e8304162099,73,0xaa6051e334056c8177031e2ca068a8db3282650849c58b88205e59fcb4a96492cce5994b320c8622d0455c50e0ad71c7a392816490c2218843300090eae1c063e807ce8dc82c5457d00e5117626ac3f60a5014aa297452ec9fd0cbc220a45588918a8025d04458b7096e724b2423843d9309019604f8a5e8d5f1ad45b14b6016bc2ab85b48b5f16ec⟩,
⟨5869,0xd64866025010007883ac1a00c905c02c41500a004c824010e068,14,0x5a03cb0e5c36407a60f4d1dc43914a60087b220a04f8b628012⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨458,0xf10758304162099,71,0x1cb87a6829f05920a3c5530cd015b205dc0c78b8f168e4ff87f9139915ae5bb46d98ff926c0430886210cc00245a54b22162d1f403e746e415d72bdc3454b3296662cd232280e581ca2ab854c0b628d5f2da45b006b516be2d785bb0b7091162dce4ba092c908e25663f60a5014aa297452f49fd0cbc10f644141758566027c448c98480cb⟩,
⟨459,0x23108003ac1c20d006082c4132088,84,0x19a01b940c788291a2a2d505b1133c09302ca06a60db3260835f8a0995a52a7a5b14a3a947c205e5b48b6016952d145a68b41164c2d7c5af0b3296662cc846a063e0eab1cc01334466128e2d6820b88bb9176239651c0a288f401e9a380c95992cc26ac5280a5514bc297452eca5e93fa298032f043d91562612032c0e515ee2c483e800090dc8218827a850e10cc1f3a3f6088291162c542a0009f1123⟩,
⟨5868,0x4620f007582c4132089,8,0x20a6391071f12b3259858606e40fd8⟩,
⟨459,0x8c42000eb0708304162099,60,0x10522e7069d8cd0106606205860db31a9851d45c415a52d8a5a54b2496d22d805994b320ad72d7c5af0647899427a42f247558e60251c5ad08bb91761364072c7a00f4d1c065bb00090dc82bdc4acc96613561fb05280a5514ba297a530065e087b220a455809f11232612032c0e51116⟩,
⟨5869,0xf004001c20db06c0280136060,3,0x323c8bb9176⟩,
⟨5870,0x133092c4602210e0067833410007583841b80d80688304132087,28,0x21624da4a1b101e1438471c8b4103e1d48455c7f30b6727544ff85941428191e4d58a5e14bd22462a00b769669222c455865e15f6⟩,
⟨5871,0x2210cf06681c20de06e83681aa0c105d02c81620a404d826412c08e,7,0x40909721157223446708919116⟩,
⟨5872,0x92c3ec1dc0cf03dc1d60e806f03741b40d806a03301820b6050027c12c08e,7,0x4c1c9c211bd230440908c414aa⟩,
⟨3893,0x4001d60e106f03741980c606082c415209904b0238110087,41,0x143f235a3cd486891952184464c8ab96f021ce50d8b77923624040704a50165e2d0e5a6400a80122bd457b4afd95ef2c3e4bd8af48e102978448cb769669039644588ab013e220a32f09ab00cb⟩,
⟨3893,0x10007583841a20c10588264110087,41,0x119c286c455c7530ea41e6a414c84d8ba41742504c5c793fe28065094b7716162bde57ecaf615ea2bd2384470812b325984d58a5e14bd22464c2406581ca2dda59a40e5911622ac04f88828cbc⟩,
⟨3893,0x8003ac1c20d106082c4132088,14,0x7a595e92d5237186e18dc91e6a3f60a5e14c0220a04f88919116⟩,
⟨5871,0x3757b7d11804001e40e807083741b40d505c02040e4071,5,0xd501b663560a231441⟩,
⟨5871,0x34dfa42ce8899849623008003c01d60e807083741b40d106082e012006802d00c0022008,36,0x1052338c6c10ab319a22bd4147822b05222a285f416ef10422e3c5a3905827fc500ca5e16522d322f2461b8d6a15ae4f48a5e955c2b4a5b48b5f16cb1a985b14b6016bc⟩,
⟨5871,0x4cc24b11804001e00eb07083681a20c105c02c4112086,55,0x5160a2d0db71ab036406a98d50106636cca3a96ef16183530b6596c52d803e3c56b8d6a2d7c5af04ca16ac20a65b3c9490c4513665aa8b0b83ca297e5aa46e38dc925664b309ab0fd8294052a8a5e14ba2d565ab4a60087b220a5a34b4c8bc927a452f41648f83⟩,
⟨3893,0x4001d60e10688304162099,37,0x11822716430886210d028063a54b7716282bd657bcafd96162c285854b0990531c885bbc7c18f3525664b30891930901960728b2f16992dda59a40e5911622ac04f88828cbc⟩,
⟨5870,0x4601b108003ac1c20d80680304136099,23,0x46089c590c22188434074a8c812bd6370caf796152c264d587ec14bc22465978b4c96ed191632f0b349116⟩,
⟨5871,0x6c01d60c105882a0132089,23,0x518a9807942da41cb8b5f16ac25245aa8b548dc91efc38f88298d3225664b307ec087b027c032c0e502c9⟩,
⟨5872,0x4cc24b11804001d60e106c0340140086,26,0x8cf91572830470ca0996c027fc5af064092922be45aa46e30dc925664b309ab0fd8297852f4b7691561916323065e1669⟩,
⟨5874,0x4cc24b11806682000eb07083601a00a0,17,0x119c286c455ca0c11c328264ff86409356297852f4b7691561916323065e1669⟩,
⟨459,0x2000eb0708304162099,21,0x16ef1d823840af595f12de45bc0b770f352dda59a40e594bc197844148ab013e22464c240659116⟩,
⟨3893,0x118066c1d60da06082c4140099,12,0x2dde3b0470816161b8a57acaf915f11fb052f08829123⟩,
⟨3893,0x4600eb07083681820b10540264112087,19,0x3a5480f15eb2bf65854b098e431c7a5bbc9ab14bc220a455809f112325cc072c79a9116⟩,
⟨2104,0xd37892c1fc0fc07c03c01d60c805b02a0100030,10,0x57c0838188c5b1446616c012782b5cb5e1309⟩,
⟨5856,0xd64e9001fc0fc07803ac1900a801c00c0052005,14,0xb700d0d1b6636dc6af8d4c2d9835b8b6292b325984d58a5014aa⟩,
⟨5870,0x6c8c4cc0fe07e03e01e00eb06402000a0030,6,0x68708251a985b30a5e8cbc⟩,
⟨1905,0x358e0f003501a4092029,2,0x3ba0771⟩,
⟨2104,0x23007583841b40c105882a0132087,53,0x9161ab435286b696cc2b5e5b48a96953004d81dc414f8ad62d805b800968761188c1cac46714be298220e083e10532c2c57b07080f35002434c895992cc29785b34a6296bf2d74531043d910505d6159809f11230196072888b0dbd27104e289c481cb⟩,
⟨2104,0x11803ac1c20da06082c4150099,17,0x16ef1e9657a4b0b96a91b8c370c6e38dc910703f60a5e14c0220a04f88919116⟩,
⟨3893,0x24b07f03f01f00eb06c02e016c0a9050026410c080,17,0x93c11983e24b560f4b25245aa8af496a91b8c370c6e492b325983f60a5e14c0⟩,
⟨5856,0x32ee24b0e403f81f80f807583681b00d005b022010e080,13,0xe361a2a24f049a96c011985af0b5612922d544acc9661309⟩,
⟨5871,0xd3789984961c807f03f01e00eb06d03401920b1044021c100011,14,0x41404361a2a353071b16c51b6e5b00b5f16bc1a6452f443d9105⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3893,0x11803ac1c20d00648304162099,48,0x27fc4e6ca0994361dc238ec7b70d15126836386a58d4a13e62338a6096ef294052f4b6116bf2d745310540130903943b04a5e03cb2dc0391079a91232c784e249c513881b7a072c0659082107020b8b34911622ac04f88828cbc⟩,
⟨5856,0xd3703ac1c20c806082c4152099,24,0x125c2bd056b0d8e2d80352c6a516c513e6229462308ce298252f0b6116bf2d745310540013e019607289c401cb⟩,
⟨3893,0x8c01d60e10680304162099,23,0x2294b6288cc2d8024f0b5e16e01e6a20e04170cbc220a4558540013e019644586de938827144e240e59669⟩,
⟨2104,0x4600eb0708304162099,22,0x41c14712dc05304b5e16c02d8a5bb89e90bc91e6a52f443d813e2612032c0e50dbd27104e289c481cb⟩,
⟨459,0xeb0708304162099,37,0x16672c7420b87b893d21a2a24f049a88cc251c3aac7a68e031e805bb06e415ee10704e249c513881b7a072c88b12b325984d587ec14bd197844148ab013e22464c2406581ca⟩,
⟨203,0x758304162099,56,0xd521f4c6738d8200b833403e0169904d81b3c36a0e03025a070009b0e3e1b92004c3cb07612dce54c0b54872f114a445ca3896d2119c4a48a5f14c11a985b3064b0c97290e072c0e500cb1500448c95992cc26ac3f60a5014aa19785afcb5d14c410f644148ab013e⟩,
⟨458,0x4600fc07803ac1c00c003c81a006e030,23,0x201c4f509c42dbc36cc9bf154a2da45b30b4f96a311ba365c52f0a27192c530c6a60c9719785afcb5d14c4⟩,
⟨459,0x66884cc24b11808b03380fd07d03601920b80590290140099048821c08203d,8,0x20c63a442df111b0baa2730b18163c⟩,
⟨459,0x11803c01d60e005c02d81620a004c82200f2068,77,0x1408216a3c90a2590c4272c4edc8118de41d4839708c405f81b6e181c47989ea100e072c0e51236241837f856b0aee120e2978a5e887b290e5b0064c16ac188c5528ad916d22d9858f06a60c972d7e5ae8a62130911ba233851394c31c1e57b4af595fb25ec57a49ab15f62bd4415892216162bd838406e496a925243f60a5e110528e2530464b0cbc027c4acc96600cb⟩,
⟨2104,0x26612587203200f907583801b00c90548280122088,11,0x37f893a0c981b925aa49490c9619784acc9660fd8⟩,
⟨3893,0x26611803f41d60e005c02c41520a004c8244110078,56,0x17482e3c79213fe281050d89d893c21bc8397091b1157267e4cf06ab947529c436d49ab14ba297a455863616cb2c6c5a34b4c95eb2bde57a47080a7f1070364064b96bf2d74531070794bc1b925aa494912b325983f60a38963c027c441451394c32982325865e00cb⟩,
⟨459,0x8c01e00eb07002e016c0b10500264110068,46,0x52f88301b663cd45730ad6107036400e5924420ac5858af60e0f1c2052f443d91052d98357463614bc297c289ca6180cb2d803260a3894c11b925aa49490c96256604f89660fd82c78353064b8cbc2d7e5ae8a621309⟩,
⟨459,0x4600f0075838016c0b10500264110068,41,0xdfe2bc42b58b0b814124881cacb73924b223c44900e594a0295421ec8828a272986032cb600c982a605b48b660c972d7e5ae8a6200131b925aa49490c9619784acc09f12cc1fb058f0b379309⟩,
⟨459,0x23007803ac1c00b60588280132088,40,0x1bfc41587078e14223c364056b072b1a142c303cb0d1503965280a5514bc220a032ca4396c019305ab0a3894c11b925aa49490c96256604f89660fd82c78353064b8cbc2d7e5ae8a621309⟩,
⟨3893,0x92c1d60e005b0264112030,11,0x5b9c7220e3e1b925aa49490c9619784acc9660fd8⟩,
⟨459,0x8c01e00eb07002d8162099,47,0x45988ab95ef1b6e355cb098a6014be29786de90560c7641a034b81cb1e6a237446712b325984d58a5e14ba297a21ec8ab0c6c2d9652f851394c3019651c4a608c96027c5528b6916cc2d325a7c6a60c9719785afcb5d14c4⟩,
⟨3893,0x3757af4cd107f01d609904a8104022005,18,0x6d9935f0bb8316c04e85be17ce430886210cc21a052e8a5e96bf2d745310a8b16d2⟩,
⟨184,0x1fc07803ac1c00b8058826412c090,40,0x1701cac7228e441e6c3cd4af596150796415869914a02954441451394c301965ab0a9816d22d9830bc62314712982004c6e496a925243258959813e25983f606a60c9719785afcb5d14c4⟩,
⟨5856,0x3757ac811804001d60d7063823810e0710340124082030,15,0x29804120db715c82e30a3e13c11e1e4f08a5d94bd2d745310b27169f⟩,
⟨5856,0x23007e83c01d60e006402c4138099,77,0x8d512a04ff87030b8f20484f245d213bc1c3a3c9090b940826ba512c9d914362dc0072472e115726ac52f043d91562d9851c400a80132c6c59bcaf595fb2bde57a4b0812442c2c57b07a00e3e220a41a005c11201d4a072c6e496a9252404f87ec12b325982c3056b16c01930353064b96bf2d745310a5014aa290e51d4a5e9699297429fc51394c32982325865e00cb⟩,
⟨2391,0x11803c01d60e006402c413207c,39,0x255c5770bf614bc25f05f38d57233c5b806d994ba297a5b2c6ae8c6c297856c8b6916cc185e3118a38813e2d32353064b96bf2d742b58a6216c0193029fc51394c32982325865e00cb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2391,0x8c01e00eb0700320162099,67,0x47106db915715c820047938e5f11aa2d185c60ae615b62b744180a5f1b6a255c5860ad626ac5280a5514bd10f64558a438d5d18d852f851394c301965b0064c154a2da45b30b270d4c192e5afcb5d14c41c1e52f0a3895ef2bd23d0071f110520d002e0890169929823a940e58dc92d524a4864b0cbc256604f89660fd8⟩,
⟨5856,0x1a4013f08c04480f007583801aa0c906002c41520a004e024411c08804381f40d004f,30,0x6c8127403943c2046a939b16503c905a60bc910604acca5e887b220a357463614bc2c7836d452f8a27192c530c6a60c9719785afcb5d14c4⟩,
⟨5870,0x8c03500fc07803ac1c00da06c030016e0a904c822010e069,22,0xa7213802676448890f0d901c3a342868a94a0295452f0a43968d2d46353064b8cbc2d7e5ae8a621120⟩,
⟨5856,0x11803c01d60e0058827013207d,50,0xb700b8c28263c28a1b01c91cb239708ab935629785ae8a621156193052f800a80132bd657bcaf48ef112ae5bb86da92442c2c5840af60f4020d038f805c0ea522405a640e58dc92d524a4895992cc1fb051c4a608c96197804f80659105⟩,
⟨5871,0x4602290c803ac1c00da06482dc15209e04e826412208e04381c40a2006,20,0x16aa46b85a30f0a1e4c072472c94bb27f45ae8a620c982c9c598c83414c1192c32f071f0ef1⟩,
⟨458,0x8c01e00eb07002c413207d,63,0x23540e50b281b202d3093a0b8c28263dc472f8e662dde4620b700bc910605bb852f8db5297a21ec64c0d5d18d852f851394c3002a004cb1e0d4c192e5afcb5d14c41c1e52f0a38961024885858af60f401c7c441483400b822405a64a608ea503963724b549292192c32f009f0fd825664b300658957⟩,
⟨5856,0x69b846019c07e83ac1920b10530274132091,26,0x81c8f6b1cb23c2c9d194362324418c8ca14a029784414a3896302c785a6483414c11c7c3724b549292256604f89660fd8⟩,
⟨5870,0x8c01e00eb0740380162099,74,0xa418db721b4396c47989ea100e36f446e935d11aa485c90a0dfe1c3a21ec64c154a2da458f070795fb2c3258402ea85be2d58289ca6194361cb239708ab96e01b660728b660c972d7e5ae8a6215f62bd44d58af795e922ac3bc492216162bd83d0071f110520d002e089016991d4a032c0e58dc92d524a4895992cc1fb0255ca5e14712982325865e013e⟩,
⟨184,0x4600f00758380162099,57,0x10b5218850207921396276e5bb8a2594360392396472e11572dc036cc0e509571de24910b0b15f62bde57acaf615ea2bd23d0071f106801703a9489001cb26ac52f0882915601965b3064b96bf2d745310a3894c11b92005400996a92524325865e12b3027c4b307ec1699⟩,
⟨458,0xd3708c01fa0eb068032418e0b7058826412208e,26,0x79f14081e48512cb700e451d4a57acafb15ea1d9041a08828ef7286c3c2c6e496a925244acc9660fd8297851c4a60813e⟩,
⟨459,0xd9183c41d20c903e815c082038,9,0x95b1aee29906c813ea1a2a56c8b6916cc⟩,
⟨2391,0x4600eb070032418e0b7058826412208e,58,0xa72133b1b6e364040093ad0e9223546de8f6e1bfc50800e58db303943000a1b0f0b10f6521c64c154a2da45b3064b96bf2d7453106178c462c785a04b4690960ed21ca0a5f00b8144e530c0658e0f2240441483414bc1c8a3724b54929225664b307ec14712982325865e013e⟩,
⟨2391,0x23007583801920b7058826412208e,39,0x4e09f506ea1ee207044ab95e91d903a9443d9105290e325cb5f96ba29880054009963c1c8a3724b54929225664b307ec1068298242583b48728297c04f805c0a27192c32f0a6180cb⟩,
⟨5870,0x1b52d91eb2348023007883ac1d20da068032416c0a004c823810e04101b80c0052005,34,0xa040b44168c36cc3e807d4286c1aa43e00e5919da334002e06d40dd4364034c8274026c4fa868a8d3225665280a5514bc2d745310a9816d22d9859203b4812d⟩,
⟨2391,0x11803ac1c00c9058826412208e,40,0x1e8057ac75595e01ee237f8b7708ce2612255c43d9105290e325cb5f96ba2988326051394c3019651c4009963c1c8a3724b54929225664b307ec10682982425839414be192c32f009f00b8⟩,
⟨2391,0x8c01d60e006482c4132091,54,0x2be0656100e29904e20db32dc016f86c815f60b964fa8af505f81ee23d0072e0e661cc639804ab87690e504258834108410f644142b314be144e530c06596ac29825528b6916cc192e5afcb5d14c42c7802e07228dc92d524a4864b0cbc256604f89660fd8⟩,
⟨5870,0x1a6e12584a01e20eb07482c4082011,10,0x39580b724b4345400996a925244acc9660fd8⟩,
⟨5871,0x7583a01c00b104c8220100020,30,0x4f508a711904478321062c0cac4d5843d91052982289ca6180cb2a945b48b660c972d7e5ae8a620dc92d524a4864b0cbc256604f89660fd8⟩,
⟨2391,0x4600eb0700324162099,51,0x51d46d98c5b013802742d40374168c2e3004013cc279c2f24a100dbd2dde5bb81f783cb12ae3914a5d14bd10f63260a608a272986032ca7e15162a605b48b660c972d7e5ae8a6200131b925aa49490c9619784acc09f12cc1fb05a04b4c80b8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨184,0x2300758380162099,50,0x1ba0b8c0b5050040378b46044008600558bc900a80fbca1003cb24b41ca0395814314fe2b584ab80b82d0221ec6ae8c6c29785304a5f0a272986032cb600c9829f85b48b660c972d7e5ae8a6200132d524a4864b0cbc256604f89660fd8⟩,
⟨2391,0x133092c1d60e002480c0040011,24,0x171e10a4594003b01560150a5e94c129f85b48b660c972d7e5ae8a6200132d524a4864b0cbc25664b307ec0439⟩,
⟨5871,0x3c41d60e807002c4132011,53,0xf361d563cd47b896952c7259f4b3f142027a82b584ab8dbd26125bbc70b8e44223c41481f78439297a21ec88296cc192e5afcb5d14c4144e530c06596c019305ab06178c4628e253040098dc92d524a4864b0cbc256604f89660fd82bdc5848b0c00b8⟩,
⟨5875,0x1e20eb07002c4132010,75,0x1f4018c84a1168c256c3e00351123e3ffc6768cd00da81e6c78e0c0022ae12684671309027036407300ea61d4813348901124025a1da47a00e030e5038f884883cb079e34c89ab14a0295421ec8829156290e3260a5f0a272986032ca9e95b22da45b3064b96bf2d7453106178c4628e253040098dc92d524a4864b0cbc256604f89660fd82bdc578cafa00b8⟩,
⟨5871,0xf10758380162099,16,0x2dde5bb8b79813e144e3258a6180cb2a605b48b660c9719785afcb5d14c4⟩,
⟨184,0x758380162099,24,0x1c064478834124420ac5bb0b77961801703724b5494712524530464b12b325984d587ec0cbc220a455809f00cb⟩,
⟨5868,0x1a6e13303ac1d00d005c02c4132091,30,0x71b0dfe10305bc843d8a272986032c70794bc2c78380c8ab135628e257bcaf48f4d1c7c3724b549292256604f89660fd82232530405c1105⟩,
⟨5868,0xd3709981d60e805c02c4132091,8,0x28264ff884d90992dd852f409f00b8⟩,
⟨5871,0x1a6e07803ac1d00d105c02c4132091,64,0x231046a48c1147c21b451049b20c8f27824f089d90a7f0392426c84a9099208052a8a5d14bb297a32f051394c3002a004cb1b165e2cd25a64b4f8e0322ac4d58a3896192c3e57a47528ef12428487890b8e1d26125bb0b0812442c2c57b07a68e3e1b925aa4949013e1fb04464a6080b8220a4acc96600cb⟩,
⟨5875,0x69b837c1b60cd03ac1c20da06c03401900c005c02dc1640a604d8264122087,27,0x39948d4945328a450d878e119c2012455c7010c8c191629fc96614aa1978289ca618e0f297858d8b348e031c7c4d5888c94c1⟩,
⟨5871,0xd3703c01d60e805c02c4132091,42,0xa1b0e3b1ad05bccb7792141c3a3bc498496ec294052f0af5963c2cc659a4701915626ac51c4b0c95ef2c3e57a4b0812442c2c57b07a68e3e1b925aa4949013e1fb04464a6080b8220a4acc96600cb⟩,
⟨5876,0x67404ce19a075834019a0c905882a4132091,10,0x5b98b2726ac52f065e110522ac02e0a38813e⟩,
⟨5877,0x6641d60da068033014009c04d8244110087,8,0x1cb83c908ab92b326ac57acaf795e9⟩,
⟨5878,0xd3704041e00eb06a83401920b80588274132091,37,0x141c19124e08642919c2dc0462065e16632cd25a8c701915626ac51c4afb15ea246c49d092216162bd83d3471f0dc92d524a4809f0fd82232530405c110525664b3006596ef⟩,
⟨458,0xd3704041e00eb06a83401920b805b82c4132091,39,0x51f49c10c890394501c6f20e5c2dea455cb7b0cbc2cd25a8c701915626ac51c4af795e9246c49d092216162bd83d3471f0dc92d524a4809f0fd82232530405c110525664b3006596ef⟩,
⟨5879,0x46019908003ac1c20da06c03401920a004d8244110087,8,0x2dea19006409356297832f0af795e9⟩,
⟨458,0x34dc0f007583401920b805b82c4132091,48,0x270451f4b7016f12de8455c9d18e5c1ed63964785943603945bdc93a14a0297858c0b1e16692d46380c8ab135628e257bcaf495f62bd448d8b7792442c2c57b07a68e3e1b925aa4949013e1fb04464a6080b8220a4acc96600cb⟩,
⟨458,0x1a6e07803ac1a00b805b82c4132091,41,0x94e11aa4c00b7913c92de629fc0e514a02954289ca61966f2d1a380c8ab135628e25864af7961f2bd248d8b7792442c2c57b07a68e3e1b925aa4949013e1fb04464a6080b8220a4acc96600cb⟩,
⟨458,0xd3703c01d60b805b82c4132091,62,0x8c411a92304323ca3e14e221b84f049851441263a4ec453f81c9213c426c84a90992080072875294a0295452eca5e8cbc144e530c00a80132c6c5978b34966f2d1a5a7c701915626ac51c4b0c961f2bd248d8b7792442c2c57b07a68e3e1b925aa4949013e1fb04464a6080b8220a4acc96600cb⟩,
⟨5875,0x4cc24b07d03841a2091,4,0x28264ff884d9099⟩,
⟨5876,0xd3703c01d60cc05c02c4132091,34,0xb7b0e912dea58c0b1e08182de45bcca5e8e0322ac4d58a3895ef2bd23d3471f0dc92d524a4895992cc1fb0446405c1309039404f88828a2729865304065887b⟩,
⟨5856,0xd3703c01d60b80588274132091,45,0x138228fa5b80b7896302c7859a4b5195f62bd448d893a08182de45bcca5e8e0322ac4d58a3895ef2bd24c240e50a27298621ec92216162bd83d3471f0dc92d524a4809f0fd82232530405c110525664b3006596ef⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨458,0x69b81e00eb05c02c4132091,55,0x4e08a3e8ecc191250d85b413961cb23c706f20e5c22ae5b8059396f424e82060b7916f32612072891b16ef24885858af796a32cd257b0af48e0f1c063d349ab14bc297a32f043d910522ac289ca6180cb28e24464a6080b81c7c3724b549292256604f89660fd8⟩,
⟨458,0x34dc0f007582c4132091,40,0x1c6c37f840c124b2de45788b3616392bde5bccb0c16172c2a584c98492442240447889201ca1c7c5280a5514bd10f6441451394c3019651c488c94c101703724b549292256604f89660fd8⟩,
⟨2855,0x19a2133092c3620f007583841b40d80648280132087,17,0xf711d56492c7a00e1427a43914a5014aa297a58e4b360ec12c3052f0af59615⟩,
⟨5856,0x34dc26607803ac162099,49,0xb70f3c54b0b6914f829f800ec5e48ed12de4491c53f8b27294052a8a5e887b2d580fbc51394c32bde584cb36168a00a61cac76096181b9252f088c80b828e25304af5961520ac032c88283cb0394004cb549292256604f89660fd8⟩,
⟨458,0x1a6e07803ac162099,42,0x7750950286c455c80f10c41c7a39282738e951e9a3a94890130911aa5b80af595ef2bf65860b0a961320ac07286e496a9223251c4b56129229824acc96613561fb052f0882855122ac04f806580b8⟩,
⟨5856,0x2670d883ac1c20da06c0280136099,25,0xeea12a0455ca1b101e26ac52f0b0c15fb2bde235486210c21d2a44807250e3d1e803a9498495eb2c2a370cb098fd8⟩,
⟨5856,0x4ce1b107582c4140099,18,0xb720a2428e25b807a0087b220a455809f00cb017057acb0a8ea52612370cb098fd8⟩,
⟨5871,0x4ce1b107803ac162099,38,0x6d993642198434052f8dbd1e6c18a8b720a2422321a5cb700ea522404c2446a94ba297a21ec88280cb01705528b6916be1a985b14b6016bc0394370cb098fd82bd65854b4a9614⟩,
⟨5876,0x34840f007582c41520a104c821c0fa050,24,0x114e233068a88170c5420cc52f91052a945b48b5f0d4c2d8a5b00b5e01ca0d2e5b9051200cb223202e043d911e⟩,
⟨5876,0x1e00eb0588284132090,52,0xf601f303fa063f1b6e19086c8148d1b7a522c8bc8db32de81cb81f4843613280f2c51209b228e0446488606971a644d58a5d14bd298021ec8ab013e01705528b6916be1a985b14b6016bc039457bc6e196131fb05a54b0a16ef20ac4acc96600cb⟩,
⟨5878,0x36fa1fc0f006681d60e106c028013c09b04081c80e2041,11,0x455c6ab96ed14be29786de9356297852e8a5e8cbc⟩,
⟨5880,0x7f03c019a08003f41d60e106c028013c09b,5,0x1157234a5bb49ab0cbc⟩,
⟨5881,0x67441fa0f007582c4132090,57,0x9c912f0201c68508f31b2024e86db948b291a5be0a5014aa29785afcb5d14c41abe5528ad916d22d7c23744660ea52dec3a907a016e410f657acb0a8dc31fb02890b7a16682c2e5a54b0a15ef2c26415895992cc01963530b6596c52d805af06b501ca0170455809f1105⟩,
⟨5881,0x33a20f007582c4132090,55,0xf2c05d96aa0f6017d84ca07f00c0e161c40389c41b665be4b7b08dd11983a947520f402dc828909ab14c010f644142b31156027c02e06b5154a2da45af8b658d4c2d8a5b00b5e01ca2bde57acb0a96952c2859a0b0b80121b86584c82b12b32598032c7ec16f4⟩,
⟨5876,0xf007582c4132090,60,0x106036cc4c4148b1b7a0fbc766912400762be002a0aed086c2b5c686924707962c9c76096aa13683118a3896ac2df25bd0b7780122d1459b0af58dc32c305854b09905625664b309ab0fd8294052a8a5e14bd10f6441409f00cb01705af46af8d6a29f85b48b5f0d4c2d8a5b00b5e01ca⟩,
⟨2855,0x33a00f007582c4132040,38,0x3a38d9015ae385059396ef24881cbc4f989881a644acc9661356297821ec88280cb2a605b48b5f0d4c2d8a5b00b5e01ca20ce02e0a3889b4027c38f86e496a92d545ab07ec16f4⟩,
⟨5881,0x67401e00eb05882640fa079,49,0x15ee1dd43ac878585f8180215f056b8c051afc201c51809790c7e2580685097c294052a843d91050acc032c6af8d6a2a945b48b5f10672de802e06da8c37188c51c409f0dc92d525aa8b560fd81388297c5938d4c2d8a5b00b5e01ca⟩,
⟨5882,0x4962300cc83e41d60e106d03601920a90500244110087,10,0xa1b0e3b1ad049d0a5014bc2c78598cb3495eb⟩,
⟨5883,0x34de24b07583000fe07d0388124082030,19,0x2b9846a8828100234c8a5e954a2da45af86da8a5f16185b14b6016bc294052a86af8d6a⟩,
⟨5884,0x1a9d0f0066832018c08003ac1c20da06c035414009b048822010e08003e81c40d0005,11,0x64c84d8bc918f45b9869914a0297832f0b6296c0⟩,
⟨2855,0x33a00f007582c413207d,63,0x51f0a291316234e50d88e296da2df852306db96fb16182b5cb7d15d32c3e57bcaf515e92d3e59a49220e101c1e380c70a11241b205be452f8b271c7c372400996a92d5451c4b5612b325984d587ec14a0295452f0a5d94bd10f644148ab013e01965af86af8d6a1a985b14b6016bc0394419cb7a00b8⟩,
⟨3604,0xd4e88c01fe0f907583841b00a904d826412208704001f40e2068,23,0x51f0a291458286c5bf0ae995ef2bd457a47078ec12dda5a7cb3494bc297652f465e1067002438f888f148c⟩,
⟨3604,0xd4e892c1fe0f907583841b00c0054826412208704001f40e2068,17,0x11ab1d4a5bb48bb91cb1e80380caf70e1429184d58a5e8cbc22ac419c71f111e⟩,
⟨5881,0xd3783ac10007d03c812408201b,5,0x58f146056fcb6916be⟩,
⟨5885,0x1a9dce8e52049612807f83e41d60e106c030013209103e81c40d0049,8,0xe5c38500a78dc900263f6052f8a24⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5885,0x1e00eb05882640fa049,50,0xb4d166428f83230993941c26122e345730add179220cc4ca09b32d525bf4a460d902df236dcb7d8b0c26ac5280a5514bb297a530065e087b220a159809f0d5f1ad454c0b6916be20ce5bd005c0a5f14482c9c0658d4c2d8a5b00b5e01ca⟩,
⟨5886,0x6b272ee24b08003ac1c20d806482e0132091,12,0x1b865bdcaf715e91e9851c07ec14c022ac419c7bf1095⟩,
⟨3604,0x7f83e41e00eb05882640fa068,32,0x2de457bcb7796182c26491070a0dc92d525bf8a4612b325983f60882813e20ce297c5120b2701963530b6296c02d78425456b96fd03945bd005c1124⟩,
⟨5871,0x7c83c01d60c905b82c4132087,21,0x16fa105c4910b3316162bdc57acaf60ec825664b3065e110522ac04f806590671efc4254b7a00b8⟩,
⟨5882,0x12583ac1b00b80500264110086,9,0xf4b2bd25aa46e30dc31b923f60a5e14c0⟩,
⟨3604,0x1f20f007582c413207d,52,0x22ec0d2071b03191da41f5c0970d150f60265070a148c0fe0161c6db88071002237446613092dde0048b7d112426ac52e89fd087b220a15988ab013e2a945b48b5f10671388297c5120b2701963530b6296c02d783df884a8ad72dfa0728b7a00b8⟩,
⟨2855,0xf007582c413207d,65,0x169a2bd24db8764141c2df436dca09912013cc2ca046609bc146623a85f58bd313ce27a86028d7e100e163c6bb8a3d12f234284be0d901c283df856b96fd14be27105120b271b6a34c8a5014aa297852eca5e8cbc10f644142b3013e0196357c6b5154a2b6456fcb6916be1a985b14b6016bc0394419cb7a00b8⟩,
⟨3604,0x7803ac1920b7058826410e068,52,0x286c39645a20b2e168e2d30412148d28ee36f4b7b8ef1105c49105bd96662c2c5910b2495ef2bdc57acaf615ea2bd23b2095992cc26ac52f0a5d14bb27f432f043d910522ac04f80658d4c2d8a5b00b5e10671b662c9cb5f01ca1c7c4254b7a00b8⟩,
⟨5871,0x3320fe07803ac1920b104c821c100068,54,0xa1b0e5916882cb891b0bc8169838d84121477105c49105bd96f22ccc58e8b0b16442c9257bcaf715eb2bd857a8af492b325984d58a5e14ba297652f49fd0cbc10f644148ab013e01963530b6296c02d78419c6d98b272d7c072871f10952de802e09848e14⟩,
⟨5885,0xdd5ea744cc24b10e83f81fa0eb068032418c09e04c824411c08704001c40d0030,18,0x8bb902f22ae504c59f0b2817902d304120b7b2c9257bc9ab14bb297a4fe865e1156⟩,
⟨5871,0x7f03c01d60c9058826410e079,45,0xe031d82447841712442cc8584cb7e8eab1cc03ac87a016ef1aa236dc95992cc26ac52f065e087b220a455809f00cb20ce36cc59396be1c7c4254b7a00b82612385068514aa1a98357c6b514a02d8a5b00b5e01ca⟩,
⟨5885,0x10e06601e00eb06802c4132087,20,0x1c063b0488f082e24885990b0992b325984d58a5e0cbc220a455809f00cb20ce02e071f16f4⟩,
⟨5886,0xcc03e01e00eb06482c4132087,38,0x9b91304234e5a68b41161f2dfa3a987590f4025984d58a5d94bd220a032c8338e3e212a5bd070a0d0a295435306af8d6a29405234b778d902d8a5b00b5e0db3164e5af80e500b8⟩,
⟨3604,0x3e01e00eb06482c4132087,29,0x16f22bde57b8af496fe291a5bbc9848e14212a441409f10672de802e06d98b272d7c34286c814aa1a98357c6b514a02d8a5b00b5e01ca⟩,
⟨5871,0xcc84001fa0eb07083681a00a004d8244110087,7,0x5bd4a0691a5297452f4b4a95ea⟩,
⟨5886,0xdebed4b6460eb04001fc0f20710268124060005,9,0xcfb19a020b00c80adb2b4a3428a5514a0⟩,
⟨2878,0x19907803ac1a00c8058826410e079,53,0xb282612504c77891c31c04455c59f0b472dfc36dc644948d28ee36f4b77882e26ac52a8a5e8cbc10f644148ab013e2da4357c6b50d4c2d8a5b00b5e1067017036cc59396be002438f8b7a0ad7039457bcb1895e92ccc57ac92216162bd84acc96600cb⟩,
⟨2878,0x6641f00f007582c4132087,37,0x147726c84d7c90b921e1c3a4c24b798b3e27924910b3696162c205a54af615ea25664b30a5014aa297452f409f00cb017036cc59396be1b205b14b6016bc039438f8b7a0e14⟩,
⟨3586,0x6a7439c0eb068031811c04e,4,0x17042e34a5d93fa⟩,
⟨5886,0xdd583f80f2071034014009e030,3,0x35444120db7⟩,
⟨2878,0x1f00f007582c4132087,49,0x1372291a5bf87011304234e5a68b4116492c3e5bf457316f326123a947558e601d4c3a907a00b3e15ae385071f12cc26ac52eca5e887b220a04f806590672de802e06d98b272d7c34286c814aa1a98357c6b514a02d8a5b00b5e01ca⟩,
⟨3604,0xf007582c4132086,15,0x5be87c0911e2488585c6e392b325983f60882813e0196419cb7a00b8⟩,
⟨5885,0x92c4580fd07c83ac1c20d80548264122087,22,0x9851309286c5bcca2316ef1d82380ca3a91792d305a309ab14bc297452f48ab10671c7c4490a4594e2⟩,
⟨5887,0xd6488b42000f9070836014009b04c822010e060,7,0x3a98a1c16ed1e803b3cb3415ed⟩,
⟨458,0x7803ac162099,24,0x24885bf4b0b96ff29162cf871f0e141b662c9c83396f42d805af8b5e01ca25664b3065e110522ac04f806580b8⟩,
⟨2855,0x67441d60c806002a0060005,12,0x2d8a050cb600ad72d7a5af03970a24251c4acc9661356⟩,
⟨2878,0x22c08003f81f20eb070835c1800b805b829813c096,10,0x8d490da26064c28b11968c2c3a4b309ab131d⟩,
⟨1254,0x1f20eb0588264122087,44,0x2bda2cf873194521e381398804919c23103a94b7a930919025bc86458c8c2bde59a4af48e031c1e3d34a3896ac164e38f8848906721084d58a5e0cbc10f644142a89156027c032c8920a68291002e00e50012⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2878,0x8b41f20eb0588280132087,32,0x2dc04148b708e4419183d008e38ea622ae50d486116ed1d2a3b3caf996682bda4acc9661356297852f465e110522ac04f80659124291002e00e504e6⟩,
⟨3604,0x4580f907582c4132087,24,0x26123874b70921e28404cf0722125a20a45a00b0b96112d184acc96614bd220a04f80659124291002e00e504e6⟩,
⟨456,0xf907582c4132087,39,0x7209d9103326125b90a0b16e125d42c9c5120c8328a2444c88c910c167c58d4aee15f32cd03850273001500244b309ab14aa297a32f043d910522ac04f8065912414d0522005c01ca⟩,
⟨1254,0x92c4601f007c83c41d60e807083681b00b8,7,0x4c24b70930b284052f0a5e9488⟩,
⟨456,0x7c83ac162099,39,0xa043b4872e1f1e345427302c92a605be8b69110c2d7c5ab0511947025245aa8af916802d5237206e30dc71b9207208920d3225664b309ab0fd8298021ec8829156027c032c05c01ca⟩,
⟨2878,0x1d60b10540264112086,30,0x14087941efc1cb88290d3210f6585c6e396ac2d5454c0b6916be12f83640b6296c02d784a48959813e2598072051196a91b923f6006582c9⟩,
⟨2608,0xeb0588264112086,48,0x5262a285f40bc9168e5118a10140d28ea52246d98b0815f028c056b8f8924b42cf81648d32297452f405c01ca2d305a006e38a23019630dc622947029805570b6916be1b205b14b6016bc25245aa46e48fd8256604f896601c8⟩,
⟨2608,0x7582c4132086,48,0x12685228a448dbd2de41e6c84888cc26121cb88291120223c5be85180d902d8a5b0088616be2d785ab0b67947025245aa8af91617297e5aa46e40dc61b8e372495992cc26ac3f60a5014aa298044148ab013e019602e00e501c8⟩,
⟨2878,0x1babd64892c2020f107583841800b603c81a0070030,27,0x27984de89c410182fac4c40bd3136831184b508cc119230386bb8db7126825e46d9948a291236f495992cc26ac56c8adf96d2⟩,
⟨3604,0x1babd6483f81f80eb06002d80f206802d00e8070030,21,0x9e6101829484c40beb11922f4c49a096a12b625e46ca8db725664b309ab15b22b7e5b486bb8db3⟩,
⟨5685,0x6bdb4de0ff07e03841b00a004c822010e08003c81a00b4038,19,0x57a47718f4015ae51487530af5180235f84b5095b12f25b00b5e15b22da435dc6d996be⟩,
⟨5876,0xd37e9004960eb05b02a00fa07903400e0060005,19,0x1f5035487c019a2017036a0699050204e809688c90e5e34c895992cc2a605b48b5f0d77⟩,
⟨3604,0x34de0fc07582e41620a004c82200d003a,45,0x16ed2cd030dcb4f163526e435f870a09ea12f216344038a64138826209ab14bb297a32f0882856622ac5528adf96d2167c072805c00cb1aee5bd06d996be1b205b14b6016bc0390448088f0985002428c009f087b⟩,
⟨3604,0x1a6f07e03ac1720b10500264110068,21,0x80714c828902c389b4133238506d9887b0acc04f806589852a945b48b5f0d902d8a5b00b5e01c8⟩,
⟨2878,0xd3783ac1720b10500264110068,45,0x14311d4c5b98b7690521e8059a0b0c15d72be8578caf716982d285a649b20e14167c4acc96614bc297432f043d910522ac032c518098526864d2088f16e12612448005c01ca027c52f4b5f0d902d8a5b00b5e01c8⟩,
⟨2878,0x69bc1d60b90588280132088,44,0x100236dc6d9948a29121bf0a10098813283b384da147115ae1cbc3970b0f0f36345459f0d902a945b146af96d22d8035a8b5f16bc26ac5280a55087b220a032c0e40a30223c5b8498491200170072809f14bd⟩,
⟨3604,0x10007883ac1d00e106d03601a00a004d8264110087,14,0x8ce115718f83a907a015f42bdc59fcb408c8a28404d58a5e0cbc⟩,
⟨5876,0x3ac1b40d00588280132088034810406e029,19,0x20046db8db32914522470a154a2da41e7868a887b220a455809f00cb017007280e40a30⟩,
⟨5885,0x6eac1fc0fc060010406e030,5,0x8012a9436dc6d996d2⟩,
⟨5888,0x6ea42800fe06002000fa07903a01a008203801b80c0052005,9,0x6df12f004d8ad915301b6c201c40089c4⟩,
⟨5888,0x37520fe06002000fa07903a01a008203801b80c0052005,7,0x25e049c15ae1b6c5518aa51700⟩,
⟨5889,0x37540fe07c03ac18008003e81a008203801b80c0052005,12,0x2e0035e4a5e16c92d8435686b696bf2d745310b6694c5⟩,
⟨5833,0x10107c03c41d60e106001a008203801b80c0052005,27,0x339c4bc0ccf12701d0cad90daa1b645c04b670d5a2d9235b4a6996fd291452246de94a0295452f0b6694c52d845afcb5d14c4⟩,
⟨5889,0xdd483f818008003c819c08203c01c00dc060029,6,0x40388f32a8c36d83a10743⟩,
⟨5889,0x3f81d60c004001e40ea04101c00dc060029,23,0x23cc6db88071ab85510b670cc0199e5c046ad8ce71392358069914a0295452f0b6694c52d845afcb5d14c4⟩,
⟨5890,0xdd484001e80eb07083601a00bc05002000fe07c03c81d00d005a02080e8070037,16,0x18c632304ec9668131c5a60ad995c01b6256b0ad90978127023cca5e8cbc⟩,
⟨5890,0xdd484001fc0f407583841b40d806802f0140099044021c10007c03c81d00d005a02080e8070037,19,0x3a987a00c002bdc256cb4c8c362b644d90b660db61b5436dcb8114ba297a5afcb5d14c4⟩,
⟨5891,0x3751ac7,4,0x1ad85b2c6af16d0⟩,
⟨5888,0xfe07582e41620a004c8220100079,37,0x17022e005c04b8196bf2d7453108829343269031184da16c92de851c4a6096e1261252f446711200e564b3088f12b3027c289c59f14c3130a004851801c8039402e0065887b⟩,
⟨5888,0x7f03ac1720b10500264110079,55,0x38c4a058c8b15ac59a0b1c962d2d800504b4c16962d8a54c09b216cc1b6c36a86db8a6514c85c00a5d0cbc2e065afcb5d14c4220a4d0c9a416c92de851c4a6096e1261252f446711200e564b3088f12b3027c289c59f14c3130a004851801c8039402e0065887b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5888,0x3f81d60b90588280132088,56,0x2348455c6458eb22cd057d0af70ad62d305a640a093642a605b00b7e96d22d8a363c6c8170026ac52e865e16c22d7e5ae8a62110522ac4d0c9a416c92de851c4a6096e1261252f446711200e564b3088f12b3027c289c59f14c3130a004851801c8039402e0065887b⟩,
⟨5889,0x3ac1720b10500264110078,66,0xa0e141323bc2d285a30db30fa01f5018c87cc0f80014066786d415ac09d034c8136028254c0b6016d22d9c5b146c78d8e1b205280a5514bc29745b08b5f96ba298844149a19348297c04b4b6496f428e25304b709309297a2338890072b25984478959813e144e2cf8a618985002428c00e401ca0170032c43d9700⟩,
⟨5871,0x8003fc1fa0f807a03ac1c20da06c03401920c005e02d814009b04c8244110087,19,0x4dc898211a71d4c5a68b4116241d643d00b4a16992dde4d909661356295452e8a5d94bd⟩,
⟨5890,0xdeb83000fa07902080f0070037018009c048014,6,0x36d880708b629906bb954a⟩,
⟨5892,0xdebea701d60b90588280132088,73,0x11ab1bc8323072f8f0a2838504c59407d0199e5b38a698db32e045bbc18c87cc0f80014002a86d40dd42b581e582740d3204d80a08b3a2a604d58a5014aa297832f0b6116bf2d745310882915626864d20a5f1292025a5b24b7a147129825b8498494bd119c448039592cc223c4acc09f0a27167c530c4c28012146007200e500b8019621ecb801701⟩,
⟨5893,0x36a1a4009403ac16c07d03a01a008203801b80c0052005,20,0xd4a0c543ea07c000b8014066786d404e81a6409b12b3294052a8b6116bf2d74531009689c4⟩,
⟨5893,0x37ada4007e03e01d60b603f01e40d005a02080e807003701800a4030005,32,0x17d6137857b8a5212b629084c795af2af456e8ad9952d2a5c54aca9517051af229b46d914bd19785b34a6296c22e065b38a6996d229785afcb5d14c4⟩,
⟨5871,0x3f41d60b90588280132088,42,0xb77924820a459b0b0c16962d324d90a5014aa29744d0c9a40e142d925bd0467072b259844789598a272986261400901c8019621eca3894c1167c5b849849120297a28c00e500b822ac04f88829700⟩,
⟨2878,0x1d60b90588280132088,47,0x5c086d987cc2d981f00b6280550da85b0013a01362e0854c0b8296ef2e0236e0b8016f4025a26d06231471119c1cac51394be29822cf895992cc298621ec2a880cb039000485180985223c5b8498491200170072809f14bd⟩,
⟨5871,0x674049610107e03ac1900c002080e0060011,5,0x6392d7c0fbc40c0dbd⟩,
⟨2878,0xeb05c82c4140099,40,0x119224f04c40a272dde5228a448dbd07965bc8b5515ef13685ab0b0c1613164e41487228e3e167c4acc9661356298621ec88280cb039000485180985223c5b8498491200170072809f14bd⟩,
⟨2878,0x7582e4162099,34,0x3cd8d90028c54c0b6280532da45b001e596be2d7845f0397128e2d68444c8339119221c2cf8890111e25664b309ab14a02954530043d813e017007200090a30⟩,
⟨5876,0x1b52d9184a01d607902080a4022005,4,0xf3602dca5014aa⟩,
⟨5888,0x6eac1f80c003c8104060020,4,0x14c818e46d9897c⟩,
⟨5889,0xf884001fa0eb0708284136099,8,0x22f24430b4a95f42cfa5a049ab14ba⟩,
⟨5892,0x7582c4142099,43,0x2ac5a38ad7280a4f44a10170129125c0092d072e2de83640a9814fc2d8a5b48b6003cb2d7c5af08be0a24251c5ad088990672232443834b92b325984d58a60087b22ac04f806580b8039407200090a30⟩,
⟨5893,0xfd0758344162099,29,0x1364242e487870e96102bd85a587a00ebf1c88414875296e02612427cb7092ea25664b30a5d14bd220a04f80658a302e0852240e500b8⟩,
⟨5894,0xf884001fa0eb06c02e0140099,10,0x86613642d2a3e747d0167d2d023f60a5d14bd⟩,
⟨5895,0x1fd07e83ac162099,26,0x7018e3e2dda4148b3416182d305a6495992cc26ac32f08ab013e019628c092d14202e0c5c1059f1105291202e0b8281ca⟩,
⟨5896,0x2310fe04001fa0eb06c02e0140099,7,0x43309b20f9d1f403f60a5d14bd⟩,
⟨5893,0x7e83ac162099,34,0x7b58e451e1649209d214362cde58f0b181708288c45e4a0694752e0e4968a1017062e0a5224a5014aa297852e8a5e910522ac04f805c01ca039028c059f1704⟩,
⟨5879,0x8c02000eb05882a0132088,28,0x24905080b7b909120a45858af60e1025664b30a5014aa2978032c0e501c814602cf8b3796812dda59a4b8200b822ac04f88828cbc⟩,
⟨5895,0x12583ac1320890438104060021,6,0x1e596aa07de5ab0b720e3e⟩,
⟨5897,0x1bab11804001d60be0588264110041,40,0x216a5094864921e2db44dc070e96fd27304c2446a940527a25b84af494201d843b0492d16ed2dee5a7cb4096692c605280a5e14bb297a32f043d910522ac04f806580b8039428c0b821705⟩,
⟨4523,0x1babd2104001d60be0588264110041,25,0x16fd2356233475296ed22ee472c7a68f401c0657b8b849356297a32f043d910522ac04f806580b814602cf8b821705⟩,
⟨5898,0x690849619807583601700a004c822010e036,4,0x119a3a947a68f40⟩,
⟨5899,0x34de26612587201d60e806d03601a008804381f40f2041,7,0x38d856b96c02df25af02b30a64⟩,
⟨4523,0x37560eb05882640f2041,46,0x1e583ef2dd84a48a60970b105c5998b1d15eb2bd85c2846a96fd25e250a4a4511ab2e0e26502c389ea100e29904e217001b665528b6912b325984d5865e087b220a15988ab013e019602e00e50a30167c5c10b82897c⟩,
⟨5868,0xdd503ac1620990488220082038,26,0x46a96ec2d924bc43cf16f70e50421043d80cb017007280e40012297c380c882947129825af88ab013e26ac28c0b820b3e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5895,0xd3704041d60b10548264110041,52,0x21b44c248b4121427fc32146448f5527364eb077b8eab28265134a188f6e1ee238d071d881828525228a5014aa297852f465e087b019602e00e4163c2cc659a4b438e0328e245589ab0a302c3257a4b0815ec1e9a5c1009f14c1167c441492d01ca⟩,
⟨5868,0x1d60b104c82200f2041,50,0xaac14f8019002ac5888af7168c2b58a0293d11c285c1c1f7925a07964148b7616162bd83d3443d910522ac032c05c01ca039000485180b3e2e0825f094912b325985b38a6994bc2d7e5ae8a621471188c5304b5f013e2d805b14b6611ab⟩,
⟨4523,0xeb05882640f2041,30,0xb7916e12bde5b80b0c16132dde41481e58e451c8838f8b76129229825af88d5897c25664b30a5e887b220a04f806580b8039428c0b821705⟩,
⟨5868,0x1a6fd2065d81d6099044821c0f2030,12,0x1681e5039783cb1c8a391071f0d32002454c0b6916be⟩,
⟨5898,0x34df97612587c01f00f107583a01c209003c8168092005,21,0xdbd28402574a0288de168e23540640aed15f02c206990d5f1ad45b14b6016bc2ab85b48b5f03cb⟩,
⟨5900,0xeb0588264120079,66,0x86d1168242851346428c891eaa522898493ac1dee3aaca1c14201c6c3db87b88e341c764f4456b970a24b4414895992cc294052a865e00b8039407200090c462d805af0b1e16632cd25a04b438e0328e24558b0c95e92c205858af60f4d2dd826204da13561446289ca618a3010f65c1009f0a242356032c59f1105⟩,
⟨4523,0x7582c4132079,41,0xe360e922b5c9788dbd0e8e5bdc394109121085c30b1e0e032dd854c0b6289881abe5b48b6009b428e235a8b5f16bc1446289051391ab1a644d58a61887b220a455809f00cb039428c059f1704⟩,
⟨322,0x7582c4132091,48,0x11aa5bf470012f129142b58b7b963c0284380c3940e3e21084d58a5e887b220a455805c01ca002428c059f17042e0a5b386c714bc2a605b486c796c22d7e5ae8a6214be144e530c065947129825af0b6016c51b2046ac0e4013e⟩,
⟨5856,0x7582c4150099,39,0x5bc8b7095ef1b7a5b80b0c1613084a4148a5e910501700728b82154a2da4271051394c3019636cc6c796c22d7e5ae8a6217050796050894916bc2d805b146c811ab03904acc09f12cc⟩,
⟨184,0x3ac162099,51,0x237446a86302dc227a870a17091c065c1c72216e02ddc0fbc1e58142138851c49490a2729825af0aa515302d8036ccb6916c51b1e36408d597052e082cf851801c8039402e00659156027c4acc9661356297a530cb6116bf2d74531043d9105⟩,
⟨203,0x34dc0f807883ac1980c806002c4152090,25,0xfb148e5424b690d902d985b1409280130cf613c8b5496ac18844a4851394c125664b309ab0fd82988530c05c1383⟩,
⟨293,0x197612584401d60b10480134092041,10,0x1ef05a90156004c1e596a91fb0530043d80b8⟩,
⟨293,0xd64892c23011007c03ac1620900268124082037,13,0x20a053a142857c04f0188a04947ec16ad298002e01758566⟩,
⟨203,0x99c46010007883ac1c20c005882a4140090,34,0x9970a2d5231185118a24024a3640a8494fc2d8a5b485a396c015ae5af8b5e00cb263e50149e896ed1fb052f065e110522ac4e0c46a93092cd25080b40925a⟩,
⟨203,0x4ce23008003c41d60c005882a4140090,29,0xd900a8e4c7c52384f22a1230bca3896ac2da4310851394c12d98325864b80cb1fb052f0a618cbc2d7e5ae8a62110501704e0c92d1309⟩,
⟨318,0x37af9d013383000820300100064022005,13,0x6300baa13182d40034011a5528a8493832d58237446a8052⟩,
⟨322,0x34dc26708003c41d60c005882a4140090,58,0x2df11a400723228aa414f929e04f4453695072a0c540c3858653148e151c61b0c971ab435b4b6616d2027c014833d84f207962374a3896ac18844a4851394c125664b30a618cbc2d9a5314b6117032d7e5ae8a62087b220a02e09c1879f24b423547809309002437200658fd8⟩,
⟨318,0x1bd7ce8099c1800980480104060005,6,0x9f03cb0cf613c8b5516ac⟩,
⟨456,0x34de19a08003c41d60e806002c414009003c8104032005,27,0x32188ab9668288c46908bb1680191450809e88ad72e0003e82851356298021ec88291562706325865e16c02d785424b6916be⟩,
⟨458,0x334811c07e83841ba0980208060022005,4,0x9b202748d20c5b⟩,
⟨2608,0x34de24b08003f41f00f107583a01620a00480104030005,26,0xb850ad72cfe4f44b4b8c8a28ea0728a5d14bd220a325865e15162da45af86c816c52d805af027183cb09e002e0b5694c0⟩,
⟨456,0x1a6f0cd04001f00f107583a01800b10500240082005,17,0x3de0b525c0051803cb09e00720b5694c010f602e09c196be1b205b14b6016bc⟩,
⟨203,0x26708003c41d60c005882a4140090,33,0x5310a66030427903cb188c5ab05118a24039023786c815092d8a5b48b6016be2d7805080090f011b9057d00658fd82d7e5ae8a6200b82706496846a9309⟩,
⟨322,0x3ac180098048010006e020,31,0xc2035c8beb00d601bc5e985a8007a091405180d80a2e5458a848052002613c8b6916c007965aa462316ac2d7c5af05118a24144e3f60a619383⟩,
⟨2608,0x8003e41e40f107403841b40d806002dc152087,3,0x3c04985925e⟩,
⟨2878,0xdd5e5d84ce10007883ac1800b10548240032005,60,0x243c4d907aa96952c2459f4b4094201c8e4f4456b80fa1b2028c06d9856b138817544e60630098c12ac01a0ef100a437241e596a91fb052f0a5d14bd298044142b311562706496892f130911ba5424aa50c9619785b14b6016bc251c04f8b6901420d2e032c46a80b810f64d5895992cc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3604,0x6eaf4df97708003c41d60e8060010406e0300100070032014,28,0x2d2a59f48d294201b664f444e20ad70c6014a4303843d0ad816f0b56856622ac2374a84954a2da4325865e16c02d783114a601383⟩,
⟨2878,0x6eac4ce10007883ac1800b10548240032005,51,0x3c042988dc92d3e1a7c1e5116600b001486db843b006823cc261088d0c6045f02ea85e41c28311459f16c02d784a3809f154a2a125b4895992cc26ac3f60b5f96ba29885aacb5694c010f645589c1925a261223740a10697019602e046a80d8⟩,
⟨1619,0x4ce10007883ac1800b10548240032005,59,0x4694b4a85be2cfa00e4a10154829f253c09e88a6d2a0e5418a81870b0ca6291c2a38d5a00a430d851803cb027c51c4b560ddd192e310894914c11ada5b30b5f0b3e25664b307ec14bc19785b34a6296c22e065afcb5d14c410f644149c1879f24b44c2446e81420d2e032c05c08d5⟩,
⟨293,0x4001e20eb074030016e0b1050824006e004,34,0x92950929f82d1c56b96d22d8050149e8931f2d7c5af0827142028e04a48b0096802d5237206e18dc70026004895992cc1fb052f0a6011052706050834b80b8⟩,
⟨203,0x13384001e20eb06002c4152090,49,0xad727a25c28a10167f2d2e51d40e517001b205458b6296d22d8028c064b16be2d78372494703cb2d525ab027184ef09e013c8329812502841a5c065930911aa4acc96613561fb052f0a5d14bd19785ab4a60087b220a02e09c1925a⟩,
⟨293,0x7f023810007e83ac1c20980208060022005,6,0xa3a81ca297452f4b5694c0⟩,
⟨1619,0xdd5eb273a221d0fc04001f80f907583a01c20da06002c4152041,11,0x5bf4a2c08cc28625168990133224c852f043d9105⟩,
⟨456,0x34de10007883ac1800b10548240082018,43,0x5c0034b8d900390194c09283cb2d5813c027916ad298021ec05c16c52d805af0a8b16d22d7c59f0afa168a2cfc5a54b3e80121b905a047ec0c832cd05a00a10125a22ac5b840659383297a325865e1105⟩,
⟨1619,0x6eaf64621d0fc04001f80eb07403841800a902080e0060020,14,0xb6d09ea266449906db86301b2029a44e217000c7236ccaa516d2⟩,
⟨1803,0x133092c43a1fc0cd04001fa0eb07083681a0087,20,0x205e398878791c7282650c48ab93fe288c4694a06947526ac52f0a5d14bb297a4fe88ab1649⟩,
⟨456,0x1a6f08003c41d60c005882a4120041,33,0x6530a1414700e414c010f65af8b6296c02d785a28b3f070b190659a0b401156220a5a54b3e8dc81fb057d0b40967c28404968b7094bd192c32f00659383⟩,
⟨456,0xd3784001e20eb06002c4152090,43,0x14cc29880c10a3a364078088c902840f604c404f2079626d062316ac144628900e400121b905a04a1015092d8a5b84b6916c0192c5af8b5e12b325984d587ec14bd19785afcb5d14c401704e0c92d00cb⟩,
⟨2608,0x375626610e87f03f019a08003ac1d00e106d03401800a904382040b405602080e0060020,17,0x16da13d42fe06db863017a429a44e206531b661c2cb5f96ba29884e0caa516d2⟩,
⟨2878,0xdd584001e20eb06002c4152090,59,0x3dc47238f0b15ac3000b600957185e326051816952d1458e4afa167d2cfc59f0b409420179218ec11c803b2a945424a7e16d2297a32f0b5f96ba298821ec882925a019652f862114710cf6372402903cb0a38289ca6180d809e45ab0a6080b800265aa494901c825664e0c9660fd8⟩,
⟨3604,0x1b22d36e68839011807403681b00d0054821c0b40410100064010005,11,0x3c2c7b88e47180003e411c96bf2d74147006c0c36⟩,
⟨203,0x4001e20eb06002c4152090,57,0x133724c836d85368a690c7055206d915072a12385038596952d1458e4afa167d2cfc59f0b4094202dc2325cb660b3e0a3801486e480130cf613c81e596a928e25ab06211292144e53040e400cb24b44acc9660fd8297a530c65e16c22e065afcb5d14c410f6441405c1383⟩,
⟨456,0x1a40ce865d84961fc08c84001d60e104801c40820380180080010005,18,0x6d911a514be16f831d80392a9053e4a7815072a0c540ca8497032d7e5ae8a6216ac⟩,
⟨2878,0x36459a20d884601d60e806d036015205a0208080032008,20,0x1c703850a50162d2c72585460002390a38036061b16bf2d74391c07c80122988370cb098fd8⟩,
⟨4523,0x375424b0d884001e00eb05882a4120041,39,0x49d06c78b3e0a8e03e452381c80a38014861b067b09e40f2c62314712d58325c94914be29823528b6616be25664b3065e16c22d7e5ae8a62087b220a02e0b4a96140024370cb098fd8⟩,
⟨5856,0xce804001d60e907083001620a90480104040019,35,0x351807c97001a981c2c21b0bc9007601481e596aa027c3118a3896ac297a531043d80b82bde5a54b0a00121b86584c7ec14fc2a125b488d5905625664b300659383⟩,
⟨5868,0x34de11807482a40b40380100064010005,12,0x1b2049d02998ad717a614a411c803701b05b14b6016bc⟩,
⟨5868,0xd3784601d60e905481c40b404101c0080032005,15,0x14cc298853714bc364093a0ad700ae5bb0b5f96ba29885b14b6016bc⟩,
⟨5870,0xdd5e90b3a21fc0db04001d60c005c029812c0790388104060020,10,0x45f89ea119a4c04321062a2e002978aa516d2⟩,
⟨4695,0x8003ac1d20e106002c415209002080e0040019,54,0x55d81c1051e0e5403d0352043410ac56b92741b205bb8266803400a426501e596a90b103114b760d4c2d8a5b00b5e128e2dc04d58a60087b0acc4558b0c96952c2800540090dc32c263f60a7e15092ab85b488d5905625664b3006593831a2a48d892b8f8f⟩,
⟨4695,0x4001d60e907083001620a90480104070020,33,0xd4c2d8a297cb6006391b665af0092928e07965ab027804f224ae4d58b5694c010f602e0b4a96140024370cb098fd82a2c5b488d5905625664b300659383⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5856,0x1bab12587f02000f007583841620900340104072005,31,0x20cc21b0a5f1a985b14b600db32d780494947099407965ab046a84d209e013c846e851c25664b309ab14bd2d5a530043d80b80acc4558a8b16d2⟩,
⟨1449,0x337424b04c0240082021,6,0x1e583de09e016a428516ad⟩,
⟨4695,0x10007583a41c20c005882a4120041,18,0xb7012571a2a5a54b0a00121b86584c7ec11ab20ac4acc96600cb0b524e0c05c14c0⟩,
⟨5856,0x12588c02000eb07402c4082039,24,0x2d8a3640b60131f2d78233494709942d58134827784f211ba14704be12b325984d58a5e14c0220a02e02b31156⟩,
⟨5870,0x10007583841800b10548240082018,35,0x5b14b6006532d78049494703cb2d5813c027913562d5a21ecb4516152d2a58500090dc32c263f60a8b16d2235616a405c14c02dc0495cb0c105601964acc9661383⟩,
⟨5879,0x334811c088027012007102e01340820300100064022005,6,0x10f85bc00e210c004e8052⟩,
⟨1619,0x3757a9d10e87f03f010007803ac1d00e106002a412004101c00c0040019,26,0x18400770baa16f01e596f7168e316c8d2940d28ea194c6a616c52d8052e8a5e96ad298053f0a8b16d201b000486e18fd8⟩,
⟨1619,0x8003ac1c20c005882a4120041,44,0x179228c001d823900a40f2c31d813e188c51c494914be29825af032980d82ddc5b8092b94bd10f65860af7968a2c2a5a54b0a00121b86584c7ec14fc2a125528b6911ab20ac4acc96600cb0b524e0c05c14c0⟩,
⟨1619,0x4001d60c005882a4120041,34,0x1d8052086c13c81e5813e2d584a48a608d4c192c325c32985a929f85b488d594bd298032f0b5f96ba298821ec05c13830024370cb09905601964acc9660fd8⟩,
⟨203,0x2000eb06002c4152090,33,0x3b086c23540a10d4c07b053f0b62805209e45b48b6003cb2d585af8b5e0a231448289c32980121b86584c82b00cb25664b307ec14bd298621ec05c1383⟩,
⟨1619,0x2020eb06002c4120040,41,0x5330a62091428e8d902910353021b003b11aa050806c03d82a1253f0b628052002613c8b6916c007965aa462316ac192c5af8b5e0a231448289c7ec14bd298632f0b5f96ba298821ec05c1383⟩,
⟨2608,0x1a6f08083c418006002080e0060020,5,0x14890c723258b5f0dbd⟩,
⟨4523,0x3c41d60c005882a4120019,33,0xd8f291014f464b8a471ada5b30a8296d22a8c5510aa5063b2d583108a5f14c114603f6065e16c22d7e5ae8a62087b1b7a16a49c180b82980147032980cb⟩,
⟨2878,0xd3703ac1800b10548240032008,38,0x6c792740a7a2cf85238d6d2d985414b6915462a88552831d8c4628e25ab040c14be29823f60b6116bf2d74531043d91051b7a16a49c180b82980147032980cb20ac46ac95992cc⟩,
⟨2878,0x7583001620a90480064028008,32,0xb501ec02ea87cc13281fd01180db70c62160c321148d2a94542431c96d2192c5af859f1356197821ec2b311561b7a16a49c180b82980147032980cb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<93 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7800ec0e4003a007200e070a0037006c00d401a0033169a00c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xf801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210041008000fc01f003d) else (if page<3 then 0x1725bd005b80b6016a02d005980b2016202c00578a51015c02b405600ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011404940e500890110021c04300850108020c0410081010001fc03f007d else (if page<4 then 0x1ee5bb007b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032806480c8018e03180628f350188030c06100c1018002fc05f0b3a017a02f005d80ba else 0x27004dc09b0135026804cc0990131026004bc097012d025804ac09501290250049c0930124024604880908120023e047808e811c0236046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e0418082810402060408080810001fe03f807e80fc01f603e807c80f8))) else (if page<8 then (if page<6 then 0x2ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc0574593815c02b605680ac8158027c055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501492dba05200a381450288050c0a08140027e0700b64813d027804ec09d0139 else (if page<7 then 0x36a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a03325bf00cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc05f40be017b02f405e40bc0177 else 0x3f207e00fb81f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d203a207400e781ce039a07300e481c7038c07140e201c3038407040df81be037a06f00dd81ba037206e00db81b6)) else (if page<9 then 0x47208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa else (if page<10 then 0x4f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241167c090011f823e047a08f011d823a else 0x56e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05160a28144814605100a1c143028505080a0c1410281050009fc13f027d04f809ec13d0279)))) else (if page<17 then (if page<14 then (if page<12 then 0x5ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8 else (if page<13 then 0x66c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e16d405f60be817c82f8 else 0x6ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337)) else (if page<15 then 0x76c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc0377 else (if page<16 then 0x7e80fcc1f903f107e00fbc1f703ed07d80fac1f5095707d20fa01f383e607ca0f90b6b03e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7 else 0x86610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038b77840d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f5))) else (if page<20 then (if page<18 then 0x8e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa115022984522e041144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e4b6c8438086e10d821a8434 else (if page<19 then 0x96212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d02398472 else 0x9e613c827884f009de13b827684ec09d613a827484e809ce139427204e309c4138427004df09bc137426d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2)) else (if page<21 then 0xa6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f4 else (if page<22 then 0xae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415448d585500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a8534 else 0xb6416c42d805af0b5c16b42d605ab0b5416a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c796f90b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba0573))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xbe417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b3 else 0xc6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f3) else (if page<26 then 0xce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032906510ca0193c327064d0c98192c32501420c92192032386460c8a5c0032206430c84190431f863e0c7a18f031d863a0c7218e051806370c6c18d431a0633 else (if page<27 then 0xd5e1ab835686ac0d563cb435506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec2d4867a0cf219e033b86760cea19d03398672 else 0xdde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b0))) else (if page<31 then (if page<29 then 0xe601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f0 else (if page<30 then 0xee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc3990731 else 0xf601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b90771)) else (if page<32 then 0xfe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b1 else (if page<33 then 0x105820ac41508291050209c413082510485bf841188221042208040f881e103a207040d881a10322060b720817102c2054b7d8814102620484088810101e2038406880c101620284048808100e201840288042dfa200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f1 else 0x10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f0b73883b107420e441b8836106a20d04198832106220c0417882d)))) else (if page<40 then (if page<37 then (if page<35 then 0x115c22b445608ab115422a445408a7114c229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e else (if page<36 then 0x11d623a847488e811ce239847288e411c6238847088e011be237846e88dc2dbc5b7cb6c08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af else 0x125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec)) else (if page<38 then 0x12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095612aa5b540e5895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c else (if page<39 then 0x135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb89762c6a25d44ba097312e425c44b8096f12dc25b44b6096b else 0x13d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275cb7489d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa))) else (if page<43 then (if page<41 then 0x144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a114a28245040a072dd028185028a04140628083298a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e9 else (if page<42 then 0x2e1629905318a6214c2298052f8a5e14ba2970b7b0a5b14b4296452c0a5714ac295452a0a5314a429405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228bc5171245145a28b05158a2a145228a05138a26 else 0x154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45330a65)) else (if page<44 then 0x15ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b20b718ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7 else (if page<45 then 0x164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae6 else 0x16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59e8b3c16762ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b26)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x17502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c7010b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a else 0x17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba9) else (if page<49 then 0x185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea else (if page<50 then 0x18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a else 0x1948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908299cb6d8c832dda20b86410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc63916ff18e231c06378c6e18da31b06358c6a))) else (if page<54 then (if page<52 then 0x19c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca5 else (if page<53 then 0x1a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a5b8868a0d131a2434446880d0f1a1c2ee86868d0c1a163428b750d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce5 else 0x1ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa013706a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d22)) else (if page<55 then 0x1b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad2359c6b30d651ac8358c6b10d61 else (if page<56 then 0x1bbe37786ee8ddc1bb637686ec8dd82de0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fcb7d0dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da2 else 0x1c365bc43200e1a1c32386070b8e161c2a384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7008e001bfe37f86b40dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f9107c1be237c0b730def1bdc37b46f616f51bd637a86f48de81bce37986f28de41bc637886f08de0)))) else (if page<63 then (if page<60 then (if page<58 then 0x1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c544bb87148e281c4e38987128e241c4638887108e201c3e387870e8e1c else (if page<59 then 0x1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b else 0x1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f92e71d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b)) else (if page<61 then 0x1e303c5c78b0f151e283c4c789070b1e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda else (if page<62 then 0x1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f341e663cc8b6988381e623cc07978f2e1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f19 else 0x1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a))) else (if page<66 then (if page<64 then 0x1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a else (if page<65 then 0x2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda else 0x20b0415c82b00cb20aa4150829905220a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a)) else (if page<67 then 0x2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a421084190822102420083f907e20fa41ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d1059 else (if page<68 then 0x21b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a121405bcc84f909e213a427084d909a else 0x222c445488a17082e0c444c88911112220443c887110d2e024430885910a2212442088391062208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d9))))) else (if page<81 then (if page<75 then (if page<72 then (if page<70 then 0x22a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc5341136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f80b8223c447488e111b2234446488c1117 else (if page<71 then 0x232246408c7918e231a46308c5918a231246208c39186230a46108c1918223025b708c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c4b6b917022de45b88b6916c22d645a88b4916822ce45988b2916422c64588b7c116122c0457c8af115d22b8456c8ad115922b0455c8ab1155 else 0x23a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192)) else (if page<73 then 0x241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e02de4477c7a411de23ba5bac8ee11db23b447648ec11d723ac47548ea11d3 else (if page<74 then 0x24a0493c927124d2498492c92512492490491c9231244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210 else 0x25224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b125524a8494c9291251))) else (if page<78 then (if page<76 then 0x25a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a509499292 else (if page<77 then 0x26224c40987930e261a4c30985930a2dca4c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef220a4bb497612eb25d44ba497412e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d2 else 0x26a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b04e6266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c509899312)) else (if page<79 then 0x271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c2db44dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a91351 else (if page<80 then 0x279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390 else 0x281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0)))) else (if page<87 then (if page<84 then (if page<82 then 0x289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4b709428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410 else (if page<83 then 0x291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f else 0x299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f)) else (if page<85 then 0x2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf else (if page<86 then 0x2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f else 0x2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f))) else (if page<90 then (if page<88 then 0x2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f else (if page<89 then 0x2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf else 0x2c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f)) else (if page<91 then 0x2d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b289650 else (if page<92 then 0x2d9e5b38b6696cc2d965b28b6416c72d8c5b14b6217032d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b489690 else 0x5b48b6896d0))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 3, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5891) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5843, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank29612) j)) : ∀ i<5891, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
