import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<93 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x19c2f8502bb018004062eea1b02bb166a40200704705a2eab4f01e319150a511f30090810180f02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201b501cb2fda01b0300e020827222d19210d0401c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190403348b01e10f0c03018128100c090230e002cb20510f072907031b02bb019609021f20011e09033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040306010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef03aa080f7a05021001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,567) else (0x33e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040220581e020608020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a033383224f1329100421080201af143c031e0502318a018040200404318a0180411f181803050800,497)) else (if page<3 then (0x36e605300f1c05022f33fb3d7238050401c027020431c61b213807180818080334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060230a402ce0408057358070302bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080201e01c03120a49060531881f1c0445572907080271018007071206060201872d02a52d32a8045c350803378a04251004032eef02b33d0183201f05030c0901071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309050800,579) else (if page<4 then (0x2d02a5318a01cf0821060332d72d02403817190918090301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f07090403430a290a0702050306070a0201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c142404032d3488713e2e020208070c04140c012f9002f8041f14240f1a13090101b55b01f72f8502eb018146070330fe0283302d2b0f193010040b09180708021211012eef02b35d234f08092208020601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0233fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301b702d22fa60291520454070333d43003040c1406030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023298370602205049070330a302a33d350e403807033192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c350f1c0c050700,636) else (0x2f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e06020708090315031d0c080202850804032d080705080201c01f190703021f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc260918060430b501b1100f091206071909034331d9021c1f061a0a07100a02318a018040200f050334e9447c0f2808030e08045c02fd31d9780f0910170a0707090c02328a0e1808060c17110705041b0c01318a0180370a1621011a080133d1611638040236da250335040301bb140c21040332a55940241b091803180901039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d0318a01cf08210714050800,596)))) else (if page<8 then (if page<6 then (0x34851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a060201e133842a061c06085009320a01038c0c090329050436f210020510038c1c09031904062d090131e623081878050201f730cf018010313706023192740c2f1805032d33a402840838410e010207180b04030c090315050407080a0f080719070204872ee903a728084f060332c62f08060201a0060433c6280f062208112b080132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e09022f31d902df722029060301da071f030403050202021b060401d60305021008071908035623018703045b34b801a2030501c01f0811040303860d01020712060711080a030187029032d57a3a05042f34b86e0c093106040907060a215827090107070b0231a93001873a07010624080130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f11070321050900,625) else (if page<7 then (0x1c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e010702041420080501910f09181a0607051c09023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c0198030102cb0f0611110818220182090101b4338323082830060231bd460a04018c150a07020335050a090107030c09631401018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c080102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a1804084909015b01e332dc360233080202031d0b0236de080c030336da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807030c1217780e0234b97107010502041d080236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c0103040440050400,605) else (0x2b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d21920070413060302de0623100509060302e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c030080704023003060621060600,380))) else (if page<9 then (0x1c11f18030402bf01c329040807090704018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b6231820071806022d31d301b81f09100f3a08670a03019d5a2eac02bb01c0160a10080336d701086001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b0101e019040205050707010a290609060516070201c020100f0306060130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e32201801060f07022d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e09010216070e00,547) else (if page<10 then (0x1b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af30081104045b34ab0801b8040501c001060f03020430050501c1010633c6404510052f0605348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f20090117070131e628180f11030409030902328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b06022b0f081977050331b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c0201807050c080700,568) else (0x4a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201036201032018020230010310100202018d333f03033001031008080301400103200206030120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238070109040061480c0305073507420f0f0b022d33d901d9020510080741090101e0100807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f7804022f8602a33d350e4038070233ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af14350303019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a8040201972006022d33a95001a80711100f20090333ae29018803057131e601832718051c080800,443))))) else (if page<17 then (if page<14 then (if page<12 then (0x34e3010133b0010132bd01010492010131e601e002010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc0309090401040101020b020001cb30f7010b091102013c1f0437370d0103860d01020203303008013598137e0e01070218160a260b01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136de1110080719060336ef1008070811060336ef1008071108060336ef10080712050401b7091f08090107071f09013d432f301907051a08013192740c052a11071911150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702379903041701020c070236fb1b0a170304080708012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b6083201070197090210300202202010090400,432) else (if page<13 then (0x10100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b0305038c0c41030436da113c030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e030401d101f90f3a071306043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c0800,503) else (0x201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111f180704423e601f060b0f0a080435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c02023010040d0400,424))) else (if page<15 then (0x30e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a0140010210010202200201019e32a9280f051c160a041d0a0108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109671e020f0b00,420) else (if page<16 then (0x432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a020330b801c03f035505032020020220010310101003016e2f8502bb68582006031b02e00b01971910060233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f09010180403f0a0711060240010320020e030132df02ad21040d6b0708094b0a0203db2f8502af5b045c44070201c00f3003061b0602348f69671d040336eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d33201807050311080032af01032eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f0302043806012eef03aa085e2b0501500a262604022f8602f01b0f0869062a080104872f8603a9096127060132ae01801f0819480820080103aa31e80a154005060201c0300f03021c100700,548) else (0x101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e3380061277050233cd01037131e67a030333ae4f02033392023b030333980104329118370303019d2f8603ad022b400602202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906022f8502ca051123087f090809024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f01802060f091801110e01091509012f8503ea4010110500,408)))) else (if page<20 then (if page<18 then (0x380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407012f02d32f8502e05340280715090132d93303d7280b0617070236e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090508023697430438050401070903100b0132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a1830040213038c0502160204122b09022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010101b430f75001a8040321170901060821010701150257130131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101991040110600,560) else (if page<19 then (0x2040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c04150300,452) else (0x338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012f8501b301c01709220e700801308a01c02018031606022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea01ce7c442030012c1a290a0130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c050901400103200404170400,457))) else (if page<21 then (0x20010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee02032f33d4019a030320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb020402eb504f030320010330a402e03a0830210f082009022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c00303400103200206030133ac30343e04020a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e0191180800,470) else (if page<22 then (0x7c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a080001800101062b0f081977060133ac30077004012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e133c190600,414) else (0x1f731b7018024040131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231d9401073040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a050233846b0304300826070101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c04021b0400,422)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x30b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a080130da0c0180052a11031d08022f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f020634c2550b1f09080f030608110b02400103200202020180601f060b300603338f601f070a0729070330e201ef5a02019c0711072302041801021d0f003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc03030608301c0700,506) else (0x359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f05043191552b400f300a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c090101ff0608221805024001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c060235af019b200a07110601400103021002021b01cd01ff0c270e0f0702080810030120200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fa8018a01c32004170a780801338201be054a73050130b201bd06242108701e0800,519)) else (if page<26 then (0x180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801019e2f85028b5543283f070230a3028b5553180f060332ac01804708302106010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a0801713191552b400f060432ac018047083505030180403f03020418070134881b023c5f200a07022b280850090502018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050235af3c4738040331bc3702b7030732c4690282030e2a50301109020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c040432ee1031601f05042f33ab3840152f3c07081917090c0334b8757c3f040535b03b450a30050535af010734b07d019b2003060810200900,550) else (if page<27 then (0x40020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f8602ea054a0a264007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a01042eef03b3084f040232b80908460402404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f030320200202432ead01b201f80738081820210a00,425) else (0x7132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c090101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404250300,322)))) else (if page<31 then (if page<29 then (0x3383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c050330d002c42107171106033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c2007013291186818040131fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b8010432d7350e720e050132cf3010018304022e319601c01f19290603339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d1301001830204280700,468) else (if page<30 then (0x21e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a030333ae4f0203019d2f8603bb1f4005020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a0702019d32e002043291183737040302fa21300303019d3390020433de4f07090402300808030131d802e012312f05032f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211906020b06017f1905032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b10f012001a10501018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a9020232930180280300,460) else (0x7131e601bd03027131e030100183050201cb2ed803ad70040201b430a302f210306b0602338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b377030334e57202032f34bd026b1005022d35b0020331d90187020334dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe010433df010535b20e79030434b9010634a90e7801070140070110010308023e030131d901870803030233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d70186012020290600,434))) else (if page<32 then (0x2080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c7087804023397022051040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d022c0400,399) else (if page<33 then (0x1f00f020501f106080306050301f00f05030401ff030204040332f37c010e070218070201f00f050517050235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c02067131e66b0f09050434b96a010d01070218080301f00f090315031d070101f00f0622040231ff01866a0f031e060333b301866a0e01051c07080201f00f090318041907011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060231e652100246050201811e213f04022f8501db3001cf060a20070201ff030607110f060230a402e02b41020c28070302e833f60810040401ff060a030401ff050407180811070132f10e061c4e220e1208022f85028b0180401f20030e0801019e30b208565f0625160911063f050c0e012f86028a019f08191f29070232c5680282020118031e4f0908100f090e0235ad023c7f040430e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a080202e93383340f104021070235ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe012602081806024008082f0400,550) else (0x1004020202023c030110080202020602020404380301019d2f8603b2030402bd019d2f8702e24f2810300801019d2f8603bb1f162a060102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c330603019d2f8603bb030402e05b1f0303019d32b810180403318e07090f20091916080332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b070133c43737030235b208061032301e20080201f831ce184f040332ca010433c6010532911837300709060101800103400808030134a217092048380a063109002f8602e012030302df0b073178050102e00b2a0e186006012d2e31d902d10e340e2851090101f00f03020438060101ff0603073105015b33b301866a0708060433b301866a0906031e070201f00f03021c050201f00f061b04027131e60207029031d00185030702eb32c21303075b01e332c4116b0306052d33b101f001020c06040192020b01091820300800,489))))) else (if page<40 then (if page<37 then (if page<35 then (0x1e21070704053f070304090712070201b718290601210f0702019b1c190703170502080a0a0201c0380728080502182006010512010908070a0201c038072e020502101a06010e050531a501b13708101106032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219080332ee08080511191107090f0a470a0d01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a0605012d33eb01800d02200e3b080401804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da350a0e04052ee902e73f1107090712560901019c32904f030230a103a3020333ae18370302019d2f8602f04b0403019d2f8603902b1f0502019d018831b0030431fa1710101840060110023e310400,497) else (if page<36 then (0x1fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c050235aa40481e2005025c33c6211f51171e07020401022f33a3020196026401020c090435901b027c0e050534b96b020b0135060336d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01400102080102780602030133ad01fe04112d3e060532fb02b0150a2305072e32cd02b0080d111c023c090533ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f51506010f60070131b601c03828015f0601101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060231d702e00310080720070431b601f803030f050401a33f070710050331b601f80303120d060302b803152a040501cb380717040432f9093a0709071251360900,527) else (0x1f902042104022d35a402052f34bd0265060819070234ab086521040334ab08066a16050334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b33cf0e01202029161009035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f12060132ff05124058050234b80a0840283006022e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070232f70805019304032d33a901ff03052f33ab018d720819060334a20f31480f05040199070701071206035c2d33a901807818060434a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a2906025c32c901800606730e0310090301fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a1907370800,548))) else (if page<38 then (0x1f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705032c5b32cf01f804065b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d060101990707080120060201f807140d0f11060134a20f0e032069060301fb04031e17050234b208204c2616090701039a02060105080404080414080c01010605060709061a06380a00018733c82020018a050103af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840050434b306111030191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c072121370900,495) else (if page<39 then (0x7e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060135af027a0212060a0219070a0133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d0701018732f0031b09380711010707110e0d022c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b1180191061220380900,503) else (0x2043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c04403b0400,460)))) else (if page<43 then (if page<41 then (0x31fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f020501050c101d030e070302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a26190702010710090202ce040f0f1a18060301fd16290502110960080134a2070e221917060202d3328f100810050233cb0103019d5a2fdd01f908050202a4161019070a15070302b1151102170a17070402a515101905020a100502590b0101f72eac018b0284040f090405570a012e338f0818040230f301f9261907050501991629050202180f510901162b0f2104021001b0102f0501031018500a0132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070231d20201be02201f060332ec490e10040301b40101f62ecf019001cf290711480a0102e608080511190a0707090f0a0c021801a8182709010e09011701470c01019d2fd502023801c003041f021e020711263a1001019e010532a7010431e641102831050101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c12783f0900,571) else (if page<42 then (0x30891b018301dd030e020848010a0b03040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa030203050233811c4601af0a093802031a0f01300d0135b2047515040235af7c070e04022ff602cf7c0c0905022fd9029010203710062a0801463e7b122a0901060b10160711270e01021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a060134c9070f020707190701019c2ee902fd09202048070235af7d0c1208180601318a0180080632050234a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab02072d33a901f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af01891214040201fc030903150f0c070134a2110f20411f060333d8510193041805022c5b32cf01f8071107071109022f8502b301800e32050335820408057b1806035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d32910180400400,547) else (0x180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021504050f040b0818101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030135b10402082b0f0c1015080a02020638410400,362))) else (if page<44 then (0x30891b5101f94050060331fa01e30d501d050333b20a062b100f090116200a02081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a502025b34e5220180040133a106122a6f050101b530bd02c601406106013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e40080131f0018801b608330e21013f090132f91b213f040232f91b322e0402338c080204339301402130050130a402d20d231731071021090101f0080703040602060103021c0701368b072807091906011101112f3f0502110140390612060101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d0403180103080802470400,411) else (if page<45 then (0x1e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd0273040335c0423703030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b9010634a906087801070120080133c8160a08711f060110010308021e030110010308041c030101f708060a1805011010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030334e801045b34e60204348e010435b2010533cf019707030333e76719060110060102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d101892008490600,361) else (0x20010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d070301f92fa801e0244316200702600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06013201ae0b070a03031009160a02080d0230e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc081602134c0700,479))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x20010310047c030120010310010302087803012001031001030240020201bd23100e014006010e022003012f01e332d57a02021e07011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331cf01e31b030431f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e0601380a070201f00e0105410206022d30b51b018301ce12100f4109030f050119040633bc06110416100f0901390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c0309474d0800,408) else (0x349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e0201804f0400,378)) else (if page<49 then (0x8100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200,363) else (if page<50 then (0x32eb0e3249040301ff030204081006015a1b0b030135a90f08294908060a080106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eac03ad024104012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300349d01022d349b02022d3499018003010e1101053b3f060101d001fc020401807c02012105012f35831e621e050102e0150261190501349501042f3493067a065a06000180010108021e03010804020202021c590400,387) else (0x71216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f02060f06030705050501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f06030835060201e01f060338050301ff0603083005030196019a0e110403020b08050196019a0e1107020803080546019a1f07020902131a050a0201e01f03060833023b080133ef01045b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a0a023d120601d6040d070208010203010f1a05131103319c02ad0718093805021101270b0134c20103135a26030130fc02d30e0a6805023395016118040134c2010333e76d020234f0066703025a1313600400,538)))) else (if page<54 then (if page<52 then (0x801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b201032810610300,341) else (if page<53 then (0x34b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010135b20d2a103805022e34b7112307070907120e100b0108020e03010804020202020c0301018b33cf050182040201e532fa2b03030d235703022f31f302c50a0702170901460a022f34bd021c0e0c02043709022d35aa020334e57202032f34bd026b040302e0432f03030808080301100206030110040202020204030101e333cf0e7907016907006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331008650b00,432) else (0x273020035e1010101e134d50201358d01022d358b02022d3589018003012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b08060202060202040408030130ff02df6a09077106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07002d35b602013481010133d30101019d32e6020132d00101018801010180010135aa200472040133d010205e04017132a30241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d101f80e081002200f310e6a0b00,399))) else (if page<55 then (0x7c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090134a301021211051e1b01230a0134a30e08120f12070721100a0134ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a390204780700018001010206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc010101800101018933e17303012e35a2670301349e01032f33f10261040103dd2ed8039146040108010104730200,431) else (if page<56 then (0x359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c03806012105011b1b02b0150a0908301a090103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102e01320180711060202d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6120f1b2808100180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c047b0700,463) else (0xa3505040107070901170a021b6b180401d90a03060f090502b0150a09080729031509022202af11010f3f060302c9010802bd01081001b01020010e060402d9200107071006035b32af019f1f3a05040198019f0718023806042f8501b301c01721050401cf0108019801a60208019f1802201805045b32af01b707231706041001c0020701a618022804061001b0300804063e010701af290a03070607070907050312170906010606030703021a040803020c0e021e1a070502840e1122040602d7021e0218050211080201e11707050c05025b30e11b018301ce120e020f380a0301e019060533050330e21b01833801a503100f08052744021601dd030709030c290b040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d10070401b201ae0a090f0819080f0903141104080703090c080302ca4603071001030b080331e9460a04018c1511020305300b05308d02d70208319501cf0a201005050a01b60a20030d060502ba100a160a070905080401ae110a042c04010a080316121703070710070809031001d010080a0706032e070a0301a708120906330604029f380705041808050909020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b060302b61e122104045602eb0e01091006040f0707050b030806080205170303010d040101870900,583))))) else (if page<63 then (if page<60 then (if page<58 then (0xb029d07050c140e0a04060c02080e0e020e2306070b05021e19071308050201af181910040401c02007090f0503200b05070305030708013801a81b04050330070301c020020501af18191004041c140c0309040f070302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030802100f07032f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de02100803060401e01009020405031b01830401d90e05080403410a0231a701de02100b04033e08025f010b019907070802100f1130090231f3018801b60812080707050804030d0b04110704018801b608021f020f0f080301c0032e03045001af11070917060501b728080a04045001a807210f11010e08030106120f28050401910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807060301f10703042105020804030d09020425080301c0310e051c0502162a01a016080602020108040b071701170101871200,515) else (if page<59 then (0x185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09050301b7093f0315050202bc010838019f09100f05053801ab0d0b04191007030f05230305190f200304190f02061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e120070305308a01c0200804030907080302ca3f070307100106080301d70a1a04040302ca460307110303070301ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101c020071701110701870800,502) else (0x32a101be2119040401cd01db070305070f211104060e10019f3b06010707080301f107030410050201f10707050b050201c807180139050301c901076001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e0604101117030502bf0611020f0811070501e920020602d0090f1108050502fa010602ee010601ff030e0b2a0506100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a050212090130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509130602029e152c070e040f070218070804111f06031f0804111b05040804240804030f01870800,446))) else (if page<61 then (0x210612060e050201c0300f03035b59338d07020f29070806030b0101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d302011b2e2162019a03120a070a490b0110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202b1070831040402b8081021090e060202bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f12050433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba150901112706020c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c1428050207080622081117070202d10806123005032d32fb01c03807101201870800,499) else (if page<62 then (0x61b0f190404040309040b0316070401c103111020040807031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0901070106090802182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af120620110710080201e3028d432ec70830025e019f0f21290c032f850107028f432eac01b301c00505432eac23019001a61a060531f102c61102200504019801a60a0e02080711180903019001a6180220011707031001b01028070907110801321404030a041007011801a83f05040107070504090f0c01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e100706031f1a030201091504080302b81807201f02060302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b0335070202b0150307090c032908031b01833801970e0b080f20090a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c03090303020401880a00,586) else (0x2d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d2807031e01880800,414)))) else (if page<66 then (if page<64 then (0x1fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a012101fd020903070e200e240a0102c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac0730030402ba29070908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0102bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a018a0700,458) else (if page<65 then (0xc0440030120023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c140c0321090132fa0105300f04031a080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301cf18020601e0070907080302018c080033e10101019d32c6020132b0018b0200,388) else (0x1e01f020501f00f03020438060101c0300f03021c0601152b0f0819050101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b371105011b01a401a10a0203020a03042a0f0c0101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c0440018d0400,423))) else (if page<67 then (0x1004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080120200202018731fa020301f72eac038a03033010020233ab070920040101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d329709080402071101061805042f8502d307060b1719070802020602020404180301062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05043801900700,427) else (if page<68 then (0x2ca0106051c01110a04060c060a0d01241d020109120109080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e030120043c01910400,388) else (0x202002022018020233ab10100804013501fc020701f10312132018070701400103200206030131d902cd04182024060201bb061f011e0502018b0201c03d0502040602110a02400103200404030101f103120a40050301b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b080101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c10070102b30428070e03010f01960900,397)))))) else (if page<81 then (if page<75 then (if page<72 then (if page<70 then (0x2b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e41070131d702e0120302349101031808020233d001045b33ce1f030302b70718030333e801045b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805020708060a1805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060132d801e00e0a07052b070101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a013a18020110010202ca0f0622190710070101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a200801990500,391) else (if page<71 then (0x3901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060130ff02cc02040d3a060202a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070131d84c64019a01140a23080201fe01091b040301fe01180c1d23060101fc03041e1f210601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c04021c46019a03120a093802030a0120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b61c02011130019a0700,429) else (0x3060718080302040803018b01ff0603080502060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f019d0600,422))) else (if page<73 then (0xc1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a104001b1b0196019a150a09070301e01f030204083007012f851b02b0150a040508032d0a010309080b03060b040d1c0a01018b01c31c2003061807014f3c26019a03120a07190901170c0104111017030e06020703021c1703020c0802018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327030204081001a00a00,420) else (if page<74 then (0x40010310020603014001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a704040402041e070202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70930030401b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040801a50300,361) else (0x2f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e070134e301032d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090102b0010732ab01f8070708122107020201020199070f1220010e0701291001ec030d170409100406090c016f31e04003020838020230100202019d329007090805012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f030207360601a90800,440)))) else (if page<78 then (if page<76 then (0x1f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110010302083803011001030220020208182003013001023e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01014e0201fc0104142b0d08013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a171010050202a40a030f2005100701339001026f32a3020201f72eac039d0201ac0500,373) else (if page<77 then (0x1fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a07070220080201f80705130a1f060202b7070a07070217090101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102001b6060042010140010101fc03123804012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c0301100802020206020204043803011228020110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c1901b00800,408) else (0x3c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc020121040201f903031e032006014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f107050c070722070101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e07031b4001f7080603060501990707080207070220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101fb04111004035b31cf01f906110e0217080201ff0819030c080901b80800060240030101f80304030e310601080103021030030102a4020d062d05012d32ab01f80711050332ab01f80707080210070231d101f80711040402b007070a0e02210701080103022002021010200301020d060a04021d070101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190701b70800,502))) else (if page<79 then (0x404380301020e0202040c0202080830030101fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414190501029d010632a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff0405080b0520070101fc031216040201fc030319040301ff0301180c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e01bb0500,409) else (if page<80 then (0x80808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c030102063801c10400,316) else (0x100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a81003022d34b202032d34b002030808020201e333ce0f030334aa010502b70708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec09200302081802021b02d11903031010020210080801c90400,330))))) else (if page<87 then (if page<84 then (if page<82 then (0x60201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b1180506040134a90e1101050501349c01022d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042001cd0400,321) else (if page<83 then (0x2ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e1040034f301011c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f850102432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080201d70400,359) else (0x20802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034e301013381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d029132fa0c04025b34b902033385010334b1010402be010402ba010402b7010402b3010402af08040201e40500,307))) else (if page<85 then (0x1fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c01ef0400,296) else (if page<86 then (0x1cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe029b0200,278) else (0x19f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d002c50200,280)))) else (if page<90 then (if page<88 then (0x19c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a402e90200,278) else (if page<89 then (0x7701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a003890200,271) else (0x5303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c03a90200,220))) else (if page<91 then (0x2601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015803d10200,216) else (if page<92 then (0x2b36d302002b36d102002b36cf0200018701015901012b36a302002b36a102002b35f702002b35f502005901012b35c9020001e101012d01b602015901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012903fb0200,272) else (0x2b37ab02002b36ff02002b36fd0200,15)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5891 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5891, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5891,0x197712584041e00eb02080c0040019,22,0x29e853f12ea35a86d716f60c985bc065896ee2dd84b0062d92e125f453c466b96ef2dd453d46ed8528⟩,
⟨583,0x1d60c005882a4120019,20,0x48e015406f83d400245c0c6f1164420fa157497092fa1ffc22343448a1920f84ecc8a414f1⟩,
⟨1373,0x10107583001620710208080030011,45,0x14bc1b5c374432680c10bc41efc26e838e070a020c22108e60c6e53b84d504e00ae646049d980132db213f0b6e94f11ffc32c466b96f62de05bb0a96864f2af65c08b7712bc2db813f88a4138525c24be84468ddb⟩,
⟨583,0xeb06002c4152090,28,0x1b5c2648a5c86451ad41574b7b16f019625bb095e03d42db813f027f02470d12286483e12e125f44e1466b96dd29e222348a413b3⟩,
⟨1373,0x4041d60c00588240082018,24,0x1ad45bd832296f00ef05bb02ae873d25780f50b6e04fc09fc4b8497d138519ae5b7444682470d124ecc8a414f1⟩,
⟨4220,0x1b2308083c01d60c00588240082008,31,0x16d839e85e20a3a130031f06630c9e00d4abd953a2e0435a8b7e088d0ae600486f1164420f0091c97d12e11ffc1a249d9914829e2376c294055d⟩,
⟨4220,0x8083c01d60c00588240082008,37,0x7a62dfc09cc6b415042aba5c08abb957b0268199039d14f22dd85bc0b7b107c29da5bbcb7514f5111a00486f1164420f0091c97d12e11ffc1a249d9914829e2376c294055d⟩,
⟨4220,0x4041d60c00588240082008,35,0x52e43d68cb204e65bf0aae97022aee55ec09a06640e7453c8322907c19ae5bbcb7514f5111a00486f1164420f0091c97d12e11ffc1a249d9914829e2376c294055d⟩,
⟨1373,0x2020eb06002c4120041,17,0x16da2db80f5039e8055057e41f02ae93b300243788b221078048e4be89708ffe⟩,
⟨4220,0x65dc3e010007583001500410180080032005,27,0x5140a020d6a1a6603dcb7b051d00c45c08b78073d02ca5bb8b7609aa2db84b004e496da25c24be89c294ee29e20bcc2b993b3⟩,
⟨5891,0xce887c02000eb06002a00700300100064010005,22,0xa280d33280809cc6b500f72ac25bd8b8116f002681474b7716ec0e7a059495e12e125f44e14a7713b3⟩,
⟨5892,0x1bd707883ac1800b10480104052019,31,0x51405ef8d33007c09cc0af95612a5a53b8b81805507a841f0294055d0d124ecc8a414f12d625924446813400243788b221078048e4be89708ffe⟩,
⟨5893,0x6ea83e010007883ac0d2029,14,0xa008af028a01e086998d501964335cb7796ea29ea5bc0b7b16fc⟩,
⟨5892,0x7883ac1800b10480104052019,47,0x35e42a9941a012c5140a9c14012abe068c05e9705189832c86c596fc2ddc5c08b820cd72dfa53d8b7796ea29ea528862e170300aa0f5083e05280aba1a248a414f100243788b220ffe2d62592483c12fa25c2091c44693b3⟩,
⟨61,0x37559d0cbb092c3f810007803ac16209002080a4032005,41,0xdd023a629e42e58663005a55dc559155d2ab855845f400bd047e02583d3003d2dfc32c8a778d682a085bf0b7714ed19ae5bd0b7796ea29ea2234344914829e214a006f805507a85b7062e0134⟩,
⟨61,0x3ac1800b10480104052019,50,0x8e98cb21ba2172c6b509da0bc4110831e803e0354057cabd952d2e0400f4b82013429dc335cb7796ea29ea15ccb629645002a037cb6e170300aa0f5083e05280aba1a249d9914829e200486f116441ffc5ac4b24907825f44b84123888d⟩,
⟨61,0x1d60c00588240082019,47,0x5068a280dae1ad414fc2210bdf15e22fa401f0174047e02580af953a2a5a5bd8b8116f02ddc5bb039d003d18b85c0c02a83d420f8037c29414ee111a5ac4b2480121bc4591083c024725f44b847ff068927664520a78855d⟩,
⟨61,0xeb06002c4120041,43,0x5004a280d6a2dec1e8069996f00500015809a0cb12dd81cf40b292bc13540f50b6e04e009f813f801e855d1aa04e1466b96dd29e222348a4057323024eccb58964900243788b221078048e4be89708ffe⟩,
⟨61,0x758300162090,46,0xa280bdf1a6635a801f00b50a3a03dc28f01340e7c0f84ab0952d2dec01544cf04fe2e045bc01ea09ca2db85bb8b760a19147a28f8520803d00245ac46f116492c8841e012392e125f44e147ff14ee29e822348a413b3⟩,
⟨583,0x2000eb06002c4080029,49,0xe8b1eb63d0cb34961406b45ab8b58801c28a0399455b14010f4634cc6760d6a04e6042428e82bf0a3c04d06a8088d26364ecc8508cb119ae00f46f416f62de05bb0ab097022ddc2904a7a00df09fc5b7051f114800265b6451e8ffe⟩,
⟨1373,0x1a6f075834412207102d0064014005,9,0x650a6a2bc485d8bdf1962335cb7816ec⟩,
⟨2585,0x1ac90f006682000eb07083681b00d4068033414009b,6,0x8c111c8194232989c28cd7⟩,
⟨4220,0x33419008003ac1d20d706002c4098040,60,0x15e204507988ad4039a3b348c110251e862d1cb3a16972d2a28645ff147229d650a898d9181214232c466b8c4d294437a0ac697022ddc00547d3855d1ad41cdcb7b16f000265b6451e8ffe09fc5b708a40c5c007a0bcc2b98d3324cc1cf8123899e139428f89d9938516bc5bb052094f4⟩,
⟨2754,0x1ce0e606681d60d506803001620680288130080008,37,0x298158414d409b8af100662d6c5a3938529d650a88c0803d294431709d996f01bd05634b8116ee01be13f8b6e0a3e2290004cb6c8a3d1ffc50dc5af16ec19622904a7a0cd7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2754,0x43a19008003ac1d20c00588144080008,50,0xb4b96761c222b08a34907c2c1032605af0b6a2cf25880a7694ec28544c6c8c094a2214232c466b8de81f4e1cf82ae8d6a0e6e091c4cf09ca270a5bd8b7816ec00265b6451e8ffe09fc5b708a40c5c147c2904a7a003d05e615cc9d98d33⟩,
⟨4220,0x7803341900c604001d60e906002c40a2040,41,0xba416c6512083e14691c224604a510de81f4e1cf8653855d1ad41cdc123899e13944e14b7b16f02dd8004cb6c8a3d1ffc13f8b6e114818b80bcc2b993b3214228f801e8cb1148253d066b931b⟩,
⟨2754,0x19008003ac1d20c00588144080008,43,0x2d785b5120d2cf85894b11907c194c5a50b018ac229d850a898d90a11962335c6f4055d1ad41cdc123899e13944e14b7b16f02dd8004cb6c8a3d1ffc13f8b6e114818b828f852094f4007a0bcc2b993b3⟩,
⟨2754,0x8003ac1d20c00588144080008,43,0x2d785b50c982cf25880b0a160f158453b4a76142a26364604a5110a11962335c6f4055d1ad41cdc123899e13944e14b7b16f02dd8004cb6c8a3d1ffc13f8b6e114818b828f852094f4007a0bcc2b993b3⟩,
⟨101,0x1a6f07581c40b40500248064014005,4,0xca14d4b7816ec⟩,
⟨4220,0x674043a11808003fc1f00eb070832414c098048822010e05801c0050010006,21,0x13311e62479ca5681ca209447e474084db0c0a08d012494db29d853b885084fe2db858b0b5916ca⟩,
⟨4621,0x3593ac707c01680b2019,4,0xa7a14fc6d716f6⟩,
⟨2754,0x4001d60e906002c4080008,57,0x1694194e41f08fc8dd50c0a35c01248975241a14a46d712a215e2019456112662dde5ba8a7a931b214232c466b8de82a745c08b7700df002a3e9c39f055d1ad41cdc123899e13944e14b7b16f02dd8004cb6c8a3d1ffc13f8b6e114818b828f852094f4007a0bcc2b993b3⟩,
⟨4220,0x359221c08003a01c20da06c03401920a0048822010e060,8,0x28d24f707988ca61f283d6cb4a1667⟩,
⟨3929,0x35921e00cd04001d60e8070837c1ba0da06c03581920a004d8244110087,12,0x1e985820b0a0e811eb2460864891cd28d24b849c28cd7⟩,
⟨5892,0x1e008003ac1920c00588160080008,55,0x2398291942e0492510c3028a19289047d0a390f59194e3298a7711812a745c08b7700df2c4041f0561055d1ad41cdcb7b001309fc5b708a40c5c05e615cc7d3873e048e26784e513851bd05b6451e8ffe2de05bb085094a2147c4ecc6588a4129e800f498d8cd7⟩,
⟨5892,0x8003ac1920c00588160080008,49,0x234097a148c60b88e61e62396c7ad96692d2c5c1098d8cb119ae3134a510de82a745c08b7700df1f4e1cf82ae8d6a0e6e091c4cf09ca270a5bd8b7816ec00265b6451e8ffe09fc5b708a40c5c147c2904a7a003d05e615cc9d98ac2⟩,
⟨5893,0x359224b0f084001f20eb07403681b00d006482a4110087,9,0x13361c98396cb5d16692c865a58b4c9292⟩,
⟨2754,0x4001d60c906002c4080008,52,0x2cd45aec7ad948b27e252107ac8ca7194c5c1490697042c4041f0b7796ea29ea4c6c8c094a2214232c466b8de81f4e1cf82ae8d6a0e6e091c4cf09ca270a5bd8b7816ec00265b6451e8ffe09fc5b708a40c5c147c2904a7a003d05e615cc9d98ac2⟩,
⟨2754,0x2000eb06002c4080008,54,0xb3e16971740329c8f8060504923a102918ba411cc2bdc58000650a6a2bc456114ec29dc50a898d90a11962335c6f4153a2e045bb806f855d1ad41cdc123899e13944e14b7b16f02dd8004cb6c8a3d1ffc13f8b6e114818b828f852094f4007a0bcc2b993b3⟩,
⟨5892,0x6eaf6a5b2313387842000eb06f03601920a9044021c0e2058,20,0x12c852b49d00dd5127a36b8726128c266c2398a6894db29d853b8b2196992d945a50b5d1696⟩,
⟨5894,0x1a6f133092c3c210007583681b00d006482a411008703881680b0019,20,0x1ade150c6d70dd125443ce072d96ee1962335cb7b16f02dd85a50b1296992cd25a58b629695⟩,
⟨2365,0xd37892c3c210007583681b00d006482a411008703881680b0019,34,0x8c111d323f237446ea8d6f127a150c6d70e4c25185c1099b08e62e0c4e14a6894db23025bb86588cd71afc3620b7b16f02dd85894b2196992d745a58b629695⟩,
⟨2365,0x69bc4961e108003ac1b40d8068032415208804381c40b4019,9,0x17052544483449e96ef2dd453d4b7816ec⟩,
⟨5892,0xd6487802000f907583841b40d806803241520a004d8244110087,13,0x166a2d763d6ca4593f129083d64b10107c254432986538cd7⟩,
⟨583,0x1000758300162040,55,0x51a4a3b94831ba237546b78d700a8648346d71704194e329849e8af100b42b082ae8d6a1f4e1cdc39f02472dde5ba8a7a931b23020bcc2b996ee294431708508cb119ae00f427f16dc229026784e50a3e27664e140098de82db228f47ff16f62de05bb052094f4⟩,
⟨2365,0x12587e43c00eb07403841b00d50648280122087,7,0x3884b35168f2d745aecb5c0e65⟩,
⟨2754,0x1bd7d64892c3900eb07403841b40d8064824410e07602f01600ae019,8,0x97a12dc4730ad41cb63d6c85d8e65⟩,
⟨2754,0x1e0075837c1ac0c906002c40b0040,76,0x108e2de05b50b5e279643608780e41176c4cc85c896b22cf2590cb3416672cd82b086ce12a9127a51ec60b946929b653b0a15131b21423134a5115d62e0442ec7328de825441cf86e894bc1baa52f42a20d6a0e6e11c406f80132db228f47ff0d7e1b10223401e899e13944e14b7b0ddb18b84ecc27f16dc147c4520b7816ec2ddc31e4a53824719622904a7a0cd7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2754,0xf003ac1be0c906002c40b0040,58,0x4690f1723ae2368b2a964f089459b02850f5b0c0a4fc4a42112723e82b0897092fa263654e8b8116ee1cca37a0a5e8cb119ae4a882a20d6a0e6e00f46ed824718b81cf823880df09fc5b7000996d9147a3ff86bf0d8822905bd8b7816ec148253d0446899e139428f89d99385⟩,
⟨5894,0xeb06f03741ae0c906002c40b0040,75,0x49bc97201cf22124128766918223902d1c5af01832ce85954b12963108f459a0b33966c181a3d6c5ff0f3128e44be8a75942a263646048509702189a528800a90bb1cca37a0a5e92a20e7c3744a5e05441ad41cdc23880df00265b6451e8ffe1afc3620446803d133c27289c296f61bb631709d984fe2db828f88a416f02dd8091c6588cd72ddc2904a7a0c71⟩,
⟨2754,0x7801d60c906002c40b0040,54,0x7408f4b0c0a59a42ec0f2e0b9632389ee11cd28d25c186520ac2254415106b507370e7c11c4970888d2636528862e10a11afc36204cf09ca27664e14b7b16f02dd8037c27f16dc147c45200098ddb048e42ec6588a4129e8335c7328de82db228f47ff003d⟩,
⟨5894,0x6b243c01c907583a01c20de06d03601ac0c9050026c122087,15,0x3a048c10f4b239a323865212e1270a335c85d8e6528d259a4b12966c⟩,
⟨5894,0xf007241d60d60648300162040,73,0x84716d42de05af13cb21b0529cb8310f01c822ed89990b912d6459e4b2196682cce59b0a6d94ec28544604aeb17021bb642ec7328dd129783754a5e96ee253251ec49e946929444a886f416d9147a3ff8850803d26361cf828e8d6a297248345610c5c2dde5ba8a7a82472dec5bc0b7604fe2db84520446899e139428f89d9938519622904a7a0cd7⟩,
⟨849,0x7801d60d60648300162040,68,0x6440d443ee813516f01eec5af080127964f704730ba41f28396c75b9706182e51a4a75942a2636428462694a2002657dcb810ddb217639946f416d9147a3ff801e8dd129783754a5e96ee25441cf828e8d6a297232c466b82472dec22344cf09ca270a483456104fe2db84520b7816ec148253d062e0a3e27665bbcb7514f5⟩,
⟨5894,0x92c4501f80d406703340f907583a01c20df06d03601ae0a90500244110087,17,0x13361c8250b884210f7249c4e60a219182255251208fa146d270a53b88c09472⟩,
⟨5895,0xb802000fa071037013c09a030,3,0x211c5b18b78⟩,
⟨849,0x3c00eb0648300162040,84,0x24de4b900e5110920943b348c111c8168e2d78b838ca42e0c2ed85c896bc2ce859e4b21962b2caa5894b18966a2cd659a0b33966c1eb63cc41a892a20e7c14746ea8dd11ad452f4a5e14b9241a2b0897d14eb29d850a8b7796ea29ea223498d91812944317085084fe2db845204cf09ca147c4ecc9c296f62de05bb0aeb17022ddc00540098ddb048e42ec6588a4129e8335c7328de82db228f47ff003d⟩,
⟨2754,0x11283841b00d706482c415209f048823810e006,7,0x49980e60f5b1d9a3cc47329669⟩,
⟨5894,0x7583341920c005882a4098040,38,0x5ad943728d22b088c10f4d168e4e14a75942a26364604a5113b3214228f8b7816ec002a004c85d8cb1148253d066b8e651bd05b6451e8ffe007a5a58b0a16252d3259d0b4a8351⟩,
⟨5894,0x3ac19a0c906002c40e2040,41,0x543241a4a8872d8b892e0c49d06b992e125f45bbcb7514f52636528862e13b32de05bb027f16dc147c45206ed8247217632c452094f419ae39946f416d9147a3ff801e96492d3259a4b4b0351⟩,
⟨5896,0xf10758300162040,33,0x471241a1cdca5c96ef2dd453d4446803d1962335c62e0d7e1b1026784e513b3270a5bd8b7816ec148253d006f84fe2db828f88a400132db228f47ff0247⟩,
⟨5897,0xdd584041f20e1038813c09a030,9,0xbb62e0e37546e894bd29785758b810ddb⟩,
⟨5898,0x69bc1f00eb04001c40b4019,7,0x150c90696ef2dd453d4b7816ec⟩,
⟨849,0x1d60c906002c409c040,28,0x2cf85a5c5c8835129d850a86f4055d1ad45c20b7b16f02dd8004cb6c8a3d1ffc13f8b6e114818b828f852094f4007a0bcc2b993b3⟩,
⟨849,0xeb06002c409a040,31,0x2bd40328af106a25c2444682f30ae65bb86588cd700265b6451e8ffe2e1435a8b8416f62de05bb06ed824709fc5b708a40c5c147c4ecc52094f4⟩,
⟨236,0xeb06002c40b0040,57,0x47a181a06042c080ec0b6c08d012480fb2a745634b8100df0a3a22346e894bc2e14376c1238cb119ae5bb859314d129b635f86c402a50a462398580006500265b6451e8ffe18b80bcc2b98af12e0c2d781a893b31ad45c20b7b16f02dd82904a7a14ee09fc5b7051f1148⟩,
⟨236,0x758300162040,19,0x14d40760af12e0c2d781a88d6a2e105bd827f16f018b85b70b760a3e148253d08a413b3⟩,
⟨583,0x1ac9d4e83e41d60c0058828013a08804381c4098049,39,0x2bdc41b8ba4297a3a106530a751e865a54b6416252c2859d0b3b967816a840948e410bf16bc53aca15088d2636460401e80ec1966335cb7d96fc164c5bd8a6894db1afc36308db13b3⟩,
⟨849,0x3593a42ce883ac1b40c0058828013a08804381e00e2049,44,0x2790471064896982cbc3684b6416c6238447486bb0dd114f429e46ed883315ea091c8db14ed29d653b8446931b276600f40760b2d1966335cb7d96fc1b5c5bb095e138525c24be859316f629a2536c6bf0d8c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5894,0xd64e9bc1d60de066028012208e04401c40b804d025012408e044,22,0xb0a0f432cfc43045cf8ba4157e33985bb035a15360cac6a80cb319ae5668b8116fc2dec5bb057a8ad4⟩,
⟨5894,0x6b274859d107c83ac14009f048823811007102e013409404902080c0010005,30,0x654143b217e5c188fc8dd51ba229e853c8833052e060057a94eb29dc32cc66b958d2e045bf095e138525c24be859316f629a2536c6bf0d8c⟩,
⟨2077,0x1ac907f83e41d60cd06002c414009f03881a00a0038,22,0x40e9336287a47a0b6296ca2d2a5a5065391f9297a53aca77088d263603b0b7e16f6217e00f46598cd7⟩,
⟨5896,0x3593a42ce883e41d60cd06002c414009f03881a00a0038,12,0x1aae20fc41e8a7a1baa207444680ec2bac5c08b7e16f6⟩,
⟨5894,0x6b241d60c00588164092019,74,0xa1b946919483cd4b4a01cf2cf259f85d011f01d983c5c5d2133615ee2c00b8410bf16bc5c1874086030b960d445930d6a21543e9c0b280151bd0004cb7609aa2db216c895e0dae0b3e16842ca858f18b617b462e0c5a0a6e14d497092fa270a3ff8a6894db29d853b8a1514f1111a4c6c8c0803d0a5003b059682a505e615cc9d996f61966335c6bf0d8c⟩,
⟨5896,0x6b2753a24b07583681b00d006682a414009f04b02381100870388144092006,20,0x286e51a46520f352d28073cb3c967e174047c078b8ba4266c2bdc58014ec29dc50a86598cd7⟩,
⟨583,0x35920eb06002c40e204c0248078038019,57,0xdd514f4207416d17081d021a301238dae0a26136c01c00e6002a37a000996d90af215e02d90d5029e24c6c8c08528054a0bcc2b98b2629a2536c6bf0d8c1f4e1cf428e888d217e2d78b7612bc14925c188a4153a2e045bf0b7b00ec27663ff89c292e125f400f46598cd7⟩,
⟨1299,0x2300580208074032008,4,0x480141023f0528⟩,
⟨2077,0x8c02280b004100f8064014008,3,0x83c2840528⟩,
⟨583,0x6b241d60c005881c4092019,29,0x18005382bd41238d50257829248a4138525c24be800996d90af2207428997062a745c08b7e16f6054a0bcc076057329e246049d98ffe⟩,
⟨583,0x35920eb06002c4092019,27,0x42a86b50165048e004cb6c8579103a144c52497062a745c08b7e16f61ffc53c44469148230200f40760b2d054a0bcc2b993b3⟩,
⟨5894,0xd2067401d60c005881c00b0049,15,0x35a039b97020f2054e85248ffe2dde5ba8a7a9148276600f40760b2d⟩,
⟨350,0x1d60c005881c0092019,56,0x23a637442e596c513b41788b56863d28a006a80af01342af6558439b90b72e0436b86b516fc17c014dc29a05310a605c1866b96ef2dd453d401e8528054a0bcc2b994ef10542cb444696dc18b8145ca7900ec002a037c00996d925805bb0b78024725c24ecc97d0ffe⟩,
⟨5894,0x674023010007e83ac1c20c00588070028008,19,0x3298b4c10c62d9023988e991d20490172c2db14ee19ae4c6c8a413b301d85b70850803d⟩,
⟨5899,0x1d60c00588164092019,60,0x2c625b3c82513a0140247e4740863d0c0a17882ec17061baa374453d0a790c9255ec26d9702214200d4b7e0be00a9814d0298853029d853b866b96ef2dd453d401e8528054a0bcc2b994ef10542cb44468c5c0a2e53c80760de801be004cb6c92c02dd85bc012392e127664be87ff015e⟩,
⟨350,0xeb06002c4092019,13,0xa4918565c2c0af14f22dd85bc01238b2d1ffc45209d980ec⟩,
⟨583,0x6f5f3a00ff07e83e41d60e106002440b00410180074032017,23,0x431865404d423f231c431e860501e217882ec14eb29dc335c29405172766004cb6c96da2db83ff8850957b⟩,
⟨583,0xce804601d60c806002c40b0019,47,0x30386d08be9238412e831605cb0b6c091c6d70dd51ba229e053d0a790c9255ec6b517020e6e32ccb7e082a29de5bc00808af115e053d466b888d007a0578a510c5c01f01120294051701d84ecc06f80132db25b68b6e0ffe⟩,
⟨5899,0x1ac9ce804601d60c00588160038019,45,0x16982d9032988e98c711ba211e84ed09df17d218f425d04c00b9616d898d857318b8017c1261148214242ec6598cd7007a091c6ed84c52af65c08b7e16f6089014a028b80ec2766037c00996d92db45b707ff088d⟩,
⟨5899,0xd64e7402300eb06002c40b0019,42,0x9d016ca23f25a506ea8ca613ea2804638863d0c0a03c42f105d82e16376c262957b2e0442ec85096fc19665bd8a7614ee19ae223498d803d089014a028b80ec2766037c00996d92db45b707ff0247⟩,
⟨5900,0x67402000ff07583841b80d806482f813e091,10,0xb651694274032988fc90bb214253b0a770cd7⟩,
⟨5900,0x1babce804601d60c0058816003a019,51,0x4d9c95112921b5c374453c0a791ad432c8b860dd513ea2804638863d0c0a03c42f105d819ae5bbcb7514f52636091c39d12fa25c21cdca7796ec2de05c2c01e80f81bb61314abd9702089014a028b80ec2766037c00996d92db45b707ff088d⟩,
⟨5901,0x67401fa0f007583801800bc04f02040ac041,15,0x368453c0a7a181c35a85f00cb219ae5bbcb7514f5294431709d98ddb⟩,
⟨5900,0xdd5e7402300eb06002c40b0019,45,0x16982d9032988e991d221764284b868dd113b4278831e84ba098018b02e585b62e18376c262957b2e04335c446931b0ae6112029400df048e1cdca7796ec2de05c2c01e80f800265b64b6d16dc1ffc145c07613b3⟩,
⟨3618,0x6eab5919d013304001d60c9063030016e0b1054827411007102c00e0040017,54,0xaef957709a6131453d8d791a66474c7260e222d8a5ae8b3496952d2c3278a1714431d08073cb2196141c7a53b8b7e94f62de4223498d80ec002a004c26d8d8b18983170a5113b3214242ec65916fc19ae5bbcb7514f5007a4a3078b8de82db25b68b6e0ffe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1116,0xce804601d60c0058816003e019,70,0x22e0c0d13b43740a5e0dad089c577c44b95772aea55ec2628ddb1c443cc460b0be811be23982e584ba098012e42ec0d502de45bd044689ca1bd00b64179857308900b44126052801be4520123873a25f44b846b4073729de5bb0b78170b007a03e000996d92db45b707ff051701d832c866b96ef2dd453d462616fc2e183170a5113b3⟩,
⟨3618,0x6eab4819d008c04041d60c005882a40e202400e806402e00c,50,0x4f684d709b020304018be80f7617a41928dd41ba052f4a5e0dad089c0c44aef95422be255dcabb15752af613146ed8d502de45bd0446803d0a50145c06f80132db25b68b6e0ffe1964335cb7796ea29ea3130b7e0c5c29444ecc2f100ec⟩,
⟨5901,0xdd5674023010007583241800b1054827c10007100e806402e00c,50,0xa31136015845ae8b4b169425444a486530dad18e2113818895df2a8455dcabb1575098a3540a7696f2111a4c6c2940517002a037c0098c4c18b852889d990a1217632c8b7e0cd72dde5ba8a7a85e201d83a046f416d92db45b707ff003d⟩,
⟨583,0x67402300eb06002c40b0019,69,0x103c194c3cb87a18f4b2d3059a8b0a16ba2d785aecb5e8dc725444a486d68a7814f429e4b868e221d0217c430285b608b842ec8508cb21ad05bf0b8607370e7453bcb7616f02e16091c168844805b203e01a9024c25c24be866b96f22dde5ba8a7a931b22900bcc2b9803d0a50528828b80ec276637a006f80132db25b68b6e0ffe⟩,
⟨1116,0x37ad9d00a003ac1a00c005880e004001d,32,0x2d945a509d00ca723f237504fa8a010c7a18142f105d829d853b8b7a131b214232c8b7e0cd72dde5ba8a7a803d1bb61924a7796ee2e044ecc44680ec⟩,
⟨3618,0x8003f41d60e106c034014009d,6,0xb4c16c8194c474c8e90cd7⟩,
⟨583,0x33a00eb06002c40b0019,56,0x1b6047c09a08970e6e18506b4063d14f227686e80e220b9616d822e10bb15e0376c85096f00c9232c8b7b14ef1b165bf0b7715792e0454e0a9a95342a74091c06f80132db25b6828b89ca2db835407ff0cd72de85bbcb7514f5111a4c6c8a413b3007a14a0076015e⟩,
⟨1116,0x3757ac9cd1092c2000eb07083601920a0048820408201c,29,0x14ad2912520cb6511cd20f83294a0d0dd51b5c35a85410a7e14f237446f40e2223a00f44b6c85cb2db43ff8a7614ee19ae111885d96f6⟩,
⟨4220,0x334610007583001620a004081f40b0019,48,0x1c22328473286032d30379cb0416252c282074b5816b123460afca280ca50e7a50688550dae1ad429f853c8ffe29e24c6c8c082f30ae64ecc07610bb15e2057801e8cb119ae5bd8b7816ec2a745c08b7712bc048e4e1497092fa⟩,
⟨5899,0x197608003c41d60c00588160038019,49,0x16691cb65ab826594500af009986998234103a04d014402bf0e7a42a86a814f1111a4c6c8c082f30ae64ecc29400ec2de05bb085d8cb119ae54e8ab097022ddc0f4457892bc048e4e1497092fa02bc111801e8de801be004cb6c8ffe⟩,
⟨1116,0x10007583001620a00408160038019,45,0x17052e0816ac9510dae1baa1cf453c0a7a0a3a35a8b858de807a25b642e48e221ba241f022e0ffe2dba53c4446931b0ae646049d9844601d85bb885d8af102bc00f46588cd72dec5bc0b7612bc048e4e1497092fa⟩,
⟨1116,0x8003ac1800b10408160038019,60,0x8f4277c6388be90c7a4d9c99d84ba098036b86e888de089029e053c805f01e8037c07f0d6a00261cf4b8596d9057e46a44d5020f0b1e425884c89c30b641a9822e0ffe29e2223498d918105e615cc9d9803d0a5003b06588cd72dec5bc0b76153a2af65c08b7712bc048e4e1497092fa⟩,
⟨1116,0x4001d60c005882040b0019,38,0x9b392921b5c374407f0a7814f235a863890aa01e21cf400002bf03e4144c28205ed08fc117098d82f30ae64ecc01e852801d85bd8b7816ec2a745c08b7712bc048e4e1497092fa⟩,
⟨2270,0x50018008002080c003a019,4,0xc7c17882820528⟩,
⟨1604,0x4001d60c00588160040019,60,0x268236b88fc86440c0635a82e5970b1c4437542bc85b211c41ffc40184c00f9c1efc2240a010fb6278824489aa0c9e18f8323859029d853c498d91480ae646049d985282dc842ec578815e007a32c466b96f62de05bb0a9d15e311bc1170abd97022ddc4af0123938525c24be8076088d⟩,
⟨4220,0x359224b08003e41d60e106d03601920a90500244110087,5,0x17052e084a888c090bb⟩,
⟨1116,0x2000eb06002c40b0019,70,0xa52944c28762f745ef0dd11b3820fc6ea88e60b3a169052a89811a4c151448e85431b5c41f039e851d1ad437a0b8583d12db215e42bc05080d4c191046f045c1aa03ff8a6894db29d653b0a7714f1111a4c6c2b991812766111801e852801d85b906588cd715e20578b7b16f02dd855ecaeb15e32be05c08b7712bc048e4e1497092fa⟩,
⟨1347,0xce884041d60c005881e40b0038,28,0x1ad442a8693073d12fe30a83aa0d5029a2536c446803d01d85b90b768cb119ae5bd8b7816ec2bc65c08b7712bc270a4b8497d0ddb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1349,0x1d60c00588160042019,73,0xf43168e2d78b3a16252c2801f01ad16682cd80c8872d81351bd0004c1e896d90af215e028406a61ffc53aca1514f12636460422310bb007a23786ed957b2e042768473081325441cf428e8af102bc1f983df89aa0b2815cc9d988031baa2070a5e888d1ad452e46e894bc1b5c150c29400ec2dec5bc0b76045c1962335cb7712bc048e4e1497092fa⟩,
⟨583,0xeb06002c40b0019,19,0x19302a28dae0a861170b7b16f019625bb8b7612bc048e4b8497d138519ae223429400ec⟩,
⟨1116,0xd6484041d60e106002c4040019,31,0x200c3df8dd518b81f6ca5f09aa241a193c31f06470b2019306ed938529e25bbcb7514f5111a45202b99181276614a007602472af65c08b7e16f6⟩,
⟨1347,0x6eac2000eb07083601a00a004f810407e02f,11,0x5b28b4a13a0194e47e46ea8803140253b0a770cd7⟩,
⟨1349,0x3647a42ce883ac1800b104081e4032005,12,0xe7a42a80310d6a187e29e01798573276600f40760247⟩,
⟨1347,0x1ac9ce883e01d60e106002c4040019,46,0x3df85430fb6193c31f05450c06172c7110013135416c8b6c85950b1e316c2f68652241a36b87ff14f12dde5ba8a7a888d263615cc8c093b30a5003b0123957b2e045bf0b7b045c21762bc495e138525c24be80af003d⟩,
⟨1349,0x1ac9ce883ac1c20c00588200040019,54,0x9cd8e111cca37542bc05b22d30379cb0416252c28200c30596c82d885b243df939314021f6c4f115131354193c31f06470b2023787ff14eb29dc53c4446931b229015cc8c093b30a5003b0abd97022df85bd822e10bb15e24af09c292e125f4057801e8543⟩,
⟨1604,0xce884001fe0f9075832417c036,15,0x4cc09af08c82d74379cb2796cc2d9e4e8899d935511ba3ff8a7614ee⟩,
⟨2645,0x6c8c2000f907a83ac1c20d0064820408203f,13,0x141a28a035a8b560a7927363744a3d9513140237544fa96fc⟩,
⟨5892,0x6f5c49604101f80c00520240100064028006,3,0x6a815f8573⟩,
⟨2645,0x6c8c2000f907583841920c005882a410203f,24,0x28ee5298b62939b1ba25ae4b5c0a7926d635a89511292215453aca77131b140237544fa96fc14aa42ec01e80ec⟩,
⟨1349,0x1ac9ce883ac1c20c005880fc040019,35,0x37c00001aa0d8007f415f873d14aa1efc3ff86441baa26a84fa8594140222341798573276603b0a9d15612e045bf0b7b045c15e24af09c292e125f405782a18545⟩,
⟨1604,0x67443e010007583000700300148080032005,4,0x2e060afc3d713b3⟩,
⟨1347,0xd64e7441d60e106002c4040019,38,0x9b592a225241cf432200122d5e5ae86f396c72d8c5b249c995131ba227684f1063d0a8a150c57892bc25c24be89c28ffe29d653b8446931b0a5003b00af157b2e045bf0b7b045c⟩,
⟨1349,0xd91e7402000fd07a03ac1c20c005881f80f003d,22,0x80790281b4258ac8e90e220c585b242e585b6272617884f114eb29dc4c6c07616dc29444ecc850803d⟩,
⟨1604,0xd64892c4521fd08003fc1f20eb07083681b00be0500244110087,17,0x1336218c4d5470893a22d304e6cb6516252d905b10b6494ec29dc4604b091606⟩,
⟨2645,0xd4ee6883f811c08003f41e80eb07080f0040014,14,0x188807a18e22d782e594a6287a4750a7594ee00265b64b6d0ffe⟩,
⟨1349,0x1ac9d4e83ac1c20c005882a4040019,48,0xc885b1c52a8a010c7a1514a898dd51ba229e853c866315e235a883e10aa1f4e223498d91480a5003b00af15472af65c08b7e16f608b85288850803d1b6a483462e13b3048e5bbcb7514f51bd0037c00996d92db45b702a18ffe⟩,
⟨1604,0x1fd08003e41d60d006483001620a8,9,0x1450283449d0b5796492d8e5b2497092fa⟩,
⟨2645,0x22908003e41d60d006483001620a8,7,0x5140a0d12742d5e591c97092fa⟩,
⟨3489,0x1ac90fc078033410007c83c41d60e106d03601920a004d8244110087,8,0x29083d64a08141a194e329866b90bb⟩,
⟨3489,0xd64e5d82000f907583841b40c906002c41500a0,29,0xca12304384471e96132c085924b24164524e83684b1196bb2d2e29541e890bb25c24be89c28cd7263646049d98446007a37a0b6c8ffe⟩,
⟨3929,0xd6483ac1c20c005880a4040019,27,0x3744b8309da0bc418f40d50134057e22342b993b30a5003b0a9d157b2e045bf0b7b045c002a037c00996d92db45b702a18ffe⟩,
⟨1349,0xd6483ac1c20c005882a4040019,23,0x2bc02a2907c1f4e4c6c0af045c2944428401e920d18b84ecc12396ef2dd453d46f416d92db45b702a18ffe⟩,
⟨1116,0x6b241d60e106002c4040019,22,0x578873a1b4215147ac920d2db4428462e14a22db8150c22e12e125f45bbcb7514f5276600f40af0247⟩,
⟨426,0x1bab08003ac1c20c005880a4040019,28,0x1ba25c184ed05e20c7a06a8abd953a2e0422342b9852801d853c800a80df057e04d000996d925805bb0b78045c25c24ecc97d0ffe⟩,
⟨1347,0xdebebd358e1f808003e41be0d802080c00520240100064028008,9,0x148b290834cc60b027b047e5584a9d0528⟩,
⟨1117,0xd916b1f3a0118070837c18009803e81040600240100064028008,18,0x22e8236049018148fa0c0d182c2fa011f85730a505b704e50c4c18b852889d989da⟩,
⟨1117,0x6c881d60e106f830016207d03900a4040019,37,0x6eb08d418f413300db1a0655e4aaf02762a7054dca9a845d13b43540b7796ea29ea22348a4052801d82728a7900df057e04d000996d925805bb0b78045c25c24ecc97d0ffe⟩,
⟨1117,0x10007c83ac1c20c005882a0040019,50,0xa3411f428ee46346e8045d0a86329865396232d765a5c52a864419ae5bd0446931b230203b085d8af002bc428401e80df057e04d000996d925804b8497d0ffe1b165bbcb7514f518985bf00d5073e29de3170a5114f22dd85bc022e13b3⟩,
⟨426,0x8003ac1c20c005882a0040019,22,0x6bc855308ba31306c596fc03541cf8b7e94f62dde5ba8a7a824729de528862e14f22dd85bc022e13b3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1117,0x1a6e08003e01e00eb07083401800b103c01c8070020,40,0x2d945a509d00ca7140247e431e86050bc417602e58e221baa29ec53d06632af635a4b810dac1af253b4a7614ee19ae5bf4a7b16f22dde5ba8a7a888d263645209d980ec2db84284a79003d⟩,
⟨1349,0xd6404702000fd07c83ac1d00e106c03401700a00208080028005,15,0x1e85ae83110bc450ec63885cb26ce3888b7514f52db853c8b7616f0⟩,
⟨1604,0x1b2212587e41d60e807083681b00c90500244110087,14,0x79894681eb63884b4c166a2d1e5ae8b5e16bb2d705bbcb7514f5⟩,
⟨1117,0xd9104001d60e106002c4040019,46,0xb4b966a194e3d6ca420f3128d04d8094d064425444a4822e85531898362866b96ef2dd44c6c29400ec048e42ec1e88af029ea057822314a218b84284a790de82db24b00b7616f008b84b849d992fa1ffc42a80d5003d⟩,
⟨426,0x4001d60e106002c4040019,39,0x151495112921ba236b853c8a780c9255ecaa397021ad45bf022e90aa0354223498d852801d853bc85d8af029ea057885094f2007a037c00996d925805bb0b78045c25c24ecc97d0ffe⟩,
⟨1117,0xd916b204961c80bf03ac1d00e106c032412208003f81c40b2041,28,0x13cc30585db09071e622e8c4730f5b1d6e3890a7716ef2dd453d41e884461bd05b6496012e125f43ff86260c5c294453c8b7616f0⟩,
⟨1349,0x69033442090bf04601620a904c024410007f03e81c40b205702080e0040005,9,0x9e61018200c3dd832500a6016c020088d⟩,
⟨1349,0x3ac1c20c005882a4040019,81,0x35a06223d0c2e58b4716ae2d745268c01181a2fa02a296742c4a5850b34166c08ba4a889c294eb28544c6c8a4118121760f44578015e088c5b70a5110a1007a37a006f80132db24b0097092fa1ffc57c4aa115eb2aec54d8abb96fc1ba852f46b414b913b43740a5e0dad0a92362c1238c5c2aea5c08b7916f42dde5ba8a7a957b0c92376c0d50528111a53c8a7796ec2de011709d980ec⟩,
⟨426,0x1d60e106002c4040019,43,0x9ec3d30134057e1cf82a28d68297236b42a496fe1b165410aae97022aee55d4abd86491bb606a800996d918b84b00a7794f22dd85bc022e12e125f43ff8a7696f22dde5ba8a7a888d276614a00760247⟩,
⟨1116,0x1d60e106002c4150019,40,0x1b4252e46d707aa1ad40a2028e873d1aa05344a6d888d0a501a9815e82472dc815e02bc85080a0815cca78918115e20578b7b16f02dd85584b8116ee2578145c0d500ec27664e1497092fa⟩,
⟨1349,0x33a20f907583841b40c906002c41520a0044021c070005,49,0xb4716bc3d0c03e035a064459d0b1296140fcc04d4b34166c0f7e26a872d88030b2823984ed081c102637546e894bd29784a8883e14eb2854223498d857323024ecc07617022ddc42ec6b510aa007a5bd8b7816ec25784e1497092fa⟩,
⟨1604,0xbf02000fe07a038817808202f,3,0x27bc4060803⟩,
⟨1979,0xda96c8c2f008003f81e40e206f03501a007e038,4,0x131c34204fd8d16⟩,
⟨1979,0xce883ac18007f03c81c40b604101c00c0028005,37,0x13508c4346c42585a30f76205c3ed87bf0c883540a76957b2bac578cafb97022ddc29e069314db2dc85344b7b16f02dd84af097092fa0b4816884d50595230215cc9d99385⟩,
⟨426,0xeb0708300162019,69,0x1031287a3d0cb6296082c285a54b4c8ca723f23a043460e22297c37543dd8dd10b3a29e09068dae0a8a35a8855045c2be05bd86f4001307a242ecb8116f02db22bc4b7716ec0af215e095e050408fe142028b86a603544b8497d13851ffc53aca7714f119ae5bbcb7514f5111a4c6c8a4057323024ecc223003d0a5003b00af0247⟩,
⟨1116,0x92c1d60e006c032412208103c01c4082019,58,0x99b0f5823d046488c10d762cd45b14b6516252c285aecb5c96b82d7a4daca8992a2252437546e8873a14f429e4031938529a2536ca7694eb29dc4604179857329703208b7d94a229e45584b8116fc00265b641e88ffe258032c497092fa088c36b86590cd72dde5ba8a7a8ddb⟩,
⟨350,0x758300162019,56,0x1e623e5c60b166900805ab815f945028341cdc85b8d6a08b8376c6d7064907a237a0009854a188a55eca9d0af02db2145c62e14a22db85c08b7812c029de53c8b7e0cb3196232c80d5024702bc14a097092fa1ffc335cb7796ea29ea223498d91482766111801e80ec⟩,
⟨426,0xf907883ac1800b1,28,0x1b4252e427d96f02dd80eac65892bc270a4b8497d0cd7276611180b290aa007a004cb6c84fc2dba53c47ff16dc09fc05788a4088d⟩,
⟨583,0x2000f10758300162081,53,0x1031287a3d0cb6296082c285a54b4c8ca723f23a0427c8e221baa37445400a7e29d653b898d80ec1bd05bb81d58cb119ae4ecc85b83d102ca42a800996d9111a3ff827e16dd29e2111801e8dae03545bd8b7816ec25785b7027f015e22904e1497092fa⟩,
⟨1979,0x13304001fe0fd07583401800b1,32,0x2d8a3ce0b1296952d285a6465391f909f2388898d84fb1bd05b6427e16dd1ffc0eac65892bc2db813f89c292e125f4335c9d98446007a4520a78815e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2645,0x2000f1075830016207e,57,0x15d8116011a837b0c1b08be36544ed098f1ba21eec6ea84e00ae6460485b8134027e016014407aa29a2536c6a8077827665584b8116ee00265b6427e16dd29e23ff83aa00ec0eb0091cb720dae03541cf4855003d111a5bd8b7816ec25785b7027f015e22904e1497092fa⟩,
⟨1119,0xd2167441d60c004001fc0fa07903401040700300138090028006,18,0x3df81c01a36200c234898f08be20686ca89da1ba655ecb8116ee25784e1497092fa⟩,
⟨3617,0x1bd703f81e40ee05901e00e006c02d0138090028006,4,0x38011a468d8c40⟩,
⟨583,0x10007883ac1800b1,76,0x2d305b2065314a628ee2ff84b78e210f7e200c48388170bc4139c7110dd108be29543aa024729d653b898d8c4d09e013ec4d504e00ae6460400a83ab1962335c223157b2bc642dc09a013f00b00a203d50dae03545b90a6894db2dec5bc0b760d50111a1de039e90aa007a03b09d995612e045bb895e16dc09fc4e1497092fa00265b6427e015e22905b74a788ffe⟩,
⟨426,0x7883ac1800b1,52,0x8be37546e894bb2974376c123805805101ea809f8dae035404d03bc073d21543540a6894db111a00f407609aa09c015cc8c093b32dc832c466b801500265b6427e16dd29e23ff8b7b16f02dd85584b8116ee25785b7027f015e22904e1497092fa⟩,
⟨583,0xeb06002c40f2029,50,0x93d0e5b2d3859a4b2312740eb01eb8446931b09f637a0b6c8db5217632c466b83d115e22c3c4b90a78132403b06a80d2629b635a80d516e429a25bd8b7816ec09e04ecc95e16dc09fc4e1497092fa1ffc13f00af11482dba53c4223003d⟩,
⟨1876,0x1a6fcbb099849622d11283f81d60df06e036819209103c81c40d0030,23,0x5120a21946416822d6c5b50bde106c2e44b3e967729da53b0a77142a1bd05b647ff16ec2ddc42ec6588cd7⟩,
⟨2645,0xd6487201c20df06d03601a00cf0668324110087,5,0x13cb28d23e44a240f30⟩,
⟨3617,0x3757a9d13303f81d60ce03c81c40d0030,7,0x2d8c41b0b411748510ca770cd7⟩,
⟨1876,0x4cc22507f03f41d60df06e0300162079,44,0x2380470827c946923e05120b640754007a13f0b6e84fb1962335c5788b0f12e429e04c900ec1aa013c09d994f11c423498a6d96e429a235a80d516f62de05bb8b7612bc2db813f80af1148270a4b8497d088d⟩,
⟨3928,0x1d60e106f03701b00d0067831814008e,7,0x5a5cb3e0ca420aa53b0a150cd7⟩,
⟨1876,0x13303f81fa0eb06e0300162079,54,0x8e011c22d8c13e4a34875423e051207ac0f301d083884446931b09f637a0b6c84fc2dba3ff8b7703ab088c42ec5788b0f12e429e04c900ec1aa03498a6d8d6a03545b90a6896f62de05bb027813b329e200f465892bc2db813f80af1148270a4b8497d0cd7⟩,
⟨3929,0x34de0eb03f81e40e206802d0164082037,22,0x5f489e612de2490483894e29da5bbcb7514f52bc657dcb8116ee2df65bd8b7816ec1b6a264853c0dd6⟩,
⟨5891,0x4041fa0eb06002c40fe079,32,0xea852a06588cd71bac23987ac897214f026486a80d2629b65b90a688d6a03545bd8b7816ec25785b7027f138525c24be8278015e276653c48a400ec⟩,
⟨5891,0x2020eb06002c40fe079,34,0x4ea0cec13fa346c4ed081c131e3744b818dd6111a57c0b8116ee132429e00760d2629b635a80d516e429a25bd8b7816ec25785b7027f015e22904e1497092fa⟩,
⟨2754,0x1010758300162079,68,0x15843a04b660603273c16245008c17102e306c6ce09da131e191c6e894ae297c3754b8194ec29dc223498d8573007a313427d8de81962335c00a80132db213f0b6e8ffe2af65c08b770af1161e25c853c099201d8354069314db1ad406a8b7214d12dec5bc0b7604f0276653c495e138525c24be839e82472db813f80af1148⟩,
⟨5891,0x6bdb59210007f83ac1c20d806802800ee059,11,0x5b28b4a14ad194e520c60b8c1b1b3853b0a770cd7⟩,
⟨1979,0xff0758300162079,63,0x5b14b1694a61d00479c8fc8e8128ee4cd827c8bfe0f7638884b7898f2e0653aca77131b189a13ec6f416d909f85b747ff03ab088c578cb8116ee21762bc4587897214f026480760d501a4c536c6b501aa2dc85344b7b16f02dd813c09d994f1007a32c495e16dc09fc05788a4138525c24be866b8ac2⟩,
⟨1876,0xeb06002c40f2076,41,0x147717fc1d504b7898f189a13ec6588cd72bc65c084730f591baa1eecb77097214f026486a80d2629b65b90a688d6a03545bd8b7816ec25785b7027f138525c24be8278015e276653c48a400ec⟩,
⟨583,0x758300162079,63,0x7348860ecf2890305c60d8d9c0ea83cc07420f171c4223744730f591baa1eec39e824707a22bc458789721a4c29e04c90d5029a2536c446931b088c00f40760c4d09e013ec9d996e41bd05bb86588cd7002a004cb6c84fc2dba53c47ff0d6a03545bd8b7816ec25785b7027f015e22904e1497092fa⟩,
⟨1876,0x1a42ce883ac10007f03881a00a0030,10,0x6ab883f107a5758b8116ee25784e1497092fa⟩,
⟨1979,0x1d60c005881fc0a2049,41,0x11f0195013e4a1d8e2229782e905af0dd115ee2bd441294eb29dc223498d80ec2ddc0eac6588cd72766111801e94f11ad406a86d702472dec5bc0b7612bc2db813f80af1148270a4b8497d0bdf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2085,0x1fc0eb06002c4150051,58,0xa218c8916822d784730b6a10265a60b34967929785920b2316441b4249d0a7694ec29dc50a8446931b230203b027d8de82db20eac6588cd7276635a80d50dae048e5bd8b7816ec17be0f4457887bb1baa5bb895e16dc09fc4e1497092fa1ffc13f00af11482dba53c4223003d⟩,
⟨1979,0xfe0758300162068,73,0xecc03a013e4a218f4d16822d1c5b516742cf25894b0a16682cce59b078b8e5b17bc237447308f12544151441283d115e21eec5ef875414f43754a7594ec29dc50a8446931b01d813ec4d504e00ae646046f416ee002a004cb6c84fc2dba3ff81d58cb119ae4ecc223003d29e235a80d50dae048e5bd8b7816ec25785b7027f015e22904e1497092fa⟩,
⟨2085,0x1fe0eb0678300162051,46,0x5788af720f83e9c5d012742cf25924b4a1699194e513074214ec28544c6c27d8de82db213f0b6e8ffe07564ecc223003d29e235a80d514bd1b5c091cb7b16f02dd832c495e16dc09fc05788a4138525c24be866b8bdf⟩,
⟨2754,0x10007583241800b1,30,0x83e0da107a24c6c27d8de82db213f0b6e8ffe075632c466b93b3088c00f4a788dae048e5bd8b7816ec25785b7027f015e22904e1497092fa⟩,
⟨2085,0xff0758300162051,23,0x2e9057b88251ad406a85788ac2297a36b812396f62de05bb06588cd725785b7027f015e22904e1497092fa⟩,
⟨3489,0xd2167441f20eb06f028012208003881a00a0030,17,0xca8287642fc6e88b5e108a20cca7594ee2dd85bb865892bc270a4b8497d0cd7⟩,
⟨3240,0x1fe0fd07c83ac1c20da06c034014009f,10,0x8f914772d2832a065394eb29dc335ca5e91f9⟩,
⟨849,0x758300162068,57,0x11e726824cd88630ca81ba229e46d0882523f213e41a88fa702ca2bc456114bd0f7653b0a77088d263603b027d89aa09c015cc8c080131bd05b6427e16dd1ffc5bb81d58cb119ae4ecc223003d29e235a80d50dae048e5bd8b7816ec25785b7027f015e22904e1497092fa⟩,
⟨61,0x3ac1800b1,72,0x16b650dca34934b16bc4da8b84924e17223904b5e16742cf2590cb3596682cce59b072d88dd11cc23c49490ac20a8a0f4485d873d15e21e805930d3306a236b81238d6a03545bd81d596f019625bb8b760de800264af0b7216d92db813ec27e04fe02bc03b0223003d2766354097092fa270a3ff8a6894db29d850a866b96dd29e2223498d9148⟩,
⟨236,0x39210007c83a01c20df06d03241700a9,6,0xa36936025345af0b35166b⟩,
⟨350,0x33a224b08003e41d60e106d03601a00b8050021c0e2069,27,0x51a49ee0f311e5c3e5c0760ca7194c5c147360af10e7a2c983d00d5029a2536c66b8d332dc85bd8b7816ec25784e1497092fa⟩,
⟨426,0x24b07c83ac1c20d005882800d2018,42,0xa368ca7282051ecb4c16ba0f464dbcb5796b02d5c1cf4a2892871ad40578b7b16f02dd837a095e16d92db813ec27e04fe1aa04b8497d13851ffc53aca760cd72dba53c498d91481a664ee09b9803d⟩,
⟨583,0x69bf3a20f907883ac1c20da06802c4140069,23,0x51b4653941028f65a60b5d07a326de5abcb5816ae0e7a51449438d5029d653b066b931b1a664ee09b9803d⟩,
⟨849,0x92c2000f907583a01c20da06c0340140086,6,0x99b134d1bee379c7ff14ed⟩,
⟨350,0x69bf3a224b07c83ac1c20da06802c4140069,12,0x1ad4057812393732dec5bc0b760351277000f4699931b⟩,
⟨583,0x7c42000f907403841b40d806802e0140060,10,0xa368ca7291651ecb4c16ba26de5abcb5816ae⟩,
⟨1349,0x1babd4ee74049610007c83a01c20df06c035c1920a003e81c40c0030,20,0x193c5a602e58b5e2d781760b838bb61ae4522c3028ba41baa52108fa144829065758b8116dc⟩,
⟨1349,0x6eaf53b9d012583e41e00eb07403841ae0d006482c4140087,23,0x41e47360e651f2e59a4b2496962d32329c2a28f3125c24be866b888d277037449da131b007a35a8b7b16f0⟩,
⟨350,0x6eaf4de24b07c83ac1c20da06802c4140069,30,0x9ee0ca61e5c5a60b3516bc2d764d80a34854515e22c986b51450048e05781a894d129b6335c98d8d3327704dcc01e8d7e1b105bd8b7816ec⟩,
⟨350,0x3757a6f12583e41d60e106802c4140069,41,0xf1d1ef63e5c7360af10e7a4920593051d2d7459a4b218d6a1bd05a58b4c8ca52db2326c8d194a129440578b7b0d7e2de03620b760ffe29a2536ca788cd7111a4c6c69993b826e600f48c081aa⟩,
⟨1349,0x1bd7d37092c3c20f907583a01c20d005882800fa019,68,0x30811b800e010902680afc1df03e1062201e82f38b412886178c82a85b60a46418c31608d9266c47689f914842696309451b146227304d809b5948b2d7459e4b2d96552d2c5a50b4c8d50270a53b4a7614ee2854335cb7796ea29ea223498d93b826e6460454c803d2a8e5584a510c5c29e4037c00996d925804b8497d0ffe⟩,
⟨1979,0x375624b0fc03e41d60e106802c4140069,56,0x1cb2477073613a523282bc039d0a36164c1e94b480d7e2cb635a8b781463188c519ca3414692cd44e60a42146d26c04daca4592e125f45344a6d94ed2dde5ba8a7a9181153231701a89450048e5288a791373194e15140af0dd127685c080d50d3319ae4c6c9dc003d⟩,
⟨2085,0xce8092c33411807583841be0dd06b8260120005,12,0x285c23988e4016d2304510c8fa1448270a53b88c094a2⟩,
⟨2754,0x34dc24b116866823811807583841be0dd05881f4050019,25,0x31100e4178c2e591ca28cc20941f08736077c53b48a4003d29de5b70a5114f201be004cb6c92c025c24be87ff0c71⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨350,0x1bab12583e41d60e106802c4140069,58,0x79894621f2e24f41e88af02de011183cc10790f0004243d70ac22cd45924b1296bc2d765ae0b5e87bb194e32982a294500026091c1a896d929444b00a79015e2ac2551ca9d0dd12e04354097092fa1ffc5344a6d94ed19ae5bbcb7514f5111a4ee09b993b4263600f469981aa⟩,
⟨236,0x1c908003e41d00e106d03601a00c905c02a4140060,4,0x194e5a5c076166a⟩,
⟨350,0x12583e41d60e106802c4140069,41,0x1698194c5af09ee136028d03cc47cb8f2e01d839b0578073a164e1e986b41450048e5bc0a5116fe1bfa5bd896014f22a085bf0b77015e25c24be8a768cd72dde5ba8a7a931b1a664ee09b9803d⟩,
⟨426,0x329024b07c83ac1d00e106d035c1a20c905882a4140090,26,0x82c8a0d039e596cb0716431d9e3c5c99b93361e624ff4a010e6c25f453b4a77131b27704dcc54c803d1bd000540098ffe⟩,
⟨1349,0x2320f007583200b4019,11,0x5bc061596f61ad05bf0b81054c2a745bbcb7514f5⟩,
⟨1979,0x1baa07803ac190069,12,0x15e05bc059396fe2dec35a0a8216fc29da5bbcb7514f5⟩,
⟨2365,0xce865d84960f0075832012006902800c0032011,18,0x2db009200e42398112803e2a5a5c083dd854529dc5b7062e03e100aa004cb6c8ffe⟩,
⟨2855,0x8003e41e40da06c03581a80c905c02dc152087,6,0x72616b82c865188a338e6c⟩,
⟨426,0x34dc24b07c83ac1c20da05882800d2028,48,0x201e47288c11247206a2834720965b2c10590cb15962526c22c9c99b01aa27f65008736093d250e1cd839d03be270a53b4a77088d263634cc9dc137323022a6401e8bdf02bc53bc27f16dc29e445206f416d925804b8497d0ffe⟩,
⟨2855,0x67432ec24b0d803ac1c20d105882400d2029,27,0x5bc057816f60f045bf0b8100f707c25004a2c83d420f2354097092fa29dc5bbcb7514f5111a13f8b6e114800265b647ff07ae⟩,
⟨4220,0xeb070834416209103480a4032005,18,0x8487982ac25bc0b810af00f761e0085d90b41aa05344a6d96ef2dd453d4446803d⟩,
⟨426,0x1a6e12583e41d60e106d02c4140069,31,0x500899b093d269a4d90b589649164e0f5083e01aa002613f8b6c96dc258053c897092fa1ffc53b4a77088d2636452069993b826e600f45ef815e⟩,
⟨2855,0x4960f907583841b40c90588280120069,51,0x403c8e514622304491c72e8a0d1c8239b0b35165d20f24084b5d96b92d70379cb2d96492c10590cb159625269c34a899b0d6a27f65008a0092e125f44e147ff14d129da53b898d8d3327704dcc8c08a99007a05786bf0d882dec5bc0b7601aa⟩,
⟨2855,0x24b07c83ac1c20da0588280120069,36,0x19014d429183d4002413f8b6d0d6618b85b7099b08e60e7a51649438d6a164c1e8c5788b271aa05344a6d94ee229000f40af0d7e1b105bd8b7816ec2a745c08b7701aa⟩,
⟨426,0x12583e41d60e106d02c4140069,19,0x35a869490bb216842a059396f61afc5bc06c416ec03544b8497d138529a2536c01e815e⟩,
⟨2855,0x19d107583841a20b104881a4032005,4,0xe7a41f0854003d⟩,
⟨3430,0x19d10d803ac1c20d105882a0120069,9,0x7a328021cf483c8d5025784e1497092fa⟩,
⟨350,0x92c1f20eb07082c4140069,44,0x1c984cd8736140215e22c986b512871acc2c9cb7b16f02d745924b218de800265bb0b4b16992db24af0b720c9b2942528827d81aa02bc460497092fa270a3ff8a6894db29dc53c466b931b22904ee09b9803d⟩,
⟨426,0x2000ff07c83ac1d00e106c035017c0b7,4,0x29165ae09aa939b⟩,
⟨2855,0x6eac3c010007f03f01e00eb070836c1620a004e01d0082037,33,0xb781ad42d784e896f6287231c4b780caa2dd847d895e068c2db818f040d890715042768af8157b1baa3744b8112e125f44e14a788cd7111a4c6c8a408f1⟩,
⟨2855,0x8703f00f907583841b60b10548280120069,38,0xb6d0dfd2db839b0a7907bb2df85bb8593907019363decb4a163e25c24ed054801aa28ec2a4452212872490257ca4588e6266c32dc0af0cd71b3443dc9b5937326364ee001e8d33⟩,
⟨2855,0xdd507e01f20eb070836c1a20b10548280120069,48,0x2a6c0928a9485ff043a326c03a00552d30037c1ea16420d1413f8b6d0e4c17462d74b6e0e6c27f64ff4b7b14f20f765bf0b7716ea29ea223498d914827704dcc99b08f111cc32dc66b8a4402bc4a1c01e962c002437885938ffe⟩,
⟨4964,0xdd583f81f80f007583841a20b104801a4082037,33,0x1707176c2d785d213fb27fa2bc45930d6a2dec5bc0b7612bc2dc85b70345063c120e2a084ed15d62af637546e8970225c24be89c294d129b622348a408f1⟩,
⟨2855,0x1f20eb070836c1a20b10548280120069,52,0x2a5454dc10e824a00e801542ff80df07a8326c009068a09fc5b68b4c0de72c622e8c5ae96dc2d785af49fd93fd2dec53c859387bb2df85bb89b212871ffc5ba8a7a888d22904ed047888e6035451d899b0cb719ae2a44522015e277000f4699931b⟩,
⟨5200,0x37540eb0708344150069,17,0x14011ad02bc03d316f00f045bf8b7b073f2a085bf0b770d5029da5bbcb7514f5⟩,
⟨2855,0xf907583841b60d10588280120069,38,0x3d1873d25785b70345063c2802241c54109da2af64d906ea8dd12e0451405938d5025c24be89c2888d22904ed047888e6035451d899b0cb719ae2a44522015e277000f4699931b⟩,
⟨5894,0x34de0f00758320150069,12,0x1a5235a8b7b0d7e2de03620b7612e125f44e14a6894db⟩,
⟨4220,0x1d60e106882c4122069,15,0x4c83e16d909fc5b68b6e073f29e45c1885d90b421503ff88a4003d⟩,
⟨3430,0x24a0d803ac1c20d105882a00d2005,27,0x2d7803a16ec043c1cfc02a80f707a81a2827f16da2a5a50d4b6e170220f23598a2812e125f422348a40a44196e335c5ef907c⟩,
⟨5899,0xd3783e41e00eb07083681a20b705881a4082037,14,0xb6516b8268e4d389b216f02ddc5bb09dc13b4263600f4699907c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2124,0xd64e9b84940fc07c83c01d60a90180080022005,21,0xb210983744b810d7c1ad45328b7e0d8c2dec4b8497d138529a2536ca768a4411cc4cd865b8cd7⟩,
⟨426,0x7f83e41d60e807082f816e0b1,6,0xa3d81aa268a4c6c9dc003d⟩,
⟨2124,0x3e41d60e106882c4140069,61,0xadb008029840c195a92a6c005ca949528043a1b3c03a0e4116ba2e8c73613fb27fa2cb43dd93641098015406f83d40d1413f8b6d16dc29e45c2c9438d660024379cb249643266e2c9c83e0ffe29da5ba8a7a888d229036d49b993b4263623c447301aa266c32dc66b8a911488057801e8d33⟩,
⟨2855,0xf907583a01c20da068032417c0b705882a4140087,22,0x65313dc2d304408b5e16b81e623b407260f971e5c590c076133729da335c98d93b826e600f478b8e6c⟩,
⟨3430,0x7e42000eb07403841b60d80680324140087,13,0x143927a6329879716982cd45974b5e16bb2d72534466b9476⟩,
⟨4964,0xdd503e41e00eb07082c4140069,37,0x149a194e3298b4c16421c9835985938e6c1bfa1cfcb6d07a62db85bf8a7907bb1ad05410b7e16ee29da5bbcb7514f5263634cc9dc13731522291001e9336196e057866b884c⟩,
⟨2684,0xcbb03e41d60e8070836c1a00c905b82c41520a004801c4082021,25,0x16431c7a39302738d6607ce0f7c6f40a7c07a85b647ff16dd29e24c6c9dc1373007a4af0b6e068a22904e1497092fa⟩,
⟨2684,0x3e41d60e8070836c1a00c905b82c41520a004801c4082021,30,0x8bd9694239c47d865091860b92180c282050809f829f0a3b14ee2854335cb6e94f126364ee001e96f02dd84af0b6e068a22904e1497092fa⟩,
⟨2684,0x7c83c01d60e10588280120069,50,0x6f38b27266e29f0578873d164c1e806b516f62de05bb095e16e42db81a2831e090715042768abd8dd51ba25c089b20d5025c24be89c28ffe29a2536ca76888d22904dcc9da131b11e223980d51336196e335c5488a4402bc00f4699884c⟩,
⟨2855,0x2000f907883ac1d00e106c03401700a0,10,0x65396982934091cb580ca528a253aca760cd7⟩,
⟨3430,0xf004001c20db06c0340140060,3,0x52686538ca6⟩,
⟨5899,0x3e41d60e106d82c4140069,57,0xf2e27a65c1884212bc21ee1a30347136b1d485ae8b34965e1bce58acb1896962d323598a3b12e125f44e147ff14d129e2452054810a814f818f0541088d120e37540d51336152255ecb8108f111cc32dc66b89da1ba24d90593884c26e64ee09da131b007a34cc522015e⟩,
⟨5900,0x7842000f907403841b40d805f02e016e037,9,0x110212be25689a5936029165ae8b4b1694⟩,
⟨5901,0xd6387e02fc17c08003e41e00da06c03501700b704001fc0fa06902f017007c03c,11,0x34846b509d128d027b46cd134b1b384daca458d33⟩,
⟨5901,0x5f82f80f907803ac1c20df06d035016e0b104881fc0fa06902e010407c021,32,0x1eb63994b8312bc0d1c4fc48fa166a28c45aecb5c170d25c24be89c296ef2dd453d48a413b8215027685410de7266e4dcc699803d263653b47ff0c79⟩,
⟨350,0x1f20eb07082c4140069,48,0x1d3a1a30b5c11ca26c05c346388ca7194c5c306f393372e1618f04838a8213b457dcaf8157b1baa3744b810a7c26c82c9c42601aa11e24cd84730a91196e29100af13b426e64ee09c28ffe29da53c466b888d2636452001e8d33⟩,
⟨2124,0x1baa07c03ac162069,9,0xd791a64362cb7e94f62dde5ba8a7a803d⟩,
⟨2684,0x99c28011807c03c01d609804801f40f0041,19,0x486fe81702db45b70a7916ec14f25bc06b496f61b5836b8a7696f22dde5ba8a7a89da⟩,
⟨3378,0x37af9a2133826012008002080f0060005,12,0x6a135002a863c07a81a2827f16da2a7455ec47888e6⟩,
⟨4964,0x19d107803ac0f2069,12,0x1a4c35a8b7b16f02dd84af0b7212e125f44e14a6894db⟩,
⟨5899,0x7c03c01d60b104801f40d2041,20,0x265b6469916da2db84d9053f0a7c13b43ff844691482a7455ecb81084c196e2a6401e8cd7⟩,
⟨5901,0x8003c01d60e106d034416e0b105001e40d2041,49,0x11ba23e8403c825162b2c625b248e911c30b960d681cf0ecc0bc40878041816d1a6401546f40013187e0f50b6c8a610d1413f8b6d16dc26c83ff844691482a5a54e8b810a911520239865b8a99007a335c5ef8dd12e1641f0426015e⟩,
⟨5901,0x4001e00eb07083681a20b705882800d2041,35,0x87803a005500260f50b6c868a09fc5b68b6e0b5d29e44fecb760d2b2de035a4b7b0dac1b5c5c347ff14ed2de45bbcb7514f5111a4520a969702109805785ef907c⟩,
⟨1926,0x1f00eb06402a00f0069,13,0x7860e7e2bc0b7616f02dfc5bd86d60dae29da5bbcb7514f5⟩,
⟨2068,0x2000eb07083681a20b705882800d2041,19,0x30fc40a0ae115e22ca43c31401250e5c3444691482e0421300af08e6196e2a6401e8cd7⟩,
⟨2785,0xdebe9b81d60b10540240082005,12,0x1ee1a2827f16dc0e7e53c84469148196e2a6401e8cd7⟩,
⟨4526,0x2000f107583841a00b105001e40d2041,38,0x8d7143b193c4e6c9ea13dc1e5c5bc057896ec15c20048b4c16692cbc379cb5816ae2d585ac45948ca528a24a1c85a0ffe29a253aca760cd7263634ccb81084c02bc2a64548803d⟩,
⟨5901,0x1a6f07803ac0f2069,9,0xd261ad45bd86bf16f01b105bb0a6894db⟩,
⟨5902,0x1ac907803ac0f2069,7,0x34986bf0d6a1b185bd8a6894db⟩,
⟨5903,0x2000eb07083401620a003c81c40d2041,28,0xb9638882f10dd11a645c2c854073f1a481e90446931b22905c08426015e196e2a6401e8cd700265b64b6d16dc26c83ff8b8691ae⟩,
⟨2654,0x10007583841a00b105001e40d2041,41,0x81b13b038886990dd1187e5c2c52f10a80e7e1eac6b68d7c1b1435a8b87970d00265b64b6d16dc26c846b87ff14ed2dde5ba8a7a888d26364520abd97021098057847888e6196e2a6401e8cd7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4526,0x10007803ac1c20d005882800d2041,51,0x2f6410f081b00e413502e580351c4401546e883d40d145c2c854073f0f4c35a4b79088d263654b4a9d157b2e04213047888e6196e2a6401e8cd72dfc36b0b7796ea29ea53b427f114800265b64b6d16dc29e45bb0b7816f61b5c29780af0ffe⟩,
⟨2068,0x10007583841b40b705882800d2041,20,0x15c24a1c85a11ae00265b64b6d16dc29e45bb0b7816f61b5c297840a0ffe007a5c08426015e⟩,
⟨5903,0xd37092c43a1c80cd03e01e20eb070837c1ba0da06802c410e069,33,0x1030f0c3cb801c13dc0a3c0f84a3104fe00ba0f504128c5c2db81ce896014f225c24be8a7694f52dba53c498d91481a6654e8b81084c21684a1c01e8012⟩,
⟨2085,0x49610007883ac1c20da06802c4140069,45,0x13dc28c43cb84128af10e7a2ca83d50dae2dec35f8b7816ed1b105bb0b878ca700245a60b348de72c4a5ac0b5716ac2d623294a288ffe29a2536ca7694eb29d8335c98d91481a6654e8b81084c02bc42d0943803d⟩,
⟨2085,0x24b08003c41d60e106d02c4140069,20,0x1afc1ea86c616f60e745bc05788af016521e18a008825250e4b8497d14d129b653d401e815e⟩,
⟨5903,0x1a6f07c03c01d6069,5,0x16f61b5c5bc0b8696ec⟩,
⟨5904,0x1ac907c03c01d6069,3,0x36b8b8716f6⟩,
⟨5905,0x6f5f3a024b07582400e20580180064022008,11,0x1108473050e04203ff8a77152d2a740bcc2b983e1⟩,
⟨5906,0x1ac8ce8092c2300eb074032416e0b105302401100870388144022005,16,0x3a03b30743816d17462d74473043e08781108a7716ea29ea4c6c8a40015⟩,
⟨5907,0xdbe092c1f00f007582dc162069,45,0x920b6c2398039003e043c5c4802a83e11cd81cd81df073a0f4c34ac6b496fe29dc5bc8b7796ea29ea00f4699952d2a74004c29084fe2db853c88a414ef2ac25c08426088d1bd05b64960170f25c24be87ff1710⟩,
⟨5908,0x37afac8ce865d84960f0075836816e0b105302400f2069,34,0x2db00720450087804197121cd834946b50c4c0aa6040c064005507c20f50b7796ea29ea2234699952d2a7415cc62e0de801be004cb6c8ffe0a5213f8b6e1148⟩,
⟨2068,0x8003ac1c20da05b82c4140069,38,0x6be0d8a1ada35a83d58d250e6c42a0b8a0dac2e265c402908de809fc5b64b6e12c029de53c8b8788251488205097092fa1ffc53b4b7796ea29ea22348a4003d2ac25c08426015e⟩,
⟨1963,0x1f00f007581c00d2029,12,0x1ada1eac6be0dac1b1435a46b514ed2de45bbcb7514f5⟩,
⟨3365,0x92c1f00f007582c4122069,14,0xb7f0dac0f4c34943d58736215053b4b7796ea29ea00f4a77970f⟩,
⟨2068,0x4001d60e106d02c4140069,44,0xaa636b06260d691ad4110801f00c800aa0f841ea0d250a46004c27f16d918b85b7046c92c029e45c3c4128cb7266c205097092fa270a3ff8a7694ee19ae5bc8b7796ea29ea22348a4152d2a745c08426015e⟩,
⟨2085,0x674049611807c03c01d60da04c01c0022005,15,0x3202a985291b5831306b48d6a29da5bc8b7796ea29ea317027f16dc⟩,
⟨5909,0xce8099849611007d02400e20300100044010005,2,0x221003e⟩,
⟨2068,0x1d60e106d02c4140069,41,0x17141b581484b8993362e2a209402a83e11bd0004c27f16d92db80f5096014ef29e43494b88170f262a4c8840a12e125f43ff8a7694ee2dde5ba8a7a888d229000f4a96953a2ac25c08426015e⟩,
⟨3365,0x1e00eb07082c4140069,33,0x16982d9032a8a53149b1ba247d8b85816d20f8004c47311ae2db232dc9910a442db45288b6e14f22e1e3ff8a7594ee19ae4c6c8a4153a2e0421300af0814⟩,
⟨2785,0x6f5f4dc0eb05882a0120041,7,0x5b64b6d00132db82b84a790ffe⟩,
⟨350,0x1d60e105882800d2041,18,0xa008af114bc2ca86d716f62de05bb4b760ae12e0421300af10b4250e4c54692803d⟩,
⟨350,0xeb07082c4140069,22,0xa0087a3194a1cf495e11a329444604522015e262a4a1c69288141aa04b8497d138519ae4c6c01e8d33⟩,
⟨1925,0xf10758380162069,59,0x5ae8a4596ae2696514460b1404008003dc62283e1109a3170a510af01b5c29103c287aa0a3c0154570873f07a84c5494390b429a2536ca7594ec29dc223498d803d1a6652e06be0c8229da5bc0659953a2e045bf065916ef2dd453d427f114800265b64b6d16dc29e432c466b8ffe⟩,
⟨2068,0x6b233a024b08c04401d60e806482c4152071,25,0x72043c16d8b890f1701244cd8473171507c253b84468e6c1bd001541ea10a8007a13f88a400132db25b68b6e0ffe⟩,
⟨1925,0x758380162069,47,0x2cc4730a790d1432dc522081407a8374485413b415e01cfc6d70b260f4a34986b5078500265b64b6d153a2a5a5b70b8116f029e45bf06598cb1196452e097092fa270a3ff8a6894db19ae5bbcb7514f52636452001e8d33⟩,
⟨2068,0xeb05881c40d200c,55,0x59e4b338b981cb23cc01cf0bdf1748085010f021d29d850a8446931b1a661a9802a83d4213c13e48a400132a5a5c08b770e6c15e22c98b7214d129b65bd8b7816ec0e7a1e8095e138525c24be86a812181bd05b648d48a44151446eca7891e102bc00f43c28ffe⟩,
⟨2068,0x7803ac162069,55,0xd425c852311cc1108041837b0f7e26a82c606030b9601c840a00c11ba24ed06b5170f29dc223498d8d330d4c15cc8c0805507a8427827c914800265b648d491bb29e247847ff16f62de05bb0a96953a2e045bb895e121814882a280af0785007a4e1497092fa⟩,
⟨350,0x3ac162069,30,0x64e11952d305894b5816b128a250043d1873d250e205095e121823022910545121702bc1e146998d5025c24be89c294eb29d8335c98d803d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1925,0xd37e7444960f107583a01a00b1,39,0x36b89a7077905200a2002e8c9c00245a60b5d0de72d605ab8b5894511aa03ff8a7594ec2dba53c4446931b2290057885a1315230232c466b96f62de05bb0ab097022ddc1cf4943803d⟩,
⟨1925,0x69bf3a224b07883ac1d00b1,22,0x14402a70ee02bc4473140128b21e1439e8d5029dc22340af1287007a0bcc2b98cb119ae5584b8116ee⟩,
⟨2068,0x6b272ec24b08c03ac12006802d0124040019,11,0x23981080b070a6a0bcc2b9805507a8004cb6c8ffe⟩,
⟨1925,0x34de24b07883ac1d00b1,45,0xa1927b84f5079716982cd25978b1296b02d5c5ac4652945128022bc440a03e11bd00f50b6c84fe2db43170a5112182db81e14a9d17022de032c4b7716ec1ffc5344a7594ec19ae4c6c8a4015e21684c5401e9181⟩,
⟨1925,0x24b07883ac1d00b1,51,0x2c9c9b994011b5a2bc0b7805490a685bd807c0d8b2df84860a9c17020482557caad956104e604d006f851e07c2015400984fe07a85b6462e14a22db81cfc96014f20f0a4b8497d0ffe2de45bbcb7514f5111a4c6c8a4015e21684a1c98a803d⟩,
⟨1499,0x34dc0f107583a01a00b1,56,0xc7827705430d791c442c9cb7e94f62de45bd098d931515142a3c6c58cb22df85c0857096ef2dd453d407b088d2aee55742e585db09b400d4a9c155f017a0f500af068a21680a8c39f9287007a0bfc27f114811e2239852200132db25b68b6e14f21ffc32dc3c28cd7⟩,
⟨1499,0x1a6e07883ac1d00b1,38,0x3a0b5d043c50d45ef85db2a56557c05e801319645bd815183d42db25bf034504fe2db45c08b6e0ae10e7e53c817f8ffe19ae5bbcb7514f5111a45200af10b4250e00f45220785⟩,
⟨2124,0xcbb044012008a0268124060020,4,0x160004c1ea16d9⟩,
⟨2654,0x6f5f2ee26707582c4150020,15,0xfe80f70e7a0becb6e04fc2db45b74a78888d22902398a9d1561⟩,
⟨3365,0xd37e5d82000f107583a013e09002680c0040008,26,0xb3c96ac174047c0a28839e1748500410a021d15e201d042614eb29d850a8b760cb119ae54b4b8116ee07a8004cb6c8ffe⟩,
⟨3237,0xf107583a0162020,38,0x65280cd286a2d78692805509fc05b4b6e073d017a004c1ea16d914bc3ff8446931b2290057885a1287262a2a28522003d11cc32dc3c296ec1962335ca9d15472ac25c08b7705db⟩,
⟨1499,0x7883ac1d00b1,44,0x3b60000153814a15e250045938dae0eb01cf417d96dc0d0e1a2865295612dec35f8b8116f019625bb46c416ee2dd8176c47888e6151e2a2865b8a440f0a5344a6d8cd7111a4c6c8a4015e21684a1c98a803d⟩,
⟨1925,0x19baca48260120021,13,0x11b61488172430183df07b80f7427e16da07a65b64b6d96dd⟩,
⟨3237,0x4001c20d8068033c1820b7050027c10e060,6,0xb1896991e18329c8f811e6⟩,
⟨3365,0x6f5f3a224b07883ac162021,54,0xb3b1697006632988e404f9194a510c5a08b5e01142bc4a0d03d411cc36b827e07700ef21478244027305200174a7716dd111a4c6c0af1315262e176c3530de82ac232c466b81340e7a4a1c0098785216800f48a414f11ffc5bd8b7816ec25784e1497092fa⟩,
⟨3365,0x37af9d107883ac162021,22,0x27e02a307a809ec05e8a441a4a04d039e96dd111a057894382fd00261e1485a003d229053c47ff1561⟩,
⟨4220,0xce80260120021,7,0xf8452203d40d1413f8b6d16dc⟩,
⟨3365,0x7883ac162021,11,0x5c08b770d25257841f097092fa270a452085a003d⟩,
⟨4526,0xd37892c0d406801800a403200a,6,0x144051e05465584b8116ee⟩,
⟨5899,0x19d112583c41d60b1,49,0xa709ba2e980390b4100de02c057888e628341dc06d702880174015800983d42db213f08d711810ae635407ff14ee19ae5b74a78888d2290057885a05db1a4a0bec39e9287007a5bd8b7816ec2a5a5584b8116ee25784e1497092fa⟩,
⟨2654,0xce883c41d60b1,23,0x2f400983d42db2297865b8a442e165584b8116ee0e7a4af097092fa270a3ff866b815e21684a1c01e8d25⟩,
⟨5899,0x1a6f12503c41d60b1,48,0x2cec5a5c0198c9d019a172c5af007200e801ec10e8ba4194a05b499b08e6151432dc522088d26364c5498b85db1a4a37a002a83d4216800f406f80132db25b687ff04fe2db829788a40cb119ae5bc0b76152d2a74551cb8116ee⟩,
⟨5899,0xd3783c41d60b1,32,0x19014a49068dae28342bc440a0c5c2e1654e8b7b17022de05bb8b7616ef2dd453d40af05db1a4a13f88a403d4216800f400996d92db45b7052f0ffe⟩,
⟨5903,0xdd569b440a0f107481680b2019,12,0x283436b457805490a685bc86c596ef2dd45bc0b7b16fc⟩,
⟨1499,0x3c41d60b1,81,0xadb046229f8675003700fa036c4ed021d1ba02e8c7110ca50286133830284cb266c2398545024a196e291062e0c072e1e5bf865916f6008000d407c15042df856aca95958b2a705c08aaf955c2ab6558405a81340a3c1cfcb8580df00aa37a000983d42db213f8b6d16dc14bc349498b85db262a4a1c85a12e125f43ff8a6894db29da335cb7916f42dde5ba8a7a888d2636452001e815e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨245,0x37ad9a212504601d60e905881e0090020,63,0x27cc40609a41b3e27684ed880208c803d46020c0715b656acaf215f1099c132c26d155f2ab8556c0200035048803e007b013405461cfc9510dad1aa053b8b7916f4111a00f40af02fd01be004cb6c96da1ffc14a052204fe2290239899b0cb719ae5bb86b416ef2dd4176c57814f52de05bd8b7e1702⟩,
⟨2654,0xd3766882300eb0588160082020,11,0x1cfc85400f814c200f427f114800265b64b6d0ffe⟩,
⟨3365,0x4a410007903b01a00b204101f00e0060020,6,0x4c7064e2bc055dcaaf155d⟩,
⟨148,0x6eab34424a0bc84601d60c905881e4040011,48,0x174610049fe8bdf1c440b904ee07db103618d404a157a2bc457746a816f4111a4c6c0af02fd26442a2801e88e62dec32c8b7e0a781ad05bbcb7514f50bb6136826a04cb006a015400996d92db43ff82940a4409fc452065b8cd7⟩,
⟨5899,0x40a07603881a00ce05602400f806e0300178098022006,6,0xe286d306fe20241b79581⟩,
⟨148,0x37ad9a212504601d60b103c8120040011,72,0x193c2d742e5807400e406a0b8596982a545484b6415782aea33a86e7864e1a04365c6cd098e0128132c26a04da006a024802a94d129b65bf4a7b16f22de8223498d815e002a4c885450a90007a14a065916fe2a0853b452f16ee15e05bc0b7b16fc1b6a29e05220d682e045bbcb7514f50bb611304730cb719ae037c00996d92db43ff827f1148⟩,
⟨245,0x1bd6cd109282300eb07482c4090020,38,0x26d0d25006a091007b013405461cfc85403d4012829e007a888d007a057817e80df00265b64b6d0ffe0a5013f88a408e6266c32dc66b8d682dde5ba8a7a85db14bc5bb8b810a44⟩,
⟨289,0x1bd612503e41d60e905882a009203e01c0098040005,37,0xa82024237406ea11c3268e5b14b65169b2d34052c0a192760e7e4b8497d14d129b65bd0446803d02bc29104731336196e5bb86b405db19645bf0b810cd72dde5ba8a7a8b2d⟩,
⟨3365,0x6f584940eb06082040f0071,11,0x367c53d0a792de85bbcb7514f514884cd865b8cd7⟩,
⟨245,0xdeb668849411807583a4162020,65,0xb0167c0bac2008e22268c1c086e809a913b41f6c40d863502e00490692843707a842a03d70121099613502ab80350a62040859682c101ea35409c296f4111a4c6c0af02fd00265b64b6d0ffe26442a2801e852809fc45204731336196e362c6b405db1964335cb7796ea29ea5bc0b7b16fc14bc5bb8b810a44⟩,
⟨289,0xdeb668849411807582c4092020,55,0x36c66d95762aea241831e0c5413b437506e804ce09a806a89da00351a4a155c15281020a682cb46a816f4111a4c6c17e80df00265b64b6d0ffe152200f429404fe2290239899b0cb71b1635a02ed8cb219ae5bbcb7514f52de05bd8b7e0a5e2ddc5c0852200f5⟩,
⟨747,0xdd569033a024a07582c410005902880f0040017,39,0x10f85d183d4194a1cd8302803709720aec446931b09fc45200098de82db25b68b6e0ffe26442a28522003d11cc4cd865b8d680bb65bd865916fc19ae5bf8a8214ed2dde5ba8a7a8bdf⟩,
⟨747,0x37559d012504601d60b104001fc0fa020,49,0x3d40e6c0154151803505d621104d488f82bd657c4abb15750c78190c483938529a2536cb7916f4111a00f40af02fd00265b64b6d0ffe0a5013f88a408e6196e335c6b405db2dfc5410a7696ef2dd453d452f16ee2db8374c4ed0a44⟩,
⟨426,0x1bd6ce809282300eb05882000fa020,42,0x1b82a30e7e42a01ea00941af206a86ea02eb13b45bf4a7b16f4111a13f88a402fd00265b64b6d0ffe1522291001e9336196e5bb86c58cb22df8335cb7f15042e0453b4b7796ea29ea03d409096dc⟩,
⟨148,0xdeb668849411807e83ac162020,47,0x132401a81430546388839f90bb21500f5004a0d7927684b8497d16fd29ec4c6c0af02fd00265b64b6d0ffe26442a2801e8528148813f88a408e6266c32dcb770d8b1964335cb7796ea01ea2bc009094f52de05bd8b7e1702⟩,
⟨148,0x6f5b3a024a08c03ac162020,13,0x1aa14f2374004a16f42db829106b417022dde5ba8a7a85db⟩,
⟨245,0x34dd9a212508504120eb05881f40e2020,30,0x3983d4064a04d439b02e813521ffc07b06350c7829e44ed0d50270a223401e82fd00265b64b6d0ffe0a50291027f114811cc32dc66b9579⟩,
⟨289,0x8c81a808203f01d00dc0600200088028010005,11,0x1cc0d402e80c281ffc00a95382a4254d0a951537⟩,
⟨323,0x668849411907e83ac1c20b104001c4040011,37,0x38f010620fc5ef82e41c441f6c40d863c024201546a8131b02bc0bf400996d92db43ff89910a8a007a14a027f11482a68574ca9515370c6a239865b8cd714882234abc9538⟩,
⟨426,0x9401a00700300148064014005,3,0x9cc09a02a3⟩,
⟨148,0x37ad9d012503ac162020,38,0x6928a7802860f50854073f0354374007a955e2a7054dca9a8094196435a0b7e16ee2e04335cb7a16ef2dd453d4446803d02bc176c17e80132db25b687ff0528148813f8b6e1148⟩,
⟨245,0x6a7329024a0a404401fa0f907582c41520960388080022008,33,0xad403940a5c1cf007d0106088021b96c415e04e4c9510fb52a264ed0a7594ee29ea223498d815e002a004c9910a90148800f478b9336196e335c6f40ffe⟩,
⟨323,0xd4e652049414808803e41d60b1054827c0fc07c0388080022008,23,0x3c34b2793302d9e4d549a293471b9003d4b7a16ef2dd453d498d803d26443b3078b9336196e335c6f40ffe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨747,0x1bd7ca409281d60b104f824010207c0388080022008,50,0x2b891c3234c5b14b1296cb2d9e4e802d611f91f88375405a0d7902862b84b760cb21b145bc06cf0d6e14f429e097092fa270a53aca7614ee2dfa53d8b7796ea29ea176c009932215142a44522003d2a5a56347660de81ffc4cd865b8cd7⟩,
⟨2654,0x334424a08e04401fa0eb05882a412c09003c01c00b2020,66,0x5a7101f21e8327c868946212c4033499c110316ba3168b3b16ba2c10593c42605342d905b1cb6316c42d922bc09c9923c1ac8544c9da0dac25c253b4a7594ee2854223498d84fe2290004c9910a9115202a3c522003d11cc0f506b496f219645bbcb7514f52de05bd86b505db1e2e4cd865b8cd71bd05b64b6d0ffe⟩,
⟨747,0x37af9a212503ac16209f04802040f8020,53,0xca517be2e8c10f021d00f611a43270a5e15c25bb0b780dd119645bd86b40d6a05d65bbcb7514f5111a4c6c2ed80df26442a28a9695472af629847660de809a8133801a805507a8004cb6c96da1ffc54e829404fe2290239899b0cb719ae276c522003d⟩,
⟨747,0x1bd7cd109281d60b104f8240102020,41,0x10491d14593cb18947b26605b2cb679355268a4d1c6ea8a7c1ad02a0853f0a7905d653b4b7796ea29ea4c6c8a405db26442a285488a8f148800f4a9d157b1d9837a0b6c96da1ffc4cd865b8cd7⟩,
⟨2654,0x334424a08e04401d60b104b02400f80780380164050020,12,0xe7e5bb052f16f01ba25bd86b40d6a2dde5ba8a7a85db⟩,
⟨245,0x1ac8ca4092829011007e83ac1620a904e8258100078038812007c02f0130080022008,21,0xba308024ff45ef8e22196436b807a8af02de0335cb7796ea29ea223498d815e26442a28522003d⟩,
⟨3487,0xd6489282e00fd07582c413a08003e01e00e202f,16,0x107e2f7c4060e221b3a32cc446931b02bc4c885450a44007a4cd865b8cd7⟩,
⟨245,0x329024a0b805202200fd07582c413a09604001f00f007102400f805e0280130080022008,5,0x73f2dd803d4b780d9f⟩,
⟨245,0x6f5f29024a07582c413e09d04802000f807803880f805e0280130080022008,37,0xba3194a10f85ef883f1018050cb780cb22dec2b846d696fc2ddc374407a822c2de45bbcb7514f5111a4c6c0af13221514291001e952d2b1a57587660de81ffc4cd865b8cd7⟩,
⟨245,0x33a024a07582c4120020,70,0x5d208371bac50c05ef8d9d16bc38886e896f000e832c4b7716ec035026a4a92870205d003d452f098e13b41f6c4ef881b0c6a34c817584cb09a8136801a8ecc012401540b68a6107a835409c2931b02bc0bf46f4001526442a2801e85281488239899b152d2a74551cabd95e301ee025065b8cd7111a13f88a400132db25b68b6e0ffe⟩,
⟨323,0xdd5ea7449419e0ce06681c20c105f02f01740b7050027c12208704001c40d0030,17,0xb5e21082d8c41b90ef174851a48fc91f023e8461082510451d483a0476616f0⟩,
⟨556,0x33a024a07582c40f0020,56,0x1ba238884ed10bb103618f0578861408b618140b501432c565894b1886511adc36b89c2931b02bc37a006f932215142a4454805281488239899b153a2af65bb86588d6a2dec5bc0b76073f215003d401e80f7012832dc66b888d09fc452000996d92db45b707ff05db⟩,
⟨148,0x19d012503ac162020,68,0x1ba23888535864e1036127424d84b90c2818140a190bb2c565894b188af1241a23b848d8a78020436d41160d6a2dec35f8b780cb11b105bb8b76073f215003d407b95f02bc655ecaa7153a01284e14b7796ea29ea223498d815e0bb6004c6f416d92db43ff89910a8a15222a4001e8528148813f8b6e114811cc4cd865b8cd7⟩,
⟨245,0x3757a9d12508c41c20c105f02f01740b7050027c12208704001c40d0030,4,0x28658acb129631⟩,
⟨245,0x37579a212503ac16209f04e8244100071,45,0x19c218242fc5ef8da0193a23b8b64969901ea5bd8b780cb12dd81cfc0d515612e0435409c294d129da223498d815e05fa004c6f416d92db43ff89910a8a15222a402940a4409fc45204731336196e335c854003d⟩,
⟨556,0x6f5b59023010c08141f20eb07082dc16209d04882000e407101c00a4010005,22,0xc286b71a0633c81390b781ba837409a391c316ae5b3cb6496782de85bbcb7514f5111a00f40af0134⟩,
⟨747,0xdeb6c8b5362310b803841820be05e02dc14009f04e824411c08704001c40d0030,20,0x16c62d7441f9084176c43bc6ea0ba328d047e48f811f420943a90b1596312de85bbc76616f6⟩,
⟨245,0x334424a07582c413e09d0488238100071,57,0xa4d16de36542a48a571ba035e48e18b5704585b24b3c02eb2bc05748af595602abc5574aae155b2ac206a81518cb22dec1cfc6c596fc2ddc03d4b7e94f62de85bbcb7514f5111a057817e80131bd05b64b6d0ffe15142a445480528148813f88a41336196e335c854003d⟩,
⟨148,0xce809281d60b1,35,0x1cfc0d516ec2ac25bc0b8116f61ad035a807a90a80d1a1a20347068720f802502940a442dde5ba8a7a888d007a05782ed84fe22900bf40098de82db25b68b6e0ffe⟩,
⟨245,0x19a207582c4150070,23,0x6a828f073f2dd85584b7817022dec35a06b516ef2dd453d4446815e0bb613f88a402fd00265b64b6d0ffe⟩,
⟨556,0x1a6fce808c01f20eb05b82c413a091,32,0x1c7a0f4493b13372d3e5344a6d94ed2636176c6f414a2088c42702ae80131ffc0bf4b6c96da18b8025027f114801ea42a0b6e13b81962335c9b9803d⟩,
⟨2654,0x37afa6f12583ac19808003f81f40e206802f014407c005,14,0x4818ce311cc06605ef0b5e1aa05344a7715f72dda5bd8b7816ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2654,0xdd5e7401d60b7058827412208e040017807c038,61,0x53015e209245ff0e6505a2403c7a190252390297841d8dd5268628d8b2d962b2c2808b06a80de801be2a6462694a22a745bc0b761373238216d82f88dd11c4415749dc170a18b803d4854109c19620ef80d515612e04004c7ff02fd2db25b6827f16dc22900578446803d088c025066b931b⟩,
⟨2785,0x34de26612583ac0e205a0248064014005,3,0x2c0003294ee⟩,
⟨2654,0x6eaf3a00eb058827412208e040017807c038,42,0x41a0bde16bc3d34b0a0e3d07a22bc4570933614bc53b86f416ec1c4415749dc170a18b803d4854109c19620ef80d515612e04004c7ff02fd2db25b6827f16dc22900578446803d088c025066b931b⟩,
⟨3485,0x1babd3783f01d60b104001c40a004f,14,0x5d98ce3107e20e46a814d1111a0578aeb17022dda5bd8b7816ec⟩,
⟨2654,0x1babce803ac16209d0488200070021,63,0xdb437306fe19c623983f30cfe1682212c5b18bab1b3a2e90a218e8414bc16241c2058a1ba216d871105f11aa05344a77131b1bd015cc4d509ca270a4270aeb16ed0aba5bd8b7816ec27705c2862e00f5215032c41df01aa2ac25c080098ffe05fa5b64b6d04fe2db845200af088d088c025066b803d⟩,
⟨3487,0x6eac4ce0f907583841820a004f823810e080038819c0bc03e,13,0x163120945b3c8fc93471baa3b308f30903266c2398afb9702⟩,
⟨3487,0x6eaf3a00eb058827c12208003e81780b805102780f8078028,54,0x373070c06da32941cd14431682367c37f0ce30fcc273c6a814d129dc4c6c4d509ca270a4270af816ed0aba004c17e96f62de05bb09dc170a18b813f88a40cb1077c111804a0cd71d0237a0b6c96da1ffc2d8c4258bab01ea42a001e96dc02bc2234aeb1702⟩,
⟨4036,0x3757b2307c83ac1c20d006682c414007c,11,0x5a6065316c8287636806e88cd7263636d49dc003d⟩,
⟨3487,0x1babce803ac16209f04882000b805102780f8078028,52,0x11cc2d04373144306da2ea41cc0d9f29dc338c4e795f01aa05344b7686fe0fcc3f105af0b632e145bd8b7816ec0aba004c7ff02fd2db25b6862e04fe229032c41df044619ae42704258bab01ea42a0b6e015e111a5758b8109aa139402509c2803d⟩,
⟨5899,0x4001d60e106c034019e0c9050027c11c087,9,0x167c2d2e415465391f01e6053b0a150cd7⟩,
⟨3487,0xdd5e7401d60b104f824410005c028813c078028,72,0x22165b3060b935523f24d1c5648ad41baa1b60766080013fc4cd84730b4128865c2c3738d9f0dfc338c3f309cf1f882bc45af084b15ee2d8c5d58d5029a253b8446931b02bc3134a5109aa13944e1484e15d62be05c08b76855d00260bf4b7b16f02dd84ee0b850c5c01ea42a027f114819620ef8223009419ae00f47408de82db25b68b6e0ffe⟩,
⟨5903,0xd37e7402000eb06782c413e091,25,0xae115e24cd8b858ca5263642706588cd70aba004c17e8c5c012813f88a400f5215000f47408de82db25b68b6e0ffe⟩,
⟨2654,0xdd5e7401d60b10488200070021,42,0x6540d9d106e367c5d2170f0c0a16042c005d80b9629789dc170a263615cca51109c2dd832c466b855d077c06a8ab0970202bc223422300131ffc0bf4b6c96da18b8025027f114801ea42a001e96dc⟩,
⟨3487,0x8003fc1d60e106802c414009f,11,0x5a60b670ca7274047e48f514ec29dc335c98d803d⟩,
⟨5904,0x1babd9189f849610007c83ac1c20d0058828013e07c,12,0x23cc4cd851b942e2a263f109b994eb29dc2a6401e8dd1⟩,
⟨5906,0xdd5e9bf3a00eb058827c122081,29,0xdae1ae05c406b90dd51b3e510cb87909c1962335c2ae80131ffc0bf4b6c96da18b8025027f114801ea42a001e96dc2dec5bc0b760ddb⟩,
⟨5907,0x6f5f6fdb2307582c40fa071036013c09a005,10,0x5d9883c19c62d8c0cc0d5029a222340af15d6⟩,
⟨5908,0x353a10007583841b00d0050027412204c,10,0xb3b169716a8329881291c816bc53aca150cd7⟩,
⟨2654,0x6eaf3a00eb0588244070021,52,0x2cf85a5c5d00ca728983a105d217132e2837546b90d591ba238882e585d80c0a5c486ed8a5e2dec5bc02ae8cb12dda5bb01df01aa29d850a866b888d2636057827f114805fa004c6f416d92db43ff862e0094088c427007a90a8007a5b70ab09702⟩,
⟨556,0x3757a6fce803e41d60b805b82c4122081,33,0x13431baa28d86b9165b1ba208b071111c10b961760302971226362a6484e055d00263ff817e96d92db4317004a04fe229003d485416dc277032c466b803d⟩,
⟨5910,0x1babd4e89984960fa04001f40e80710340134078030,8,0x16cc27445ef0b78106857c0b810dd3⟩,
⟨5911,0x33a00eb0588244098039,42,0x30285d8194a172ca219714168253b898d8de8213823983860523135427289c2855d00263ff817e96d92db4317007a90a8277036b8b7b16f02dd814a465883be0a3c13f8b6e1148088c025066b803d⟩,
⟨556,0x37579d007582c4122021,48,0x174c20dca170bde268c3f106e897162e2e08b06d716f62de0157465896ec0e1823981df05230a5214784cd899913202978a770cd7111a057827f114805fa004cb6c96da1ffc31704d509ca01284e14223109c01ea42a001e96dc⟩,
⟨620,0x35e99d007f03f41ea0eb0588200078029,32,0x17fa09b0235147c2a263668b7e94f62de85bbcb7514f501be528862e09ca01280a8c09a155c035414780098ffe05fa5b64b6d04fe2db845200af088d⟩,
⟨620,0x36459d007583401620a004001f0052021,44,0x28d051dc8fa0ca6194e5a60b640dcf04d8367c30285800bb0172c711131b0ae6313062e14a201284e549dc8dd02de855840d5051e00263ff817e96d92db413f8b6e114802bc22346590cd72dde5ba8a7a803d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2654,0xd6405c01d60e106882c412208003901c4052005,18,0xa68b7617662e8c5ae8af0107a20fc86090bf21762f7c6a816ea29ea22340af16f0⟩,
⟨4036,0x359197610a83ac1b00d005002440e20510268090028008,27,0x6855d835a1f223d0cb3496142cf659f85cc03d11e603a105780ba315ea2d8ca76142a2dd453d40098de82db23ff822316f0⟩,
⟨5911,0x1b22ce8092c42a0eb04c014409c04c01c0090020008,28,0x3022fa000d04bd06a42398073053916820f1c5d314ee19ae5bbcb7514f501be004cb6c96da1ffc13f8b6e0c4c18b85288a9c15a6⟩,
⟨5912,0x36459d0125851023010007583601a00a0044019009804802280e0032008,28,0x2d2e329cb3511f41f221814798803628d02ac86070aa01576004c6f416d92db45b707ff14a21964335cb7796ea15e053d4b7816f6⟩,
⟨620,0x33a00eb0588244100021,74,0x19e0345002e5c609dc0dad0ab433a83f30cfe07a209c85780bab15ee5c5c7e2084404d82978a6894db2de44c6c06f8573088c427007a8d8b29de32c866b8c4c18b8528804a16fe2a0853b4b7796ea29ea0a8c09a16f02dec5bf0a8e957d2ab854e0aaf95d22aba5780aaf01aa0a3c1cfcb77022c215000f40098ffe05fa5b64b6d04fe2db845200af088d⟩,
⟨626,0x6b204cc190075832414009d048822010e04c,9,0xe8428863d345a08b5d29dc335cb7514f5⟩,
⟨2654,0x10481f40e204d01800b4048005,2,0x3e0325⟩,
⟨626,0x67401d60d005882440fa021,91,0x306c60884a310121b9017207cf14bc20f07e2027211b24cd89a18a362cb6585071e83d115e0470429a05cb0492162425c05d80c0a367c6a812e125f44e1498d8de801be15cc54c8c5c1394111884e14ef012832c866b82a302685bc0b7b16fc2ab855a0aeb955b2a70557cae9155d1bb635646ea0d722ac206a828f073f2ddc004c7ff02fd2db25b6827f114802bc2234b7a13731b5a35bc07a90a82db809b011616f22dde5ba8a7a803d⟩,
⟨626,0x33a00eb05882440fa021,45,0x53902982bc041e10bb17be09c86ac8d5001ea362c6590cd72dde5ba8a7a8c4c18b8528804a16f02dec5bf0ac5955f2ba455740d5051e0e7e5bb811610a8007a004c7ff02fd2db25b6827f16dc22900578446826c⟩,
⟨2654,0x33a00eb0588244092021,54,0xb4c16c8192250f45fe8b5d0302060000d03520a7253aca77131b01be4270b7b0cb219ae3130b7e0c5c2944025015181342a70557c6ed826c1ba009c8b7a16ef2dd453d4ab081aa0a3c1cfcb77022c215000f40098ffe05fa5b64b6d04fe2db845200af088d⟩,
⟨556,0x19d007582c4122021,60,0x2d30329cb6411941b9e28dca8993731b5a35c06ea0d9f0c0a17602e58e2221762bc052f13951ba009c86ed826c2ac206a8b78051e19645bd839f96fc2ddc08b0a7594ee19ae5bc8b7a16ef2dd453d4446931b02bc13f88a402fd00265b64b6d0ffe23022a6404a109c01ea42a001e96dc⟩,
⟨620,0x69bb3a01e10758324162091,78,0x99c10f711be402c8e084b92390460830293d31d023e447a196ba2cd25978b1596252c285a58b4c938529a24c6c8c0909c07a2111885d8035181c3cc460b0de8277009049b98dad0aa63130a5116f206b4005c5590be800805bbcb7514f518b80250b7e17022ac203e0a9c155f045855700d5051e02bc223415182fd01be13f88a401340e7e42a001e80132db25b68b6e0ffe⟩,
⟨620,0x34dd9d00758324162091,56,0x285c327847305cb09721760a218605289047d0653826c277036b460b0553189800d402000f82df842eca9c17020482557cab081aa0a3c0a8c39f94ee19ae5bc8b7796ea29ea223498d815e05fa037c00996d92db43ff827f16dc2290528862e00942150427001e822c⟩,
⟨626,0x1babdbf6a743c010007583841a00b104e82440e2005,17,0xba428905c4c5bc0dd1239a5c5071117022dec5bc06538ca619ae4c6c84e003d⟩,
⟨2654,0x69bf3a01e008003ac162091,38,0x5b18b5e106e50dc5d20ca11b3e5c48b8786050bb0172c1390ca6111a4c6c0af109c2ddc5bb46588cd70aba004c7ff02fd2db25b6862e009409fc452007a90a8007a5b70b7816ec⟩,
⟨5903,0x67402000eb06482c4138091,79,0x200048286fe19c631ac47307e619fc0c445a0884b0bc62d8c5db171006b420dc6ea970a28863d0c6cf97122e1e3a048c105cb29a253b806f9181294426a84e51385213808b01e884462dda32c466b91ae02bc22346a816f62de0551caeb15f72e045bb8b0a16252d322e44b3c969414bc50a86f4055d00263ff817e96d92db4317004a04fe229003d4854003d2db853b0b76026c⟩,
⟨2654,0x33a01000758324162091,38,0xb898b781ba25c50711170f172259e4b4a0a5e29d850a898d8de821385bb46588cd70aba004c7ff02fd2db25b6862e009409fc452007a90a8007a5b70b8116ee2dec5bc0b76026c⟩,
⟨620,0x19d00758324162091,15,0x5c289dc0ddb14bc32c41360cd709fc452062e009401ea42a001e96dc⟩,
⟨2654,0x19d007582c4122029,29,0xaf02de014d0b7b16fc2e0455840d500f80a3c5bbcb7514f5111a057817e80132db25b687ff022c0a8a09b02ed84fe2db8452062e0094⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨556,0xce803ac162091,28,0x420239829a8ae1054a5bc057896ec077c29782a2826c045803d48540446007a176c27f114805fa004cb6c96da2db83ff862e0094⟩,
⟨620,0xd37e7401d60b1,39,0x1b24188806e180201c85f485b60080024829188e62e225c546b515472a7454b4b7b17022de05bb8b7614ee111a176c06f8c5c012841f002a83d40458004cb6c96da1ffc13f8b6e1148⟩,
⟨2654,0x6b273a024b08c03e81e00980480164060005,26,0x364831100dc30040390be90b6c0100049052311cc5c54aa3952d2e0435a8b7e16f601be317083e005507a85b6827f16dc⟩,
⟨5903,0x6f5f591a6ed20099c1d609604381c406002000c8044018005,28,0x2cfc415c0e78f301cd82bc01cf043717be2e8c39f85210428087810e80f72ac254b497094ec28545ba8a7a801500aa5bc0b6b1336⟩,
⟨5904,0xd6467404ce0eb058827c0e205902b00e002e00c,51,0x4a8839f9108277001a4798934b23e835e45590af0182c154c5f40534189832c86c596fc2e045c3c265933619ae5bf4a7b16ef2dd453d4446931b007a37a006f80132db23ff827f14a218b841f08a403d404585b68b6e14ef04d80250b7804db⟩,
⟨5904,0x67402300eb05881c40b2037,43,0x1b240168311156409085f40c4c2df85508b8115282a5a5c54b8800720b6c00d4020009202da148cb7796ea29ea037ca510c5c20f801541ea04fe14bc08b004a00132db25b68b6e0ffe0bb6452044694ee⟩,
⟨3487,0x4441f20eb06802dc1620a004f81c40a0040,23,0x28d0a898dd0108037506cf91e629d653b8b7a088d02bc362c9dc0cb22df85c08a968cd72dde5ba8a7a803d⟩,
⟨3487,0x33a011807582c40e2059,63,0x4cc04561355268a4d0c6ea08401ba038888e085cb0bb018146cf93b8280435e457812180a9214d06590d8b2df85c08a93952d2e2a110846f88e62e20335cb7e94f62de85bbcb7514f5263605786f40a99007a317083e005507a813f813616f014bc08b004a00132db25b68b6e0ffe0bb6452044694ee⟩,
⟨2886,0x6b233a026608803e41d60e807083241620a9,31,0x10e85c78b4601d800f8a0114ee19ae5ba8a7a888d2636528883e005507a808b000984fe22904ee09b99218012800f47360de82db25b68b6e0ffe⟩,
⟨2886,0x19d008c03ac162059,50,0x506965b2c864d340b6933611cc2d187360d642a5a2bc090c1373277036d4b810534196403d44128d681ad4367cb780a5e29da53b866b96ef2dd453d4446931b0bb613f88a400131bd05b647ff0a99007a528862e009407a808b0b6d16dc⟩,
⟨2886,0xce803ac162059,84,0x108810f06b90b5d1ba832789a2969823044938b5e0a0d1c823938b2d96432c4a4d346e812a2252c39b039f81aa27704ce82918d7924304cd847305492dfc32c8b7b17151ad0362ca8216fc2a54574caaf17020a8a54dca9a153a168c4e14a7694ee19ae5bf4a7b16f42dde5ba8a7a888d263605782ed82fd1bd0460454c803d2944317083e005507a808b000996d92db43ff827f16dc229053bc1360094⟩,
⟨2573,0x67404ce10007c83ac162071,74,0x422043c1ae42d746ea0c9e268a5a608c1124e2d7828347208e4e2cb6590cb12934d1ba04a8894b13852de84c6c8c08a99294453bcb7b16fe2a0853b490c0cb22df85c08b888cd72dde5ba8a7a933a266c00f4ae98e6c0e7e06a8aaf15370a460578446826c0a8a084047302fd00aa0f50009907c04582d182ed84fe2290317004a0de82db25b68b6e0ffe⟩,
⟨2573,0x33a026708003ac162071,53,0x139b28f8595851a0a3626864e546ea0dd01ae035bc6d68527141a5344a6d94ed29d653b8b7916f402bc2a6462e121819645bf0b811711111a335cb7796ea29ea025010808e605fa01541ea00132db25b6827f16dc20f808b08a40ffe168c4ce899b003d⟩,
⟨2573,0x19d013383ac162071,35,0x149c9dc0ddb141a084047314d129b653b401e815e05fa317083e0cb22df85c08b88805507a808b000996d92db43ff827f16dc229002505a3088d19ae5bbcb7514f5⟩,
⟨211,0x19d007582c40f8071,54,0xc0829b17d02bc0069929613483740b7a003d02bc528862e09ca2de05bd8b7e04422bc8549cac4873f01f009b06bc8529019054d8a949715141a41f0a770d8b2dde5ba8a7a96fd29ec5c08b88805507a808b000996d92db43ff827f16dc229002505a3088d⟩,
⟨211,0xce803ac162071,55,0x22b09cc133026aa4d149a18dd41080034c9dc0d7911be14a410800c82a6c54a4b8a8442141a48606590d8b2df85c08b8894ee19ae5bf4a7b16f42dde5ba8a7a888d2636057817e8de81532025001e907c00aa0f5011600132db25b687ff04fe2db845201360b46⟩,
⟨2573,0x1bd7d916bd04cc10007c83d41d60da06c034016e0a9050026c12c0870120044010005,20,0x19305884b27964b16ba3b10018134b17fa51a0a3d9330270a53b4b7b0cb219ae5bbcb7514f5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2754,0x19d00fc83ac16207d,44,0x1584329865396982c4a5af0b5e931b04d81eb807a92182a8e2f7c287152d168c223427f107c27702094a9d17021ad0004cb6c8ffe29440f5011616da2db802508a40cb21ad4034c2ed8cd72dde5ba8a7a803d⟩,
⟨1294,0xce807e01d60b1,64,0xe401bc2db0af00974359060b136b267053b894896f02dec14a40640a0d2770136c11980df11be09b0473021017be1438a96888d104a0b64a9d02fd168c41f090c0cb219ae00f4b810d682dde5ba8a7a8c4c18b803d46b500d30bb6015427f114807a808b0a511181012837a000996d92db45b707ff131b⟩,
⟨148,0x67401d60b1,44,0x24143744b62965b2c4a2b08b5c96bd0a1c4ee046f8825042054e890c12912e0432c807a8d681ad4034c5a3026c00aa0f5083e022c2944025000982fd2db213f8b6d16dc1ffc335cb7796ea29ea452001e85db⟩,
⟨211,0x12583e41d60b103f81f00a0019,57,0x9ec1abc28043aa0a37135446542ca85a20b48316803294eb29dc057817d95f72e0415cc8c08a992c4a2bc495113b40e7a14746b505db111a00486f396c91ffc36709b716ba2d8c3680b7b16f02dd836d498d95131ba25bb89b993b819624af004a138525c24be866b803d⟩,
⟨245,0xf006682000eb058826c0a2049,22,0x64b919516bc2e9064e0af515ee2f7c98d803d1962335c6b516f62de05bb095e0094270a4b8497d05db⟩,
⟨211,0x4960f907582c40f8019,49,0x146926c447e88ca8dd518b4034c03280f500242bc4b4c16ba1bce589491e12a22d905b18b64951327684e546d00dd11ffc4c6c17d96ee1b6a4ee06588cd726e600f48c0873d0a3a35a8b7b16f02dd8176c44692bc270a4b8497d0094⟩,
⟨245,0x12583ac16207d0280124032005,39,0x20f04048d590f7e211406089aa07a8165462d8ce300ca06446a814d129e2057817d96ed2bac5c08b770573230242a039e851d1ad45bd8b7816ec0bb6223495e138525c24be804a003d⟩,
⟨245,0x92c1d60b103e8140092019,38,0x14f81ef0a6a089862d878507a65b64000001301ea3ff8b6d96dd29e245200af152d2b1a5c08b7710a80e7a14746b516f62de05bb02ed888d25784e1497092fa007a0a9417d8094⟩,
⟨556,0x12584001d60b105001f4092019,48,0x9a408d006f8535194a148c6f4001318b62e9099b08e607a60f5057b8b00086e2f7c07a82a51ffc53b8b6d96dd29e24c6c8a402fb1962335ca9d17022ddc42a039e851d1ad45bd8b7816ec0bb6223495e138525c24be804a003d⟩,
⟨236,0x24b07c83ac1b40d006482c41520a0,24,0x28d24f707988ca61f2e5c147360f2e06a203b098d96f02dd84ee065892bc01284e1497092fa19ae4dcc01e92a2⟩,
⟨620,0x92c1f20eb06d02c4140019,41,0x122e26379c5bc133716bc2e9099b13fb27fa50080760ffe29da53b898d96ed2e045bb89b992a215e208b006993b81962335c01e873d0a3a35a8b7b16f02dd8176c44692bc270a4b8497d0094⟩,
⟨556,0x4960f907582c4140019,45,0xf971e3a50087bd93362490393873616ba2cd2590c6f416962d325b6464d94a104d84a88578822c1ffc53b8a78931b277032c466b9373007a460439e851d1ad45bd8b7816ec0bb6223495e138525c24be804a00d3⟩,
⟨620,0x92c1f20eb06d8340162019,53,0x13322534393873612a22d744e6cb59164315e25a58b4a169910283270a410c5a28ec536c98d815e2a745c08b7713b8230242a039e851d1ad45bd8b7816ec0bb6223435312121bd05b648d491bb23c208b001e8cb1257802509c292e125f4335ca788ffe⟩,
⟨620,0x92c1f20eb0680324162019,39,0x4cd872d8e4c1cd84a8898d93b826e61cf428e8d6a2dec5bc0b7605db111a37a0b6c91a923764784a788ffe2c8059a4b5d1622232a09b065892bc01284b8497d0cd7270a460401e822c⟩,
⟨245,0x92c1d60b103e8124032011,12,0x86e03d46b516f62de05bb095e0094270a4b8497d05db⟩,
⟨211,0x24b07c83ac162019,40,0xe82d7810f13fb17be09b057880f500aa004c1ea16d9235246ec8f086a60458034c854073d0a3a3ff8a78888d007a32c466b952d2e045bb86b516f62de05bb095e0094270a4b8497d05db⟩,
⟨245,0x69081d60b103e8140022005,29,0x21600be01f40bf0d0319d80e3c404883c1ab22114446815e2a5a57583df80c11ad45bd8b7816ec0bb65c08b7712bc270a4b8497d0094⟩,
⟨236,0x92c1f20eb06482c40fa011,45,0x1625232a4cdc07612a20e7a051899b08e608842f7c07a94ed29dc223498d815e2dc832c466b8d6a2dec5bc0b7612bc01284b8497d05db26e600f427d89aa09c015cc8c0938500265b6427e00d322905b74a788ffe⟩,
⟨236,0x4960f90758324162090,26,0xb2490792d924a586d00dd101d80f5001e85db2ddc5bd8b7816ec257802509c292e125f436d427e16dd09f6034ca789148⟩,
⟨556,0x4960f9075832416207c,41,0xe1119425a60b0416252c2813e4b6416c91c4436806e8931b2ddc5bd8b7816ec1b6a4ee08c084fb213800f47328de82db213f006991482dba53c47ff10bb01d832c495e0094270a4b8497d0cd7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨620,0x4962310f004001d60d00588244110018,34,0x65084f91c2209c898d96ee2dda32c466b8d6a2dec5bc0b7612bc01284e1497092fa0bb6460427d80131bd05b6427e11482dba53c47ff109c007a5850b129608⟩,
⟨620,0x49623107c83ac1920b1,68,0x2e1613e4a218b472e282d045ef170710702ed86b90dd5268e2e44b3a16ca2cf25a54b4a026c2c4a53aca7614ee28544c6caeb17022ddc4ee08c084fb213839946f410bb1962335c6e988e611ba051811616e402bc1cf485400ec007a35a8b7b16f02dd84af09c292e125f4176c00996d909f8034c8a416dd29e23ff84468094⟩,
⟨236,0x24b07c83ac1920b1,46,0x65094371cac13e46530e3d2d3259b0b30826c11cc0518116073d2176399484e10a801d8223498d815e2dc835a8b7b16f02dd8176c9dc0cb1257802509c292e125f4335c01e80131bd05b6427e00d322905b74a788ffe⟩,
⟨556,0x7a41f20eb05b82c40a0029,24,0x1ae437546d00757268e5b14b65169b2d34223401e815e2ddc35a8b7b16f02dd84af004a138525c24be82ed8db5⟩,
⟨556,0x24b07c83ac1620a8,58,0x6ea93471ae45b2842296b81ba24d389da127604582c00473077004e60a4015381340e7a5344a6d94ee111a4c6c0af02fb2ac25c08b770d6a2dec5bc0b7605db277032c466b803d09f626a827005732302004cb6c84fc01a64520b6e94f11ffc2bc407612bc01284e1497092fa⟩,
⟨620,0xd64e6e84962310fc03e41ee0f4070830417e0bc05b8290130018,10,0x87790d409f251a499511e626704ee09b984fb⟩,
⟨626,0x24b07c83ac16209e,60,0x237443bc8ed04f92770595486a132804d84ed4905965b232a589427d96ba2d8c32c466b937324784ed098d93952a263744b7716c91b4003d421b8af101d835a82ed83d4215008b000996d909f85b747ff09aa09c0034c2b9918129e24520b7b16f02dd84af004a138525c24be86da803d⟩,
⟨211,0x12583e41d60b1,62,0x65510e8232846d813910d4265009b09da920b232a5a60b5d165b2c4a48f0b6416c62d92544c9da13951b40374407a843707a842a01160af101d8004c4d516d909c013ec27e00d3230215cc7ff16dd29e24c6c8a416ee1ad45bd8b7816ec0bb636d49dc0cb1257802509c292e125f4335c9b9803d⟩,
⟨236,0xfd07c83ac1b40b1,45,0xba4106e51105ef8caa194c51dca3493382d305ae8b6416c6268c4e4ca8994eb29dc223498d815e2ddc4ee065893731adc36d46b516f62de05bb095e0094270a4b8497d05db15142a40522003d266c32dc0698cd7⟩,
⟨245,0x7e03c00f907583681a00b1,47,0x3698b65948326aa4d1c6ea891f19c6273c6388c79194c329c6a814d126365bb4af815f72e044ee065893731adc36d46b516f62de05bb02ed8a8a007a239899b0cb719ae27686e880ec2ddc4af004a138525c24be852200d3⟩,
⟨556,0x3f00f90758368162051,62,0x3018508194a13f05d203d415ee1114578868a1f6a4a88854073d1baa05189a3865000245b286f396432d285a6407a8bdf1aa03ff8b6e94f1111a45200af16e426e635b86da8d6a2dec176c5450a4411cc374407616ee269c4cd865b80d32de05bb098d93b819624af004a138525c24be866b803d⟩,
⟨245,0x1f807c83ac1b40b1,35,0x5a60b6700f5268e50c06ea8b5e174820ec41a0d9d04583540446803d02bc5bb86588d6e1b6a35a8b7b16f02dd84af004a138525c24be82ed9336196e034c66b80ec⟩,
⟨236,0x7c83ac1b40b1,51,0x33b04e7890318e231e46530ca717be20ec6ea867f268e1940b4c16ca2d785ae007a89da1ba203b06a8088d26360578af815f72e045bb89dc0cb11adc36d46b516f62de05bb095e0094270a4b8497d05db1514291001e88e6266c32dc0698cd7⟩,
⟨245,0xfc83e41d60b1,40,0x17be20ec6b30dd526f05a60b62939b2d7c5af0b5c96b81aa053ac446931b02bc5bb89dc0cb119ae35b86da8d6a2dec5bc0b7612bc01284e1497092fa0bb62a285488a4401a600f4a3b00ec⟩,
⟨556,0x3348098048010404201f,4,0x7a813f01f70508⟩,
⟨245,0x7c83ac162051,67,0x2bc47260af71cc42e9082511f6194a3b30301822c0d1442a039e8650028c36809bc00122d8a4e6cb6516be1bce590cb1896952d285a646b30bdf1ffc53acb6e94f1111a4c6c8a4015e2dc85bb86b516f62de05bb02ed8db5277032c495e0094270a4b8497d137315142a44522003d11cc4cd865b80d319ae51d807600f5⟩,
⟨620,0x7e03e41d60b1,39,0x5a50653939b286051286ea8b5e174820ec41a0d9d1aa0223498d815e2ddc4ee06588cd71adc36d46b516f62de05bb095e0094270a4b8497d05db15142a4452200d3007a51d807600f5⟩,
⟨211,0x3e41d60b1,41,0x144a19542e90b4c08372d90526c9a313932a2609b007a80ec266c2a405450d6e196e291006993b81b6a53aca77088d263600f40af16ee1962335c6b516f62de05bb095e0094270a4b8497d05db⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨236,0x1e008003f81d60dc06d82c40a0005,36,0x28602d786568199289433b05d20d16107c20d86ea888d263605786588cd72bac5c08b770d6a0bb636b006996ef2dd453d4a7696fb2dec5bc0b7612bc01284e1497092fa⟩,
⟨245,0x10e87802000ff07583701b60b1,14,0x9090caa2736527498d803d19624af004a138525c24be866b9476⟩,
⟨236,0x7e83ac1b60b1,47,0x291054504fb1acc5c285ef8d7001d8375407a80122d30379cb6416c42d925298a4d8c5a1ffc53aca7714f126364520b770d6a0bb636b006996ef2dd453d4a7696fb2dec5bc0b7613b919624af004a138525c24be866b803d⟩,
⟨245,0x6681c20da06082e81620a1,4,0x230229108ca8a8a⟩,
⟨620,0x6a743c010007e83841b40d805001c40c0051,11,0x2e90a240b6328d22d78a3b943b194e3298b780bdf⟩,
⟨626,0xfd07582c4142051,36,0x16bc50f45b516c82cf837908d496242c46588852200f5151446ec8f08ffe29d653b0a77142a29e235a8b7b16f02dd8176c9dc8cb1257802509c292e125f4335c01e80ec⟩,
⟨626,0x7e83ac162051,42,0x5d114481e602e905788b6315ea51a45af138b287a5b14b3c8de72d2a5a50b4c826c04e42f7c7ff14eb29d853b8a15131b1ad45bd8b7816ec0bb64e549dc8cb1257802509c292e125f4335c01e80ec⟩,
⟨1093,0xb801fc0f2071034019c0a0030,2,0x68b083e⟩,
⟨1294,0xf083f41d60b1,58,0x8c09182148847a8548939c1baa1114671819928d22d789c591c3287a0048b6296ca1bce5894b4a96942d3235407ff14d129d653b8446815e2dda5758b8116ee1ad4176c6d600d32dde5ba8a7a94ed2df65bd8b7816ec272a4ee465892bc01284e1497092fa19ae00f40760272⟩,
⟨2573,0x12586681fe0fd075835016209c,20,0x26ee4eec90596c42cac4e6c8f5118223024ee407a80ec19624af004a12e125f4335c01e9385⟩,
⟨2672,0x4940ff07e83ac1ae0b1,48,0x1d9e29c078b8de72c9e5b1039e88ee27361d6099b08e614f026485478a91196e29107ff088d02bc5b90af197022ddc35a82ed8dac01a65bbcb7514f529da5becb7b16f02dd84e549dc8cb1257802509c292e125f4335c01e9472⟩,
⟨2573,0x3340ff07e83ac1ae0b1,19,0x47486550a0d01ea4c6c9dc803d01d81438a39148319624af004a138525c24be866b8a70⟩,
⟨2672,0x1fe0fd075835c162067,47,0x2bc4292940209f2237499b0ca723d44d0c9090d9a2738470c9dd96ce2d9058905068a70290653b8a78931b2290578cb8116ee1b58034cb7796ea29ea53b4b7d96f62de05bb09dc8cb1257802509c292e125f4335c01e850e⟩,
⟨2672,0xff07e83ac162067,57,0x10212050403c64f91822302291053c083f17662e908fc944c194c32a807a96082c565894b6416c928f84e30a3b946914e0223498d815e2bac5c08b770d6a0bb636b006996ef2dd453d4a7696fb2dec5bc0b761395277232c495e0094270a4b8497d0cd7007a03b0139050e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<93 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7c00f001d803a007200e001b8036006a00d00198032006200c0b8a802f005c00b4016002b005400a40140027004c0094012002300440084010001f003c007400e001b0034006400c0017002c048400a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xf401e403c007700ec01d403a007300e401c4038006f00dc01b4b87806c00d601a8034806800ce01982ae8ae100ca0190031806203540184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c0114022004300840104020003f) else (if page<3 then 0x17602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a809301240244048008f011c0234046008b011402240440087010c0214042008301040204040007f00fc01f403e007b else (if page<4 then 0x1fa03f007d80fa01f203e007b80f601e803cc07900f101e003bc07700ed01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d4104a034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0017e02f805e80bc else 0x27c04f409e013b027404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c049409201230244048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106020a041008181020202040007f80fe))) else (if page<8 then (if page<6 then 0x2fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b20a5e02c605880b0816002be0574699015c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e05180a28144028405040a0013f else (if page<7 then 0x37a06f00dd81ba037206e00db81b608be5c100da81b4036606c80d881b0035e06b80d681ac035606a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f else 0x3f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c92e1007200e381c6038a07100e181c2038207000df81be)) else (if page<9 then 0x47808ec11d0239047008dc11b0235046808cc1190231046008bc117022d045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210103a083c107020d0418082c10502090410081c10302050408080c1010201040007fc0ff01fd else (if page<10 then 0x4f809ec13d027904f009dc13b027504e809cc138827004de09b8136826b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a02530a2609481288250049e09381268fc40498092c1250249049009181228244048609081208240047e08f811e8543 else 0x5780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d)))) else (if page<17 then (if page<14 then (if page<12 then 0x5f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b688d702d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd else (if page<13 then 0x6780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd else 0x6fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d)) else (if page<15 then 0x77a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c1838207020e001bf837e else (if page<16 then 0x7f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f1093d07c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be else 0x87810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd))) else (if page<20 then (if page<18 then 0x90011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117822d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a0892112022384460888110c2210441088010fc21f043d else (if page<19 then 0x98012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481 else 0xa0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1)) else (if page<21 then 0xa7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c8298853008b814bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144840a05110a20143c286850c0a16142828485080a0e141846f05050a08140c2810501 else (if page<22 then 0xafe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae055b0ab415642a2970a0ab0155c2ab05550aa8154c2a905510aa0153c2a7120d0a9a15302a5854a0a9215202a385460a8815082a08540 else 0xb7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c08580))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xc0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb817682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c0 else 0xc7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c161828304822c0c10181c30306050c08180c3010601) else (if page<26 then 0xcfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6213032906510ca0193c327064d0c98192c32506490c90191c32306450c8619083208640 else (if page<27 then 0xd7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a41f03c286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a083408680 else 0xdfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be))) else (if page<31 then (if page<29 then 0xe7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe else (if page<30 then 0xefc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543a987520ea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e else 0xf821f003df87be0f7a1ef03dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581ea83d487a80f4e1e983d287a40f561e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c207830f041e043c0077f)) else (if page<32 then 0x100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c2 else (if page<33 then 0x107e20f841e883c107620e82228839107020dc41b0835106820cc41908312e125c1c418082f105c20b4416082b105420a44140827104c2090411882210422080b8b081f103c207040d881a1032206040b8816102a204c40908111020203c407080d1018202c40508091010201c40308050c8820104018802 else 0x10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426814305d63884425884a1092212042388461b421d504228844108621084208840)))) else (if page<40 then (if page<37 then (if page<35 then 0x117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c else (if page<36 then 0x11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc else 0x127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e24787ac891d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd)) else (if page<38 then 0x12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c65c304b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093c else (if page<39 then 0x137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c else 0x13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc))) else (if page<43 then (if page<41 then 0x147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1430285c50b0a151428284c5090a111420283c5070a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe89fc else (if page<42 then 0x14fe29f853e0a7d14f629e853c8a7814ee29d853a8a7414e629c85388a6f14dc29b45360a6b14d429a45340a6714cc29945320a6308ba29885308a6014be297452e0a5b14b4296452c0a5714ac29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e else 0x157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a80)) else (if page<44 then 0x16022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5608ac0 else (if page<45 then 0x16842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b02 else 0x17042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac5c505aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d145a20b43)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x17842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba71b3a2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171c2e345c60b8b17142e245c40b87170c2e145c20b83 else 0x18002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c1390bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a209b05e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc3) else (if page<49 then 0x188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c01 else (if page<50 then 0x18fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c4418865c0c6210c41 else 0x197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab195432a46538ca6194835986518ca2048e32846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346528c8c191632286448c88190e32186428c84190632086408c80))) else (if page<54 then (if page<52 then 0x19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf else (if page<53 then 0x1a6e34d869a8d341a661eec0af14502e0c5c38b8693641a621e186980d2f1a5c34b46960d2b1a5434a46940d271a4c34906918d221a42348068f8d1e1a3a34705380d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff else 0x1aee35d86ba8d741ae635c86b88d701ade35b86928d6d1ad835ac6b50d691ad0359c6b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d38)) else (if page<55 then 0x1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436806cf0d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d78 else (if page<56 then 0x1bf237e06fb83511bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb else 0x1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa)))) else (if page<63 then (if page<60 then (if page<58 then 0x1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae295472b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d else (if page<59 then 0x1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a04b858e801cfe39f873e8e7c else 0x1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb)) else (if page<61 then 0x1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb else (if page<62 then 0x1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b else 0x1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d))) else (if page<66 then (if page<64 then 0x1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f0c7e10fc11f803efc7df0fbd else (if page<65 then 0x207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe else 0x20fa41ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d1eb04130825904a209241208239046208a411082190422082410081f903e)) else (if page<67 then 0x217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a421084190822102420083f907e else (if page<68 then 0x21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be else 0x227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe))))) else (if page<81 then (if page<75 then (if page<72 then (if page<70 then 0x22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e else (if page<71 then 0x237a46f08dd8e22237246e08db91b6236a46d08d991b2236246c08d791ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb1195143246508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e else 0x23fa47f08fd91f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c032a08ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be)) else (if page<73 then 0x247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a48509099212242203d4908120f241c4830593920b241248209039206240a48109019202240248008ff91fe else (if page<74 then 0x24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e else 0x257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e))) else (if page<78 then (if page<76 then 0x25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be else (if page<77 then 0x266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f0128143806985db263c4c7498e00ec2636283498d131926304c5c98b1315007a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe else 0x26f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2134326844d049a0133f267c4cf499e133b26744ce499c1337)) else (if page<79 then 0x27704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd1379 else (if page<80 then 0x27f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b9 else 0x287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f9)))) else (if page<87 then (if page<84 then (if page<82 then 0x28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a2513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439 else (if page<83 then 0x297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a else 0x29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba)) else (if page<85 then 0x2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa else (if page<86 then 0x2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a else 0x2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a))) else (if page<90 then (if page<88 then 0x2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba else (if page<89 then 0x2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa else 0x2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a)) else (if page<91 then 0x2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a else (if page<92 then 0x2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba else 0x17022e025c00b7f96fe2dfa5bf0b7d96fa))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 9, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5897) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5891, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank30144) j)) : ∀ i<5897, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
