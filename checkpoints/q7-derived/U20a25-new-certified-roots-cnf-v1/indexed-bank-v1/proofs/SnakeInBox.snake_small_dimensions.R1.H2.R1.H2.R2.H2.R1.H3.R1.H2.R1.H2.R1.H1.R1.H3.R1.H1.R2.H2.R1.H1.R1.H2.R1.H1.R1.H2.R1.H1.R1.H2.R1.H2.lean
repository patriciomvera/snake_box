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
    let pair : Nat × Nat := if page<93 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x2eea1b02bb166a402010180902070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201b501cb2fda01b0300e020827222d19210d0401c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190403348b01e10f0c03018128100c090230e002cb20510f072907031b02bb019609021f20011e0903378208291304032eea1b02bb166a1f4110080402e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020100804050201af2902050307100f0702030b010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef03aa080f7a05021001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,565) else (0x3001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f31280904028f5a2e2fd902fc550f164110070b0432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233841a40201741060330891b02e07a1711060433847a170a0730060301b718082804032f33fb42025a193007057131e601832718050401c0300807100f050701061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040220581e020608020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a033383224f1329100421080201af143c031e0502318a018040200404318a0180411f180503019c2f8502bb01804020101803050a00,525)) else (if page<3 then (0x34a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060230a402ce0408057358070302bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd02260503180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080201e01c03120a49060531881f1c0445572907080271018007071206060201872d02a52d32a8045c350803378a04251004032eef02b33d0183201f05030c0901071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c8040201e01008073c0502380102202002021808050300,563) else (if page<4 then (0x1b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c142404032d3488713e2e020208070c04140c012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f8502b32008051142285f090233fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301b702d22fa60291520454070333d43003040c1406030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023298370602205049070330a302a33d350e403807033192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c05022f33fb3d7238050401c027020431c61b213807180818180c050b00,612) else (0x30fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e06020708090315031d0c080202850804032d080705080201c01f190703021f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc260918060430b501b1100f091206071909034331d9021c1f061a0a07100a02318a018040200f05035c02fd31d9780f0910170a0707090c02328a0e1808060c17110705041b0c01318a0180370a1621011a080133d1611638040236da250335040301bb140c21040332a55940241b091803180901039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060332d72d024038171909180714050c00,594)))) else (if page<8 then (if page<6 then (0x36e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a060201e133842a061c06085009320a01038c0c090329050436f210020510038c1c09031904062d090131e623081878050201f730cf0180103137060201f92f8502b31e0a5808372909023192740c2f1805032d33a402840838410e010207180b04030c090315050407080a0f080719070204872ee903a728084f060333c6280f06220811070204b52ebb03cf08103f050c2b090132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e09022f31d902df722029060301da071f030403050202021b060401d60305021008071908035623018703045b34b801a2030501c01f0811040303860d01020712060711080a030187029032d57a3a05042f34b86e0c093106040907060a215827090107070b0231a93001873a0701062408012d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b308070321050900,627) else (if page<7 then (0x1f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a017131e62b40010204112709080903100e02338c048a020f07050407050e0a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e010702041420080501910f09181a0607051c090230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c0198030102cb0f0611110818220182090101b4338323082830060231bd460a04018c150a07020335050a090107030c09631401018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c080102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a1804084909015b01e332dc360233080202031d0b0236de080c030336da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807030c1217780e0234b97107010502041d080236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240050700,620) else (0x30010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d21920070413060302de0623100509060302e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a012c30d202e0110208032409010908060116200843120101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038060121060600,387))) else (if page<9 then (0x43380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b6231820071806022d31d301b81f09100f3a08670a03019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b0101e019040205050707010a290609060516070201c020100f0306060130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e3217220404018e32201801060f07022d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070800,552) else (if page<10 then (0xe724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b52c030534a83501aa110405180703020c0807070301e70a08030436d70f091820010605080201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f20090117070131e628180f11030409030902328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106070201c0172404110501338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e0202d22ee102aa1308300f20200429100c02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060501e32d31cf01f8071a0701971107050407050c081000,585) else (0x180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201036201032018020230010310100202018d333f03033001031008080301400103200206030120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238070109040061480c0305073507420f0f0b022d33d901d9020510080741090101e0100807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f7804022f8602a33d350e4038070233ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af14350303019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a8040201972006022d33a95001a80711100f20090333ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e051c080700,456))))) else (if page<17 then (if page<14 then (if page<12 then (0x492010131e601e002010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc0309090401040101020b020001cb30f7010b091102013c1f0437370d0103860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136de1110080719060336ef1008070811060336ef1008071108060336ef10080712050401b7091f08090107071f09013d432f301907051a08013192740c052a11071911150a0133ef0f071208071917080230a403e102380710060201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702379903041701020c070236fb1b0a170304080708012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380810090400,428) else (if page<13 then (0x1c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b0305038c0c41030436da113c030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e030401d101f90f3a071306043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010133b0010132bd0b0200,504) else (0x30010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111f180704423e601f060b0f0a080435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c040d0400,412))) else (if page<15 then (0x30a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a0140010210010202200201019e32a9280f051c160a041d0a0108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020f0400,401) else (if page<16 then (0x2eef03b337400402103002022f85048a020330b801c03f035505032020020220010310101003016e2f8502bb68582006031b02e00b01971910060233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f09010180403f0a0711060240010320020e030132df02ad21040d6b0708094b0a0203db2f8502af5b045c44070201c00f3003061b0602348f69671d040336eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05025a2eab02db052338271920170a022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d33201807050311080032af01032eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f0302043806012eef03aa085e2b0501500a262604022f8602f01b0f0869062a080104872f8603a9096127060132ae01801f0819480820080103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a10018918100700,569) else (0x2001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e3380061277050233cd01037131e67a030333ae4f02033392023b030333980104329118370303019d2f8603ad022b400602202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906022f8502ca051123087f090809024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030331d9023b4010110600,413)))) else (if page<20 then (if page<18 then (0x3c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407012f02d32f8502e05340280715090132d93303d7280b0617070236e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a1830040213038c0502160204122b09022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e110400,516) else (if page<19 then (0x20010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157204150700,452) else (0x30a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012f8501b301c01709220e700801308a01c02018031606022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea01ce7c442030012c1a290a0130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c050901400404170400,467))) else (if page<21 then (0x20010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee02032f33d4019a030320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030102e00b080f3810090730090234b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb020402eb504f030320200202201808030102d32eab02b32d5b280e11290902348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f26030705130702081801c00303400103200206030133ac30343e04020a08781f230506010180403f1113050240010320040202358f022e200a1703070201c021180204050101bd120e0a17010501190900,465) else (if page<22 then (0x7c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a08000180010133ac30077004012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012905236e040232f70d6b0f174106012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d450303180802020233cf019e030335b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133d10d6b0f17023f070120010308023e030101ff030e133c190600,413) else (0x1f731b7018024040131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231d9401073040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a050233846b0304300826070101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c04021b0400,422)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x30b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a080130da0c0180052a11031d08022f85028b01c7182009081308011010020101cf102003060f0c0701202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f020634c2550b1f09080f030608110b02400103200202020180601f060b300603338f601f070a0729070330e201ef5a02019c0711072302041801021d0f003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc03030608301c0700,509) else (0x359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f05043191552b400f300a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c090101ff0608221805024001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fa8018a01c32004170a780801338201be054a731e0600,514)) else (if page<26 then (0x180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801019e2f85028b5543283f070230a3028b5553180f060332ac01804708302106010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a0801713191552b400f060432ac018047083505030180403f03020418070134881b023c5f200a07022b280850090502018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050230e60180063d0419060235af3c4738040331bc3702b7030732c4690282030e2a50301109020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c040432ee1031601f09060334b8757c3f040535b03b450a30050535af010734b07d019b2003060810200900,546) else (if page<27 then (0x36de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b060132b801037131b1086f04016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f8602ea054a0a264007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a01042eef03b3084f040232b80908460402404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f030320200202432ead01b201f80738081820210a00,418) else (0x33c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c090101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c64240b00,327)))) else (if page<31 then (if page<29 then (0x31e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c050330d002c42107171106033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c2007013291186818040131fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b8010432d7350e720e050132cf3010018304022e319601c01f19290603339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a030333811020630204280700,473) else (if page<30 then (0x41c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a030333ae4f0203019d2f8603bb1f4005020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a0702019d32e002043291183737040302fa21300303019d3390020433de4f07090402300808030131d802e012312f05032f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211906020b06017f1911060201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b10f012001a10501018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a90202329301023383010332d5430180280400,456) else (0x349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad70040201b430a302f210306b0602038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b37703032f34bd026b1005022d35b0020331d90187020334dd0182020334e57a02032f34bd027304030808020208057b07040233a75e020333d70671030401b63383224f0f050333fe010433df010535b20e79030434b9010634a90e7801070140070110010308023e030131d901870803030233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030310010308010301e334dd02043485010433d7018601200402021e20290400,431))) else (if page<32 then (0x1fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c7087804023397022051040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a0401329118373709052c0700,400) else (if page<33 then (0x1f00f020501f106080306050301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c02067131e66b0f09050434b96a010d01070218080301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01866a0f031e060333b301866a0e01051c07080201f00f090318041907011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060231e652100246050201811e213f04022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e061c4e220e1208022f85028b0180401f20030e0801028e30b71b02d17a030903091b110b02019e30b208565f0625160911063f050c0e012f86028a019f08191f29070235ad023c7f040430e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a080235ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c2f0200,547) else (0x404380301019d2f8603b2030402bd019d2f8702e24f2810300801019d2f8603bb1f162a060102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c330603019d2f8603bb030402e05b1f0303019d32b810180403318e07090f20091916080332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b070133c43737030235b208061032301e20080201f831ce184f040332ca010433c6010532911837300709060101800103400808030134a217092048380a063109002f8602e012030302df0b073178050102e00b2a0e18600601028e30d301ac020201b9200302020317010e0a0f0501b4018730ea01c1018f200302051701020c0307070f1103028e30b702e8131d550809080201f00f03020438060101ff0603073105015b33b301866a0708060433b301866a0906031e070201f00f03021c050201f00f061b04027131d80e0d3e0f110f08047131e66b010e05047131e60207029031d00185030702eb32c21303075b01e332c4116b0306052d33b101f001020c06040192020b01091820300800,536))))) else (if page<40 then (if page<37 then (if page<35 then (0x1c0380728080502182006010512010908070a0201c038072e020502101a06010e050531a501b13708101106032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219080332ee08080511191107090f0a470a0d01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a0605012d33eb01800d02200e3b080401804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a70838050731da350a0e04052ee902e73f1107090712560901019c32904f030230a103a3020333ae18370302019d2f8602f04b0403019d2f8603902b1f0502019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020638310400,477) else (if page<36 then (0x1ff020c0a2c050235aa40481e2005025c33c6211f51171e07020401022f33a3020196026401020c090435901b027c0e050534b96b020b0135060336d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01400102080102780602030133ad01fe04112d3e060532fb02b0150a2305072e32cd02b0080d111c023c090533ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010331e6350202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f51506010f60070131b601c03828015f0601101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060231d702e00310080720070431b601f803030f050401a33f070710050331b601f80303120d060302b803152a040501cb380717040432f9093a03061e21070704053f070304090712070201b718290601210f0702019b1c190703170502080a51360c00,523) else (0x34ab08066a16050334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b33cf0e01202029161009035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f12060132ff05124058050234b80a0840283006022e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070233846c0608090e0118080232f70805019304032d33a901ff03052f33ab018d720819060334a20f31480f05040199070701071206035c2d33a901807818060434a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a2906025c32c901800606730e0310090301fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205370900,564))) else (if page<38 then (0x2b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705032c5b32cf01f804065b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d060101990707080120060201f807140d0f11060134a20f0e032069060301fb04031e17050234b208204c2616090701039a02060105080404080414080c01010605060709061a06380a00018733c82020018a050103af0102380802020602020201e107110707021a060101800a0140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840050434b306111030191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a4060819050234ab0865211221370700,500) else (if page<39 then (0x401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060135af027a0212060a0219070a0133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d0701018732f0031b09380711010707110e0d022c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a071020380900,511) else (0x80830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb0180253b0600,463)))) else (if page<43 then (if page<41 then (0x318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f020501050c101d030e070302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a26190702010710090202ce040f0f1a18060301fd16290502110960080134a2070e221917060202d3328f100810050233cb0103019d5a2fdd01f908050202a4161019070a15070302b1151102170a17070402a515101905020a100502590b0101f72eac018b0284040f090405570a012e338f0818040230f301f9261907050501991629050202180f5109011001b0102f0501031018500a0132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070231d20201be02201f060332ec490e10040301b40101f62ecf019001cf290711480a0102e608080511190a0707090f0a470d01019d2fd502023801c003041f021e020711263a1001019e010532a7010431e641102831050101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c303f0400,562) else (if page<42 then (0x30891b018301dd030e020848010a0b03040438030102a72820080553081305370a0131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa030203050233811c4601af0a093802031a0f01300d0135b2047515040235af7c070e04022ff602cf7c0c0905022fd9029010203710062a0801021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a060134c9070f020707190701019c2ee902fd0920204807025a30fd01834a01930307090f3811010e180e0235af7d0c1208180601318a0180080632050234a70c066a04042f31bc02e70f063b0721010707210c0233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032d33a901f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af01891214040201fc030903150f0c070134a2110f20411f060333d8510193041805022c5b32cf01f8071107071109022f8502b301800e32050335820408057b1806035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e62b0180400400,547) else (0x180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021504050f040b0818101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030135b10402082b0f0c1015080a02020638410400,362))) else (if page<44 then (0x8040c03011b02d10189030330891b5101f94050060331fa01e30d501d050333b20a062b100f090116200a02081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a502025b34e5220180040133a106122a6f050101b530bd02c601406106013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e40080131f0018801b608330e21013f090132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c0701368b072807091906011101112f3f0502110140390612060101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e0202180103080802470400,402) else (if page<45 then (0x1f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b002032f34bd0273040335c0423703030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b9010634a906087801070120080133c8160a08711f060110010308021e030110010308041c030101f708060a1805011010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030334e801045b34e60204348e010435b2010533cf019707030333e76719060110060102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120040c490400,369) else (0x100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d070301f92fa801e0244316200702600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270703339d150a090830030c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06013201ae0b070a03031009160a02083b0e0101ad100f04433a0601181b03d12e040132c51b02ce018c02081b4c0800,468))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x3af0102101002020e020180030120010310047c030120010310010302087803012001031001030240020201bd23100e014006010e022003012f01e332d57a02021e07011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e02030102bc32f3113a310f21014f090004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331cf01e31b030431f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e0601380a070201f00e0105410206020f050119040633bc06110416100f0901390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e03012008784d0400,404) else (0x2550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e7018006040254060001800101123a60030130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703101010030131bd01e0031c0702382f110f0a010180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f03020408500800,386)) else (if page<49 then (0x2021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404550300,365) else (if page<50 then (0x32eb0e3249040301ff030204081006015a1b0b030135a90f08294908060a080106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eac03ad024104012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300349d01022d349b02022d3499018003010e1101053b3f060101d001fc020401807c02012105012f35831e621e050102e0150261190501349501042f3493067a065a0600018001012d33c901140a09083029090208021e030108041c590400,395) else (0x3b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f0603083006020705050806052407021404060b070821070201f10711070702081818400a0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f06030835060201e01f060338050301ff0603083005030196019a0e110403020b08050196019a0e1107020803080546019a1f07020902131a050a0201e01f03060833023b080133ef01045b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807011f0908010e0a17011809025b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a0a023d120601d6040d070208010203010f1a05131103319c02ad0718093805021101270b0134c20103135a26030130fc02d30e0a6805023395016118040134c2010333e76d020234f0066703025a1313600400,551)))) else (if page<54 then (if page<52 then (0xc040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b2010328010207121610610500,343) else (if page<53 then (0x34a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010135ba05235f04013a48020135bf0a1029040232ff0523203f050133d9010432ff010431e1057203022e34b7112307070907120e100b010d2320300f050108020e03010804020202020c0301018b33cf050182040201e532fa2b03030d235703022f31f302c50a0702170901460a022f34bd021c0e0c02043709022d35aa020334e57202032f34bd026b04030808080301100206030110040202020204030101e333cf0e7907016907006f2ee50202592ee3018068040001b733d4018c03010180010102123a4a040106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020808650300,423) else (0x32cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b08060202060202040408030130ff02df6a0303338c02df2a4009077107002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07002d35b602013481010133d30101019d32e6020132d00101018801010180010135aa200472040133d010205e04017132a30241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d101f80e081002200f310e0a0134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039066a0800,406))) else (if page<55 then (0x1fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090134a301021211051e1b01230a0134a30e08120f12070721100a0134ff0d12291807050d0f090132a702912a45040234b82a0a390204780700018001010206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc010101800101018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020035e1010101e134d50201358d01022d358b02022d3589018003012f3583018003023585067a06720500,422) else (if page<56 then (0x1c0300807040201c03806012105011b1b02b0150a09060402cb070e0307070208301a0a0103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102e01320180711060202d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6120f1b2808100180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141407a0600,469) else (0x2202af11010f3f060302c9010802bd01081001b01020010e060402d9200107071006035b32af019f1f3a05040198019f0718023806042f8501b301c01721050401cf0108019801a60208019f1802201805045b32af01b707231706041001c0020701a618022804061001b0300804063e010701af290a03070607070907050312170906010606030703021a040803020c0e021e1a070502840e1122040602d7021e0218050211080201e11707050c05025b30e11b018301ce120e020f380a0301e01906053305030f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d10070401b201ae0a090f0819080f0903141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d060502ba100a160a070905080401ae110a042c04010a080316121703070710070809031001d010080a0706032e070a0301a708120906330604029f380705041808050909020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b060302b61e122104045602eb0e01091006040f0707050b030806080205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f00806014101860600,543))))) else (if page<63 then (if page<60 then (if page<58 then (0x1c02007090f0503200b05070305030708013801a81b04050330070301c020020501af18191004041c140c0309040f070302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030802100f07032f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de02100803060401e010090305328101e70205020801020409031b01830401d90e05080403410a0231a701de02100b04033e08025f010b019907070802100f1130090231f3018801b60812080707050804030d0b04110704018801b608021f020f0f080301c0032e03045001af11070917060501b728080a04045001a807210f11010e08030106120f28050401910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807060301f10703042105020804030d09020425080301c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a021b6b180401d90a03060f090502b0150a0908072903150101870b00,522) else (if page<59 then (0x1c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09050301b7093f0315050202bc010838019f09100f05053801ab0d0b04191007030f05230305190f200304190f02061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e120070305308a01c0200804030907080302ca3f070307100106080301d70a1a04040302ca460307110303070301ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e02080301150a0908010629070401c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e19071308050201af1819100f030701870800,516) else (0x1f10707050b050201c807180139050301c901076001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e0604101117030502bf0611020f0811070501e920020602d0090f1108050502fa010602ee010601ff030e0b2a0506100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a050212090130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509130602029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf102907050d01870800,444))) else (if page<61 then (0x18419d40201018419d302011b2e2162019a03120a070a490b0110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202b1070831040402b8081021090e060202bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f12050433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba150901112706020c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070102a71806010e05030708061b07050301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c1428050207080622081117070202d10806123005032d32fb01c038040432a101be2119040401cd01db070305070f211104060e10019f3b06010707080301f1070304101201870700,486) else (if page<62 then (0x1c030080705050201c0300f030401f0080703021c060102ac3f0901070106090802182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af120620110710080201e3028d432ec70830025e019f0f21290c032f850107028f432eac01b301c00505432eac23019001a61a060531f102c61102200504019801a60a0e02080711180903019001a6180220011707031001b01028070907110801321404030a041007011801a83f05040107070504090f0c01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e100706031f1a030201091504080302b81807201f02060302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d07020f29070806030b0101a701073011031c0702318e0d1a0a0e0a0e070201880a00,582) else (0x10100202080840030108023e03011001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b0316070401c103111020040807031e01880b00,402)))) else (if page<66 then (if page<64 then (0x4001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a012101fd020903070e200e240a0102c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac0730030402ba29070908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0102bc1d3807040201e9201803040f060102d9010601e9010601c52018030402fa0e0907050a060102d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a00,469) else (if page<65 then (0x20010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c140c0321090132fa0105300f04031a080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301cf18020601e0070907080302018c080033e10101019d32c6020132b0010101fc020170040160018b0200,388) else (0x1c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b371105011b01a401a10a0203020a03042a0f0c0101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e01091807010a0302040801092612090101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e018d0400,421))) else (if page<67 then (0x2ee050a1008053b0701200103100802020206020204043803010504072003020427080120200202018731fa020301f72eac038a03033010020233ab070920040101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d329709080402071101061805042f8502d307060b1719070802020602020404180301062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f0302043801900700,430) else (if page<68 then (0x2a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c01910400,369) else (0x33ab10100804013501fc020701f10312132018070701400103200206030131d902cd04182024060201bb061f011e0502018b0201c03d0502040602110a02400103200404030101f103120a40050301b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b080101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c10070102b30428070e03010f080102ca0106051c01110a04060c060a0d01241d02010912010901960900,415)))))) else (if page<81 then (if page<75 then (if page<72 then (if page<70 then (0x2aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e41070131d702e0120302349101031808020233d001045b33ce1f030302b70718030333e801045b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805020708060a1805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060132d801e00e0a07052b070101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a013a18020110010202ca0f0622190710070101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a02032020020220180801990400,390) else (if page<71 then (0x1fc03181028050210100201202004030103120a090830060260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070131d84c64019a01140a23080201fe01091b040301fe01180c1d23060101fc03041e1f210601400102040102022002010818020101b90719071906060131e946019a150a07020404032d050c0120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c04021c46019a03120a093802030a0120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae1c02011130019a0700,425) else (0x60e13170a07100701040708012805052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030120200202021e02030102040e0a0702083001019f0a0001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c042910019d0a00,417))) else (if page<73 then (0x3c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020201b907190709050208081001a104001b1b0196019a150a09070301e01f030204083007010309080b03060b040d1c0a0107080603070908180802018b01c31c20030618070104111017030e06020703021c1703020c0802018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603081001a00700,414) else (if page<74 then (0x4001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a704040402041e070202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70930030401b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad70401a50400,364) else (0x33b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e070134e301032d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090102b0010732ab01f8070708122107020201020199070f1220010e0701291001ec030d170409100406090c016f31e04003020838020230100202019d329007090805012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f03020736060240010310020601a90400,429)))) else (if page<78 then (if page<76 then (0x441a940202441a9302020e024003013c010110010302083803011001030220020208182003013001023e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01014e0201fc0104142b0d08013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a171010050202a40a030f2005100701339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e02260201ac0900,372) else (if page<77 then (0x3b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102001b6060042010140010101fc03123804012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c030131e5010201e41202020e0102063a02011008020202060202040438030112102a030112280201019b02121426050110200202021e0202041c02020818200301018731ca020310301003012b0f020140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700,386) else (0x4e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f107050c070722070101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e070301990707080207070220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101fb04111004035b31cf01f906110e0217080201ff0819030c080901b80800060240030101f80304030e310601080103021030030102a4020d062d05012d32ab01f80711050332ab01f80707080210070231d101f80711040402b007070a0e02210701080103022002021010200301020d060a04021d070101ff140e0e12050101ff06020402040e2a0a0501083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a07070220080201f80705130a1f060202b7070a07070217090101b70a00,507))) else (if page<79 then (0x8180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414190501029d010632a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff0405080b0520070101fc031216040201fc030319040301ff0301180c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc020121040201f903031e032001ba0700,421) else (if page<80 then (0x1d00d0502080514070101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc0309092a0501021e0202041c2001c10400,314) else (0x2001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a81003022d34b202032d34b002030808020201e333ce0f030334aa010502b70708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c01c80700,330))))) else (if page<87 then (if page<84 then (if page<82 then (0x101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b1180506040134a90e1101050501349c01022d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e01cd0400,315) else (if page<83 then (0x8081001e1040034f301011c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f850102432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e01d50200,360) else (0x206080301040c04030110020201ed040034e301013381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d029132fa0c04025b34b902033385010334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c1001e10400,304))) else (if page<85 then (0x280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e01ed0400,302) else (if page<86 then (0x1d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be02990200,278) else (0x1ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d802c10200,280)))) else (if page<90 then (if page<88 then (0x18b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af02e10200,278) else (if page<89 then (0x7901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f03810200,274) else (0x4e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e03a70200,223))) else (if page<91 then (0x2701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015103cf0200,216) else (if page<92 then (0x2b36a102002b35f702002b35f502005901012b35c9020001e101012d01b602015901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c03f90200,265) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a30200,42)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5897 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5897, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5897,0xff07e83ac1aa0b1,62,0x4c90a781b4828e09d4934c268623d499f88e9167c51780cd0ca81956004890916d01bd85984b1596ca2d9e4e4ca3e900029e453d098f8d392bd25c20b7a0d7126484e709e00cb219b04c5c990132619da342468e8db1264a5bd4b7814fb29e65c04b7e16f62de44af89c612e325f83560b751327⟩,
⟨3357,0x7f83f41d60b1,40,0x16b60668a2200122d9c37a4b151628263c51bcb848ced1a3a4000a7894f42e105bd06b893241b624c94b7a96f029f653ccb8096fc2dec5bc89e00cb2257c4c9c9c612e325f8336098b9320⟩,
⟨3037,0x3f41d60b1,49,0x162b24245b3c6541442288850dc5ad8b7319da20f45d008391af020d46ed0d1d264c2f7499013c029e253d0448931f262e34e46590cd82bb85c20b7a0d71264836c499296f52de053eca7997012df85bd8b7912be264e4e3097192fc⟩,
⟨3357,0x37560fc04001c40ca05b,10,0x63005a10b4815cc5230a672bec5c2067f8dd6⟩,
⟨4626,0x3ac162065,51,0x25d047a8be811d2061c59f017f0332004cb6f84fb0ab034745d10ba8109a20e067f900029e83360b7194f71122452869c95dc2bd25c206bb8d71264836746eb0bdd2de836c499296f52de053eca7997012df85bd8b7912be264e4e3097192fc⟩,
⟨4894,0xcbb03ac16206c,50,0x22283d611d2291885508f5132c1cfc4c981421a301bdc426883d29e8224498b8d392ace5770b840d771bac2f74b7a0d71264836c499296f52de053eca79970119c84848b7e16f62de43560a6b96f3257c4c9c9c612e325f8004cb6f9000⟩,
⟨2979,0x13303ac162018,58,0x36f81420e0c0f583de8445135c2e8c26f8ba2230615cc59f0cb829e853e466c0891262e34e4ab397081aee36c499296f52de053eca79970119c848486ac14d72de6004cb6f900016ea1f9098f04fb22945b8ca7b8d712df85bd8b7913241bac2f74b7a12be264e4e3097192fc⟩,
⟨4426,0x5e010007903a01a00ce037,3,0x26484a488f5⟩,
⟨2979,0x1d60b1,51,0x11141eb0845215426b862d873f0b2a156028e11830ae62e8c65c08e9229433909090d9d1aee37585ee8db1264a35c4b8095e92df85c20b7b16f32de85bc895f1327264834e498b88911ab04b8c97e138c29ae53cca7a14f719b05bd4b7814fb⟩,
⟨3037,0x19d012585001f00eb06002000e2019,7,0x198c28b0a430ab03170a7d055e⟩,
⟨3385,0x1bd712583ac18008003e81e40e2019,12,0xb3a156052012be17ba4b8c97e138c1b7415ccac095f6⟩,
⟨4626,0x19d1cbb09981fe0f80758304122080038812006c019,23,0x28cc70f83d318b442809e0934c15de156065908e1257c4b8c97e138c17462a6465c0cd81bda5b7c8000448⟩,
⟨4626,0xcbb09981fe0eb0608244100079038816406c019,28,0x1c3e0f4c5198aee26984f04b7b08e20a9015302ac10a118b852a090904482dea5bc0a7d8ba31b7414dc54c8cb819b037b4b6f9000⟩,
⟨4887,0x4cc17007c03ac10007103701a0032011,17,0x9ae0860165462e055829ea10b841f844525c64bf09c614f40ae6460c65c0cd8⟩,
⟨4894,0x65dc4960f807582000e2019,6,0x2ac12c218b64b8c97e14f7⟩,
⟨3385,0xdebeeac4cc0eb04001f40f2071034019c06c019,17,0x3d624244c7898b8d391bb4346068e099212fc14a06dd0cb819b03674aee15e9⟩,
⟨4626,0x3c019a08003ac1c20de06c034018209b,5,0x1198195232749c60cd8⟩,
⟨4895,0xd37e5d84cc0eb06c82400d0018,9,0xaef160a13c062194f719703360b7b16f2⟩,
⟨4896,0xff07b03ac1c20de06c034018209b,9,0x12122d3c58acb6a16d529664f04a7914f4⟩,
⟨4896,0x375797613305c01d609004001f40f207703881a00ce018,31,0x27384d10a4026404c7ca29943716b6512865916f2167c53d45ba842e10da2f0841f8dda1a3034706d212e325f84e308c1844507ac32e066c14f4⟩,
⟨2114,0x36fdb23d2003ac10007d03881a00a0011,5,0x842085c4b8c97e0dd8⟩,
⟨4900,0x6eac4cc17007e03ac100071034019c0a0030,7,0x2e8859f0bb0106620fca7a0cd8⟩,
⟨4901,0x17c07582000fa07403881bc0ce03c01880b805801b,11,0x57bc17689a90b32276468b88821ab053d017b059a⟩,
⟨4902,0x19d005481c4080018,3,0x13f450716e2⟩,
⟨4896,0x1bd7d91e5d84cc0eb04802000fa07903881a00ce018,58,0x5fe84dd180031342c2058c0b2c27304d70430264c3cd4a250b5b167c2dd45e11325080e10689920aef161a5bd865916f229ea21082cd077a132c26506138993264011140628ded00260f58b6f938c200053d0a7b8573230632e066c0d841a3653cc6ec0d9d2bb857a4afb1702⟩,
⟨4901,0x6eaf2ee2660b803f01d608003881a00ce011,12,0x264810c022294f42dc45b804d709cd29ee32e066c138c⟩,
⟨2077,0x1babcbb89981d60d0066832413208704001f40f207103400e4060010,38,0x64496202d3e5a10b39144a1c643b601ec8b3e0e7e28fc40e877a132c26509c614f329e453d0a188ba323063674b7116e019643258b7b16f225844b8c97e14a729ee32e066c0e6e⟩,
⟨2077,0xdebeeaf2ee26607582dc13208704001f40f2071034019c060005,45,0xe3b22201cfc79b14890284376860b06f81a3836904ba0992103a39b85778bdc15fc2f7899214f417463674ab395e92dc45b806268c5b1964453064b16f62de44b0897192fc294e53dc65c0cd8264a57706ec0ecf⟩,
⟨2077,0xdebec8c4cc0eb04802000fa07903881a00ce036,65,0xe41230852d4a0011e926983e18b1416bd2d4a5a7cb3916671e063bb477188c31c763c707190e6d07b21cfc51f876c10da20746f6801307aa4c9464b114c2dec238465916f2135c5b8896109cd294e13ecb70132025c64bf09c6100029ae5384a7996e12dc653dc5d18d7b1b74460c65c0cd81bb0577069c9702⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨4896,0x33a397713303e01d60b704881c4062018,38,0xa000f861c403bb478e0ee31bc43e9839f96a50ed83f084d70c96212045304e694a709f64000a6b94e129e65b8ca7b8ba31af65bd8b7910c819644af89c612e325f832e066c14f4⟩,
⟨4901,0x1ac907c03c01d60e106803201820b7054826c13209104381a0092040,21,0xeed19363e1858c9400145a5978b52969f1c5c3b8c74c94d729c253cc66c0ba3251c39a078e10a0⟩,
⟨4901,0x1bd7ce889981d60c805b82a412208704001f40f2071034019c030005,28,0x15a4309c0c50b1009de4c945200afe0b382bbca7b8d7b1b7415cc8c195932bd25bd8b7910c819644af89c612e325f832e066c14f4⟩,
⟨4903,0x1bd7dd5e7444cc0eb06482a413009104001e40e206803380d8062018,58,0x75d8c0d1c302fa027c09ea1a2e47a45028c271bb428b045c93c1249228447be8a402cde5990b2308721c40387c4d70c4d075a137c27784fa29e82e8c6bd8573230657a4afe844819645bd8b79128e1cd03c706f696df264023846dd100009e032e066c12be27184b8c97e14f7⟩,
⟨4901,0x37afb23ce889981d60a904001f40f2071034019c06c031,32,0x19363880b4f8ee31d32424099384f0264a39a0a7b8ba32306432065912be27184b8c97e0cb819b053d00098ded2dbe4c80470881d1a725c086dd1000⟩,
⟨4901,0x1bd7d91e7444cc0eb04001f40f2071034019c06c031,26,0x2c8456050426b84c9076c0ef404d439f932500265b7c99008e1271840006dd0573197033606ce95672bd234e4b81081d⟩,
⟨4903,0x1a6fce809981d60b80500264110010,17,0xe35192c0f40b7b0cb22de453cca7a0ba3295032e066c0ded2dbe5b80b711000⟩,
⟨5369,0x34dc24b07582a00e2031,3,0x1db43a094f5⟩,
⟨5897,0x67404cc0eb054028013208803880d8062010,15,0x1d904d1070e11bc45308a7932729f24b8c97e09ae139c32e066c138c⟩,
⟨4901,0xdebec8c4cc0eb04001f40f2071034019c06c031,23,0x53d4993887122924c98b848e671bda4244b6f84fd2dc05b8899292e325f8400065c0cd81a725c08224081d⟩,
⟨5897,0x19d013306401d60a004882200e2051,16,0x15dc2f707108e2229f62e8c5ef0afe19703360a7a0ded2dbe5b80b711000⟩,
⟨2687,0x33a026607582440fa079038814406c018,39,0x268853f88de11ba49f08a6114909e238d4b8496a52ce43a707338ded21225b7c56d84fd2dc0273862e14a82dc44b8c97e138c2000535ca7094f3174635ec6dd0bde15fc32e066c14f4⟩,
⟨5898,0x26607583841b00d006482dc132091,15,0x3880b110c9b1dea5a7c6f10fc21f4e453084810001746460c65c0cd8⟩,
⟨2077,0x6f5f64626607582000fa07903881a00ce036,64,0x109c3cd49a681cf11a823547430ed109f0386092492461efa4a3878e127c1cbe5a88b3796462ca4388000a8ded00260f4cb6f83ad09f413ecb8504f017b85bd85778cb22de4238495f0a7f15fc2f7899213250890207469c970225c64bf09c6100029ae5384a7a16e329ee2e8c6bd8dba197033606ec15dc⟩,
⟨2126,0x34802660b803ac10007d03881a00ce011,16,0x2e0854284221324085c111497192fc29e653d0b7a96f029f632e066c0dd8⟩,
⟨2077,0x37ae26607582000fa07903881a00ce036,36,0x7a038d473383d6109c45c48a2114c09fa156c6260e0318b852a0b7108e229ea4b08a7c16f22dec32ccb7e081d2bd2577097192fc29e653d0b7a96f029f62e8c65c0cd8⟩,
⟨2687,0x6d43591a6e12586442e00eb070830416e091044021c10007d03881b80d0050,21,0x118423d22d5050b8f1c16ea53e45e1084427182e8c8c194f52950428ca7c16262c2a59e8b0b0a99⟩,
⟨3385,0x36442660c883ac1b40d8064830416e0a0048822010e07f03c81c40ce058,34,0x7208c79230827ac8f48a05142e3c7093e0e272718535ca7094f4174635ec6dd118319665bd4b7814fb2c4c5854b3196162cde5a88b0b969d2c302a6465c0cd8⟩,
⟨2687,0xdeb09982e00eb05b822010007d03c81c40d0067,58,0xa080d3915dc2bf853f8d171bb24f04514934315322f74ac015e80aa4156c27e8e342cc05888b1316192c2e5858b0a90a307a00f58427138c29e85be85d18dba29ea32ccb82150a29e65bd4b7814fb2dc4380c96112e325f85bd8b7e0c4c18b85c08a5414f82de85c2065c0cd8⟩,
⟨2687,0x6f584cc0eb05b822010007d03c81c40d0067,49,0x63e13bc26581fe8a99264c1d0005f842e07a038d48b89144229813f42ad95802bca558caed95d814fe53d05d194f519665c10a8514f32dea5bc0a7d96e21c06313062e1702295053e000996df25845bd0b8412e31970336097e1000⟩,
⟨2126,0x6d435e9a40ce809981d608003e81e40e20680338044010005,23,0x4c981fe8740007e156c05f95312bca558caed15d8109c10b8222844825c64bf0a7a16f52de053ec65c0cd8⟩,
⟨2077,0x26607582000fa07903881a00ce036,40,0x2c02bf858794f915dc39a01e983d6109c0b5053f801318985bd870196df18b852a0b8216fc11c453d496114f82a145c08b7a1708103a4b8c97e100029e653d0b7a96f029f636e865c0cd8⟩,
⟨2126,0x69bb3a024b075824411208003c81c40d0067,32,0xab65798626156404ee018c09a85280e8253e427e8e681cce5bd4b7814fb1af636e817b05731b08346ca7994a818b8004c6f696df2dc05b8880002d4⟩,
⟨427,0x1a40ce809981d608003e01e40e206801b00a4022008,32,0xf00ba010d0033072420fc4d415d82bd4558cab081ab017c04d46ac02f60ae631704e7001500265b7cb7016e22000111465c0cd829e810b897192fc⟩,
⟨2687,0x69bb3a0266075822410007903881a00ce036,26,0x82803a0ab214a035304fd1ce039b43a001ab07ac2138a7a94fb1af6207462e0cb819b0004c6f696df2dc05b8880002d4⟩,
⟨2687,0x33a0266075822410007903881a00ce036,19,0x2c345828aef1cdc399c27e96f60ab05bc853f8dba18b832e066c0ded2dbe5b80b711000⟩,
⟨3385,0xd64e7404cc0eb04801e40d0049,7,0x2c345828c5c19703360b7016e2⟩,
⟨4901,0x4a00f207103400a4022005,2,0x20800be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨5899,0xdd5e9084cc0fd07582a0100071034019c050011,16,0xe101f783fb0b40101020f441f840725c64bf0aee1708088a32e066c14f4⟩,
⟨5899,0x69bf3a0266075824010007903881a00ce036,38,0xda0387107e0220327086d07fa2a64507170b264a11141eb14f40ae626b84e7138c002a004cb6f96e02000375840e84fd0ab0317065c0cd81b745b88a9995672b025770b8416f4⟩,
⟨5899,0x34df9d013303ac10007903881a00ce036,35,0x52b89ca939a2d9e4df89bc8e9c264e4320224170b2288325827e8dd62dec156065916f42de453c4a7a0ba31b742074a540c5c197033606f696df2dc05b888000a7f⟩,
⟨5900,0xce809981d60e105c0264110010,16,0x22d238d4b0a83d029e653d05d194a8197033606f696df2dc05b8880003da⟩,
⟨5901,0x6f5f3a0266075836413208003c81c40d0067,18,0x569018a15fc309c56d8c4329e852a062e0cb819b0004cb6f96e02dc44000ac995e9⟩,
⟨5897,0x1bd7ce809981d60b704c824411008003c81c40d0067,33,0xad2184e06285830aee1c425c2471a970d2dec32d0b86114c07b453cca7a16f52de053ec5d194a818b832e066c00131bda5b7cb7016e220001120ac995e9⟩,
⟨5897,0x1babce809981d60b7048822010007c03c81c40d0067,31,0x597cb0c120807a0311485093430ab62f7427e97092bd256046eb170829e85bd4b7814fb174636e8a540c5c197033606f696df2dc05b888000448⟩,
⟨5897,0xce809981d60b7048822010007c03c81c40d0067,40,0x27802f7479e95801baa57a0af4855b09fa38d0b1116cb2c4c585cb0b161507a0428c8640c4c19665c08b84844829e85be8b7a96f029f62e8c6dd14a818b832e066c0ded2dbe5b80b711000⟩,
⟨5901,0x67404cc24b07d026012007903901c4060005,14,0x66153c0a8e54bca96803100ac14a035304fd18b80f58b7016e2⟩,
⟨5902,0xd2067404cc110075826412008003c81c40d0020,23,0x19204cb0a0e2b001d00aed82b8072400fc04400132dbe40002228cb819b053d021703d62dc05b8897192fc⟩,
⟨427,0xd2067404cc0eb04001f00f207103400d8052011,7,0x6ac02b80132dbe5b80b711000⟩,
⟨427,0x19d013303ac10007903881a00ce036,29,0x157f2a621920b87099607fa28383a001ab2e1a10b81eb170911c453d4b858a7f00265b7cb7016e225c64bf080014f41970336068d881d⟩,
⟨2687,0x4cc0eb04001e40e2068033814006c030,35,0x5a7865716ce28845110a299437286a310ca620ba01744309c6ed0bb01a3020e441f94f129e832e0b790cb219b0375840e95dc2bd25c20b7a12be03564e3097192fc⟩,
⟨4895,0x34df97613304001d60da06082dc15209904801a0080018,15,0x285871b8e6d263e3c706f696df27184000a798ba3228232c866c128e⟩,
⟨4895,0x26607582000f2071034019c06c011,35,0x1cfc98f8410139a13702ac05840b2a16304e613c0135c2900218086d14fe111422414f429ee36e82b99183197023846590cd81bac5bd095f01ab27184b8c97e081d⟩,
⟨5897,0x67444960fd07c03ac16e09004001c4062010,30,0x77312080e7e32581ec876c268613ec4d70a3f1bda4c784e694a710da0f541eb10002dc25b8ca7b8ba319643360b7b16f2257c4e3097192fc⟩,
⟨4896,0x33a397713303e01d60b704882000e2031,4,0x26404c7865c0cd8⟩,
⟨5899,0x7e83ac1c20b70548264122087,7,0x5b3c7710ee4212053c4a7a0ba3⟩,
⟨5903,0x33a226608003f41f00eb05b82a412208703880c4030010,20,0x1422290043909ae075a137c27d170b29ee2e8c6bd8573230632e065912be27184b8c97e0cd8⟩,
⟨5903,0x19d113304001fa0f807582dc12208703880c4030010,28,0x1c6e399c64b12082686137c4e389cc148026b83b2076c0e7e5c3ca7994f7174615cc8c18cb819643360b7b16f2257c4e3097192fc⟩,
⟨5903,0x67444cc10007e83e01d60b704001c4062010,30,0x5088a400e7e21c83b609ae0b6416542c785ec18b41560b8794f7174635ec2b9918319644af89c612e325f837b4b6f93202e1232e066c1000⟩,
⟨4896,0x26607582000f2071034019c06c031,48,0x9be14f4b8585a312e6309c4d7073f1a2e34704390764132c376852014c427805c3c6f696df26405c2480014f72dea5bc0a7d8dba0ae6460c65c08e119643360b7b16f21bac2074af495fd2e105bd095f01ab27184b8c97e131f⟩,
⟨5903,0x9981fa0eb070834019a0c905c02a414c098048821c030010,21,0xea82c3413e0b678e18272a49249280f7d2c8c38801d684fa29e253d0a7b8ba319703360a210fab⟩,
⟨4175,0x1a6f13303f41f00eb05b82a412208704001c40a2010,34,0x72d104f2cde3cd47448e2017b616c8656858f0b4817b062d05582e1e5c2c78e14f7174615cc8c196f617bc51085ee16f219644a387d58aef15fc32e066c14f4⟩,
⟨5904,0xd64e5dc4cc0f807583841a00c905b8244100071,9,0x170a09f632b498f14a72dc653dc65c0cd8⟩,
⟨2131,0xce889981fa0f807582dc1220800388144060010,35,0x49f072f96a22cde38801d684fa2e141470429873f209e37b41e996df2e204000a6b94e129ee2e8c6bd8cb22dec5bc85ef0aef15fc32e066c14f4257c4e3097192fc⟩,
⟨4175,0x35edac90bc04a01b80cd06482e013209604382000f206803380c0052005,8,0x1d8e2ff46d1097313241be03bd0142⟩,
⟨427,0x13303ac10007903881a00ce036,54,0x8d6113c226e3b88b678e3b0e7e413c7370ecf229813ec6268cad1bda004c98f0c5b294e0f541eb085328842bbc5ee0afe14fe4c8098f95e92ace3758b8416f619645bd0b7908e1257c06ac40e92e325f84e3080014f129e85b84b7194f7174636e865c0cd8⟩,
⟨2077,0xd4e83f41d60dc06c035419a0c904c821c0e2051,13,0xba016c03cd45ab0f942cf859c09e9115529e250c45ef0e6e⟩,
⟨2077,0xd4e89981fa0eb06e036819209904381c40a8051,23,0x36ec1eb0f6a0b48316c1e70c4d1da02ff4a37881d1cdc4e30a7b8ba30ae63258b7b044517b832e066c14f4⟩,
⟨2077,0x34de26607e83ac1c20da04c81c40a8051,20,0x189a2ff462d91552dbe37a86f6881d28842bbc5ee0afe200053d0a7b8cb8192c5bd8b790cd8⟩,
⟨2131,0x359397712585c026c0eb05b02000ec071034019c0b205402800e006e032,16,0xfaa2f0841f87bd0dee1ba025004d517d026b8b710c5b139a5b809c614f7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2687,0x1a6f13303ac1c209904402000ec071034019c0a003801b80c8030016,29,0x1327084c45248a213260e101ef43fb07d5135c2f0841f85940dee1ba037084a809404b8c97e138c0ae632e066c09692ae85770b8416f4⟩,
⟨2687,0x34de266075838419209904001d80e206803381640a805001c00dc064018,27,0x54e40dd15b20b1e13a85f404d514fe39b85950573230637b400a80132dbe214caee15742e105bd0b7b16f212d232e066c1000⟩,
⟨4175,0x92c1fa0eb070836015209904381c40b6031,15,0x48207730a40079c21c821814f7174631704d70595230615cc9c61149⟩,
⟨2077,0xd3789981d60e106d026410007903881a00ce018,45,0xb40106420fc82789ae0e7e165462e0b0d02a62bbc53f8ded00265b7c429881d115825cc8a509852bd25770aba1567192c5bf04c997082dec5bd0b790d58271840002b99183197033606c30d1b12d223d44a481ab⟩,
⟨2131,0xd3709981d60e1054826410007903881a006e030,20,0x2afe54c431c970e07fa1120b860a0f1cda4524a7c14f51bda5b7c96112e31970336097e1000⟩,
⟨4895,0xd3709981d60e104c82000f2071034019c0b2030,36,0x9aa12805f388ac12e64528af3156e2ac855840a006ab0dc204d43a088532dea5bc0a7d8dba1b0c346c4b488f5129206ac62e14f800265b7c96112e31970336097e1000⟩,
⟨4896,0x34dc24b07582640e2031,7,0x283c43894f925c64bf0a7c14f5⟩,
⟨2131,0x34dc266075838413208003c81c40d0067,18,0xab206ab2bcc04d449d8741263e214c99000132dbe4b0897192fc200032e066c01ab⟩,
⟨2077,0x4cc0eb070826410007903881a00ce018,40,0x2d3e329c74e109007ac111453f88ac281237b44b9914a15de310cb6f95e9162025d48d394a7294231684c997082dec2074b7a16f210a64000a7a14f7174636e88c18cb819b023d44a481ab⟩,
⟨2131,0x4cc0fd07a03ac1c20d806a83341920a90530260030010,21,0x10f421b65c3c9e9140929e851f471003d61ce037b4b6f84fb2dc640005d183ad09f432e066c14f7⟩,
⟨2687,0x6a744cc24b0b803e819808003881b80d002d,4,0xfbc2f085ad8bdc⟩,
⟨2077,0x266075838410007903881a00ce018,54,0x41f8430088a214c53f87bd0e7e1bdc37406e10df8128026a8bfd17d03688456097322942bbcaf495dc2ae82c4062189932e105bd84bc96f42de44af862696e2135c13bc27d04fd09be207497192fc271853d0a7b8dba0ae6460c65c0cd812d223d44a481ab⟩,
⟨2131,0x1babd2167444cc0fd07c03ac100071034019c032011,10,0x5a00832262e10c022294f419703360aee1708⟩,
⟨2687,0xdd5ea741d60e1064828012208804381c40de067,8,0x1716514c5d00dda1760345ca188ba3⟩,
⟨4887,0x12587001fa0e106082c01520a0,2,0x9499208⟩,
⟨2131,0x1a6f13303ac1c208003c81c40d0067,69,0xbdb1d0a20fc74308720c0429002e59317237853106ed05a314fe49f072f96a22cde387c71005b207a60f58429940915de310c29d8985135c57f4af495dc2df816542c785a40bd8317062d09932e105bd82ac16f42de435609c614d729c253d0a7b8ba31af615cc8c18d861a3623d44a481ab1bda5b7c98f081d197033606dd1000⟩,
⟨2687,0x1bab13303ac1c208003c81c40d0067,48,0x230846588de0a3324245024b4f16612c562bb8b6716cf2dec4e686d1054c18864e709e0121a153214ec8a5093b17ba57a4ac089932e104e30a7894f42dea5bc0a7d8ba31b74460c47a894903562074a540c5c29f0214c65c0cd8⟩,
⟨4895,0x6c884cc19107583841be0da06483041520a004f8244110087,19,0x3a807911435142e51b8a25119623ee47cc9c614f42dea5bc0a7d8ba323062a6465c0cd8⟩,
⟨4895,0xd9166884cc1910be03ac1c20da06483041520a004e024411008704001f40e8071,34,0x59f144a16ea32244ea8e5918e2329c98f85e22308172c9c614f329e450c48c190c8197053d0b13167f2c2a598cb0b166f2c2e5a74b0c0cac2dea5bc0a7d8cd8⟩,
⟨4895,0x6f5b6459a213306442f80eb07083681920c105b028012208804382000f2071,39,0x476051d91b823864c7c6ce92931baa49f09e093c01c4e484065612fc2718535ca7096fa2dea5bc0a7d8ba31af636e886414f4153232e066c161a2c4c5958b0a966f2d44585cb301619⟩,
⟨2077,0x13303ac1c208003c81c40d0067,58,0x5f3818215840a780c502a815fc2bb898f83d0214621385ee83d62b005640af880cc2bd05798af215e90aa4156cb7b0c4c2df85c0853f852618b852a0b7114f810a637b400996df263c157840e900029ae5384a7994f42dea5bc0a7d8ba31b740bd82b98cb819b025a447a81ab⟩,
⟨427,0x9981d608003c81c40d0067,67,0x3aa071a83d60c080f102228bde0c282a6441f8a0f22921bdc3a084a809401d5026a8e6e26402fc84560aee09fa25cc8a50ded160c152062295e92bb85604aba16df18b852a0b710c432e105bd896114f8130a5c0865a0cb2196620744a488f512d206ac6c30d1b1ab04b8c97e100029e653d0b7a96f029f62e8c65c0cd8⟩,
⟨2077,0x4cc0eb070032414008003c81c40d0041,46,0xb110f6a1c403b401eb0c1507fa294c3240996174634240d594f52b0257a4b841702264039b86f696df25844b8c97e100015b62ca827e855c188a52a0a5f14d71ab0538465996f52de053ecb710c5c29f032c865c0cd8⟩,
⟨2077,0x26607583801920a004001e40e2068,44,0x7ac388405f04f10e82290c993081d271853d0a7d0ba32ace5c20b810013264039b86f696df25844b8c97e100015b62ca827e855c188a52a0a5f14d71ab0538465996f52de053ecb710c5c29f032c865c0cd8⟩,
⟨2131,0x13303ac1c00a104001e40e2068,25,0x170e21221aa0a7a95332e105c0827e855c188a3170a540cb8297c535c6ac14e119665bd4b7814fb2dc453e06590cd8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2077,0x9981d60e004001e40e2068,45,0xbb2107e064457f0aee103a214c5d11320167c13f40cd055c00263114aee16df18b852a0b7117082dec53d496114f819d83424b810cb4196432cca5f0d5825c64bf080014d729c253d0b7a96f029f632e066c01ab⟩,
⟨411,0x3647a4013303ac0f207203881bc0da005,13,0xb3e1744066c5d90d5825c64bf0a6b94f419b036186c214f3⟩,
⟨411,0x6f5f4dda40ce809981d608003c81d00e40710340124060018,25,0x741264c0b9452b8b0c033620f441f95e92bb85bd4b7814fb05ec15cc62e00132dbe5b80b71100015fc32e066c14f4⟩,
⟨741,0x1a40075833c0e807103781a00ca058028013c092005,12,0xd6a1f80ac707cd03141fd4565880625c64bf009d8183⟩,
⟨411,0x34dda40ce809981d608003c81d00e40710340124060018,45,0x13260e10056052b87e02b1e579435a95d82bae20fc172944a17442cf80980183027633acb820b0f2a145c200cd92e329ae5384a7996f82dea5bc0a7d8dba0356317000996df2dc05b8880016ec15fc32e066c14f4⟩,
⟨741,0x1af4d3769033a0266075832010007903881a0060018,33,0xace0314309cac695e619b8337c5860be71a063424605819b15fc2bb86c316f61b225bec6ac14f42dea5bc0a7d81ab18b832e066c00132dbe5b80b711000⟩,
⟨2131,0x69bb3a00eb03c81c4072018,4,0xe824c983bd0996⟩,
⟨411,0xd3769033a0266075832014009904001e40e2068,54,0xa210dd619261af0a278f3a1da02ac8a1b8c1617d05128b7b0b5b167c36905770adb033404ec4c909741306066c6760d091b0c264442995e92e105c0862602e526403560a6b94e129e853ec0d5881d189a3170a540cb819b0004c6f696df2dc05b88800055e⟩,
⟨741,0x69bf3a0266075832014009904001e40e2068,25,0x99f264e399c4bc80d22b2634e458681832e105bd85778ced2de85bc80d58c5c197033600098ded2dbe5b80b711000⟩,
⟨411,0x33a0266075832014009904001e40e2068,5,0x19b29ea0b9465c0cd8⟩,
⟨741,0x6b241f00eb04001c40b4019,5,0x5430a985bd4b7814fb⟩,
⟨1347,0x100079032816009203800a0030010005,5,0x15e8003825c00c1813b⟩,
⟨411,0x19d013303ac1900a004001e40e2068,47,0x2ad426a0983053c0628af495932e105428b820ceb0a860d5007502a80a6e2bf857716f605ca038c2ac852809fa066c00996df2dc03170b710d582000535ca7094f329e85be0b7a96f029f635ec6dd02f60ae632e066c01ab⟩,
⟨2575,0x67444cc0eb050026010007903881a00b0049,39,0x4f006eb0a11032437b40098b052dbe238427d04fb0e7e23d4294077a148025c052b90002dc653dc5d18d7b1b7432e066c081d2dec5bc86818ced035657a4b8416f4257c4e3097192fc⟩,
⟨2575,0x33a2266075828013008003c81c40d0049,14,0x27785371620283ca7b8dba19703360b7b16f2257c4e3097192fc⟩,
⟨401,0x33a2266075826410007903881a00b2049,42,0x39f904f0ed820fc40307bd17441f8059f0191033437b400989ae2dbe165462d8d1d1620310c80014f71b7415cc8c1881d2dec5bc86818ced03562bf865c0cd829e85770b8416f4257c4e3097192fc⟩,
⟨2577,0xdd5ea772900f6075838416e0a905002640f20710340194092036,17,0x14442d9e2c646eb0b5b1dc8230c0c9019a1bda004c80014f129e82e8cb7b1708⟩,
⟨411,0x13303ac1900a004001e40e2068,46,0x21803d505243e9816a0de2118626b864b09cd294e5b7c50888e10e7e369047a877a133e309c4b80191141e57a457f17082dec2bbc67696f42de44af80cd8d5825c64bf09c614f42dc25b8ca7b8ba3197033600d5881d⟩,
⟨401,0x33a2266075828413208003c81c40d0049,15,0x290052b9141032220746818ced035657a4b8416f4257c4e3097192fc⟩,
⟨2575,0xce889981d60e1050826010007903401940b0049,21,0xb0509f642802940a4012e0295cb7194f719703360b7b16f21a0657a4b8416f4257c4e3097192fc⟩,
⟨401,0xce889981d60c804001e40e2068,20,0x9de14dc5880a0f03225bd85778ced2de44af897192fc271853dc6dd0cb819b006ac40e819b⟩,
⟨401,0x9981d60c804001e40e2068,22,0x8280cc0026156429403d62dbe13f4b70114421463170b7101910d50066c80014fb1af632e066c081d⟩,
⟨411,0x19d013303e01d60e105082000e2019,20,0x2a6000c4abf0056085e2f741eb121a21461aa0a7a00132dbe5b80b7110000ab0317065c0cd8⟩,
⟨2575,0xd2067404cc0eb04c02400f2071,23,0x5c206c995332e1a00c4217005607ac1a9897192fc29e85bd4b7814fb1970336000996df2dc0400027e96e2⟩,
⟨2577,0xdd503ac1b408003c81a00cc05a0100064028008,19,0x579c4c1953e1a06091067585522e083130a85170229ae5384a7996f82dea5bc0a7d8528⟩,
⟨2687,0x1ac8ce8099843a1e00e403ac1c20d8064828011004c,22,0x644944a16b42cf89c614f329e450c4b7814fb23065024a7a14a8197033606f696df2dc05b88800167f⟩,
⟨2841,0x8003c81c40d006502d0134032005,11,0x260c2a395e60d681adc0c30b730276340c6810528⟩,
⟨411,0xce809981d609804001e40e2068,60,0xaa425dc6260cec1b0c4f049e0099117ba57a4ac097082a145c106758b1914fe4840b4e94102c4c5868b0c16162c2a59bc7108e201cd2283c0cd94f505ca156029404fd29ae5384a7996f82dea5bc0a7d8ba31b7406aca048191103a53d0a540c5c197033600098ded2dbe5b80b711000⟩,
⟨2841,0x6c8b3a02660e403e01e00eb0708324132091,26,0x8a4927c2d4a5c307138e9c0890535ca7096f52de053ec5d1940929e852a065c0cd8228845807370ded2dbe5b80b711000⟩,
⟨4175,0x19d013303ac12008003c81c40d0064,31,0x28383a083fd264a5c381eb00132dbe5b80b711000033653d46738d5819703360a9995672e105428b820ceb0356535cb7c14e129e65bd4b7814fb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨4175,0xce809981d608003c81c40d0064,41,0x167216323a708278cec1b0c2644af497082a14214cb820ce719d63560a6b94e129e65be0b7a96f029f62e8c6bd8dba0356502465c0cd829e837b4b6f96e02dc440002af114422c0066c40e8191⟩,
⟨4895,0x33a024b0e483e01e00eb0708340192099,36,0x29684ee46538ca823984708a340ed023084de47b50edc1c705b60b4e96cb1c5258acb1296702cdc59b4b39138c29e633608c194a8228845807370ded2dbe5b80b711000⟩,
⟨5901,0x2310e403e01e00eb07083681a00c9050026c132087,31,0x408c80693d2239851a0b50127c1f283e6876a8ed0230843d09bc8f6a1db838c87148e9c2c1c58c4b15962525c64e30a6b94e129e62e8c8b00e6e⟩,
⟨5902,0x4cc2300e403ac1d00e106d0324132087,15,0x4f48a3694351e6c51287998f9a1e1853cca048cb819b053d08b00e6e⟩,
⟨304,0x67404cc0eb04001e40e2068,53,0x14c4106a1944b8116fc174429fc59f121002605898222962007fa109854c970c1c644c988a4927c2e1c5a94b4f970d263e04ec8278e6e22c045102af019b1bda004cb6f96e029505b8880014d729c253cc5d18d7b1b74460ca048191103a32e066c14f4⟩,
⟨411,0x6b243c01c807083701b00d006783341920a004d822010e060,3,0x39686538c9b⟩,
⟨411,0x3757a9d13307201d60e1064828013208703c81c40d0065,35,0x49f071996a22c925894b4e169f033651086eb06bc15763e5079a8e5b28942d6c59f019a027639b800914d729c22e8c6bd8dba2306502465c0cd829e85bd8b841160⟩,
⟨4175,0x1ac912587202f00f007583601a00c9050026411008604001e40e8068,23,0x449c7cd0c1624f825d08a4899f1ed43788a6b94e11b745a906f596201bce313462d94a72dbe37b480014f7⟩,
⟨411,0x2660e403ac14009904001e40e2068,40,0x4ee1040362077a07aa1cfc7d38fb205a8413c6f6819b20005b84b7194f71af636e8a048cb819b053d0b798d0319da06acb7e16f62de457a4b8416f4257c04c09c612e325f8458040e8191⟩,
⟨411,0x13307201d609904001e40e2068,36,0x7201ef44d70088088a004c3ec89b307ac5b7c327064c10da46b0520113c226e42408a086a803364000a7a14f71970336040e95332b025c20b7a12be02604e3097192fc⟩,
⟨4175,0x1a6f07c03ac13609804001c407601b,4,0xab0137c2ca94f7⟩,
⟨5903,0x34de24b07c03ac1c20a104c02000e2010,10,0x2d9058f0bd80f582ac131e075a53dc2b99183⟩,
⟨5904,0x1a42ce889981d608003881a00ca011,20,0x100c1ef45d107e0167c20f441f883208601114a7a0cb819b05770b8416f4257c4e3097192fc⟩,
⟨5905,0x34859d107582000e2068032814009e030,12,0xf7a1f80403083d107e5770b8416f4257c4e3097192fc⟩,
⟨5906,0x65dc4960f80758260100071,4,0x9f64c78b7194f7⟩,
⟨411,0x9983900eb04001e40e2068,48,0x1cb432b48d390582cfe585479a8e891c4851285ad8b3e0334004c6f683d307ac5b7cb89170f2e2026b8827819b200053c8a188ba31b7415cc8c194090322207465c0cd829e833b40d596f62de45c20b7a12be02604e3097192fc⟩,
⟨5903,0x1a6f12586401f00eb070833c19209804382000e2010,7,0x38901e983d62e1e5c488000ba3⟩,
⟨5903,0x9981d608003c81c40d0010,48,0x182c25d0768099f1ed43134714913418b6529c1eb0e6e1d3a4580b8794f7174636e88c18cb8103a0644b7b16f21a0657a4b12961a2c56512859f019a002437b0b39019b200033b40d597082de84af8098138c25c64bf066c14f4⟩,
⟨304,0x4cc0eb04001e40e2068,38,0x7149134195a3ec88a4904f13981cfc4d713252e205c3c0090dec2c5659c80cd95672e105bd867696f42de44af80980191103a06ac8c1857319704b8c97e138c200053dc66c0dba⟩,
⟨401,0x1a6f07e03ac1b40d8050026411008704001e40e2068,14,0x4c78c4d1a3a33b44a48993129836e847a88e902605bd06590cd8⟩,
⟨411,0x34de26712587f03800fd075828013208704001c4050011,21,0x3fd0c7226884e70740080e1cfc9040ee2271853c4a7a0ba311d2453099f8cb219b05604b8416f4⟩,
⟨401,0xd37892c1d60c9050026410e08003c81c40d0011,35,0x1af009d8ab219da2fa04c18c5a129224dc6ce8191132637580cd96602d965890b1093251dea39b8009133f11ea23a409816f62de4559caf497082de845806590cd8⟩,
⟨401,0x69bc4960eb064828013208003c81c40d0011,26,0x3ac84300e7e26b8b7109cd2dc03ec8b6f8de21bda06448b0138c200053dc8a6133f026032c866c0d861b205bf0b7b16f2⟩,
⟨401,0x34de24b075828013208003c81c40d0011,42,0xb678ee21dc8375839f8845264a10c06f68013135c5b7c2ca8c5b18b82c4021d08eb15de06449c6100029e253d0a7b8ba31b744cfc47a88e9026015cc8c18cb219b05bf0b7b16f22ace57a4b8416f4⟩,
⟨401,0x1a6f12583ac13208003c81c40d0011,15,0x18dc4368a402282451035401912b025c2065916f419b023a40980448⟩,
⟨411,0xd37092c1d60a104c820006e030,15,0x5604b8406392e04290c659914222881aa0a7d0cd82dea5bc0a7d94f8⟩,
⟨427,0x34dc26712583ac1c009904001e40e2011,17,0x3fd0c722838ac087412e101d64b810cb3297c3360b7a96f029f623a4a7c1320⟩,
⟨2077,0x1bd712583ac13208003c81c40d0011,18,0x1fe8639141c1d0499295812ace23a409814f82640004cb6f92c203224b8c97e1000⟩,
⟨2447,0x24b075826410007903881a0080011,62,0x5cf84411e18211093e0dd52d4a59c89040e291de839b8577092e2bcc5760ab21563017e1d045218a0e2718535ca7094fa2df42e8c6bd8dba2306453099f94f529503170a7c00131bda5b7c96112e325f840000cd932011d206ac0c8813022e25c10a8514f32dea5bc0a7d96f62df85c08b84081d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨401,0x12583ac13208003c81c40d0011,51,0x5a44528ceb132445284ef0d9d1baa3b88b678ee40e824c94af295632afa55f031c83fd131e5c10a851708103a06ac0cd8ded00265b7c99012c229f0064497192fc2000535ca7094f329e253d0b7c16fa2dea5bc0a7d8ba3267e23d44748130⟩,
⟨427,0xd37092c1d608003c81c40d0011,42,0xb8400712e0401dc62605b60aa413680560244046a149802b00e305ca13f421706a618b852a0b7114f529f04b8c97e14d729c253ccb7a96f029f623d447481300890004c6f696df2e2406446dd1000⟩,
⟨2077,0xd37e7404960f80758260100071,4,0xab013f462e16e2⟩,
⟨2447,0x1a9dcbb04401d60c905302581100300100044018008,16,0x2d02073c5cc8f3517400e805ef0221043008a42240ded002a004cb6f9000⟩,
⟨5903,0xd4e83ac1920a604f82581100870388144022006,8,0x2d02073c5cc8e8c1e6a2e802208bde⟩,
⟨5903,0x3757a9dd2167441d60e106c032414c09f04b022010e08003881a0022006,19,0x5a78b670cae288847f0a621402288437685ad8dd6108c20c8422970f29e253d066c0430⟩,
⟨5907,0x1babd4ee90b3a20eb070836019209d04001c40d005001c0080022005,22,0x8de865c23781f68a6207bd280437681c88b5b1bac0220423083d107e20c842295332b025770b840430⟩,
⟨5908,0xff07e83ac1c20d8068033c13a09b,7,0x5a78b670c9723aa514ca620cd8⟩,
⟨5908,0x6bdb4df9d107e83ac1a00cf066827413608003c81c40d005a,33,0x11c627a44f005fe8a4012e624844a88dda2e2853cca7a16f52de053ecaf497082de85c04b7e0c4315de2c404bc88f511d204c06dd16f62de447286590cd8⟩,
⟨2973,0x4960eb04b02000f20710340168040011,55,0x30585ce89371b48514c4c9894c2e283cd45ad8ba0087e11045ef171309f05c3c00a8cb219b026b882791830ae64e3078e133f1886313427d055829ee39c05778b1012f223d447481302dec5bc839f881d264a559cb8416f40356004c6f696df2e2406446dd1000⟩,
⟨1628,0x24b07582000f20710340168040011,53,0xa39278046f454c865c1b44278c4c98974183413e060b095c1da23b505ce94f129e837b46590cd82dec5bc84d7104f230615cc9c615812bd24a3839f881d264a559cb8416f400265b7cb891000267e25e447a88e90260313427d0558035636e8a7b8191⟩,
⟨2973,0x92c1fa0eb07083041700a9053028013a088,7,0x3e009e0120823a853c45d191c3⟩,
⟨3138,0x35eda6fd2167441f80eb060828010007903881a00b2030,17,0xc4217bc4f044228993129837586dd08f511d204c0b7a0cb219b05bd8b790c43⟩,
⟨1628,0x12583ac10007903881a00b4011,50,0xb878ed109f02e746210a400d121aa032e0e7015de31345880c4309f425e42ac14f711ea23a4224001519643360b7b16f2086026b882791830ae64e309470f1c0e7e207499295672e105bd00d58013267e04c06f696df2e2406446dd1000⟩,
⟨3138,0xdd5e7444960fd07583841700b704f82000f206801b8084032011,11,0x23c4b3091e927804e709040a4007c21aa05d188f5⟩,
⟨3138,0x24b07e83ac13e08003c81c40d0011,43,0x5c3c7380c4315de09100820c421da223d447480152de432c866c09ae209e460c2b9938c2a804a3878e073f103a4c94ab397082de806ac99f81301bda038c02b04ef0cb853dc00996df2e2406446dd1000⟩,
⟨2973,0x1a6fce8899c4960fd07582a413a08704001e40d00300100064010005,25,0xb9d237a290032689921ce0134c26c8aef006e091008208f511d232c866c15402b0257a4b8416f4251c3c7099f80e3⟩,
⟨401,0x12583f41d608003c81c40d0011,43,0x5b2cb2e91c5241029001f086a8173a172c3010c42174637b46590cd8086026b8827938c251c1cfc40e93252ace5c20b7a01ab267e04c02f6058f230615cc02b04ef0cb853dc00996df2e2406446dd1000⟩,
⟨401,0x92c1d608003c81c40d0011,12,0x19ce252468e899303221970b7a01ab1ab023d44748130⟩,
⟨427,0x69bc1f80eb04001e40e2068,23,0x1b2c4e986bc18002ac85f40d1d19da260c4a489371b3a57d8af489931bac5c20b7b16f42de423d44748130⟩,
⟨67,0x1bd7d3703ac16e09104381f40f207103401940b405601c00c804c005,28,0x1c3039a078e128e0b962d683a085e213cc2fa05ef804301c0061c03000e502fe066867f8cd82dea5bc0a7d8ba32dc453e0ab38d9d⟩,
⟨67,0x1bab07e03ac1b409104382000f207703881a00b4005,50,0x74e10fc217a4430a448f361da013f45770c0d182a154885196f6125c2f9c6260cb32df833b00218c4313063674af4894b1bac5c20a6b94e129e63360b7a96f029f62e8c47a96e229f006ac6d2093712921bec45288e9267e04c06c30d88⟩,
⟨1628,0x36440eb04001f80fa07903881a00ca05a02a8110074024,18,0x6000c5f127226a4af995e42bd41adc35986b419fe53d0b7a96f029f623a40980c0b⟩,
⟨67,0xcbb03f01d60da04001e40ee0710340168074010,55,0x588071a04fd22163cd81e9855218862bb849c892e291257a46e68dd50cb8061c09d8ed419d6305485196f62e082f9c6260cb32df85428b810043129e252449b8da429ae5384a798cd82df05be8b7a96f029f623a499f81302dc453e00d583d6002637b4b6f9000⟩,
⟨2904,0x12583f01d608003c81c40d0065,52,0x2cf458585ac143e07a42ff05ad0187030c42f41e986b715dc33fc09a0dd52bcc5790af489920276340cb7d0ba300265b7c8000c4c2dec5bf08518cb32e04264c02189ce18b852a047a88e902603360b7a96f029f60f5896112e325f80644a7c01ab⟩,
⟨2973,0x6c8b4dc26712586442f20eb0500220100079038819c0ae009,53,0x6240c0824188f48a051bb2285c9e08f1c14521d049a1851605842f7422704fd1c685980b1116262c32585cb0a938c2df42e8c6dd08e9267e5b88a5414f81bda32cc66c16f52de053ecaf495f72bc654f8af395802bd0016400996df25844b8c97e1000⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨3138,0xd6467404961900b803ac1c2091044021c10007d03881a00ce010,12,0x17842ec05ba8b60173e2d6871203d22de053ec5d190a3⟩,
⟨2973,0x6c8b4dc26712586442f20eb0500220100079038819c0b0057,28,0x46e12f05ce88f511d254f8af380e309fa38d0b111617267e37b46598cd82dea5bc0a7d94a82dc453e000996df25844b8c97e1000⟩,
⟨4175,0x19e070835c1820b7050027c122087,5,0x104c23ee47a47430ed4⟩,
⟨2973,0x12583f01d608003e81e40e2068,82,0x483058a0b121130302104f1bb24f045148c1526862a645ce854717ba038c27e8e342cc05888b1316322c32585cb0a8c422b0054f8aec95f72bd0579caf315e32bd245286ce938c2df42e8c6dd133f0ae65b880098ded2dbe40006c996fc1898428c659970219b021386758b582e0854284c98043139c3170a5408f511d204c0a7994d72df05bd4b7814fb29c253e01eb12c203564b8c97e0191⟩,
⟨67,0x92c1f80eb04001e40e2068,71,0x32847431031206658287120e8007a43d28b4f96992c4238d48768fc21dea453085e84fd17f8310c577055b12e624e449715e91baa2e744270ceb16b0428cb7b1704189832ccb7e150a2e04264c0218ded07ac5b7c4e70c5c29505b8896114f803564b8c97e100029ae5384a798cd82df05be8b7a96f029f62e8c99f88f511d204c08c18191⟩,
⟨2126,0x36459d00fe078039019907e83ac1d00e106d03601800a004f026c110030,24,0x1cc851b841391c22388463c8c2138c29ae5bd4b7814fb1bda5b7cb7016e220005898b100a4329f45bc8b7b16fc⟩,
⟨2126,0x6c8b3a024b07e83e01d60e105b82640e2010,44,0x1e8e40cc74311b8109c58281e9127c24105b3cb52969f2ce4588471a970b1c6e3dcc71a11711cce4c808a612e329ae5384a7996f52de053ec5d18d7b230652a06f696df2000428c1eb16e02dc45bc8b7b16fc⟩,
⟨2904,0x1b22ce8092c1d60e104001e40e2068,43,0x413ca37118427264714b6596262c645974b2e13c0273848209a18bdd2b0057a049c855209fa2138626138c2dea5bc0a7d8ba31b7423a499f81302306010ca540c5c1bda5b7c80010a307ac5b80b710191⟩,
⟨2973,0x6eaf6fa24b07e83ac1c20da06082dc14009f04001e40d0037,10,0x478166123d24f009ce120826862e8c6dd08f5⟩,
⟨4546,0x19d012583ac1c209f04001e40e2068,39,0x40ccb050f4707a4588471a8f6a22d23d3c733914c09fa2f745ce8e861da246e097194f3174636e8474933f0260010ca540ded2dbe400085183d62dc05b880c897012b025c20b810b58⟩,
⟨5903,0x6df43f817807e83ac1c209d04001e40d0037,16,0x132425446d114c4272a4754a7994f129e85bd4b7814fb1b7423d48e211d4⟩,
⟨5906,0x33a024b0e006602800fd07c03ac1c20b80500274100071,11,0x2f7490404f2174637b40d300132dbe5b80b711000⟩,
⟨2904,0xce8092c1d60e104001e40e2068,29,0x4fd17ba45309a197122cc25894b67970f0b96176030211c22bd25604b8417022e022d608518dba11d24cfc098004307ac5b80b710191⟩,
⟨1372,0x67404960eb04001e40e2068,67,0x25244b98cec17f806688e68b5a1d283a7c7bb0a9818864e549cd091e15325b30b1416171c6038b89930ee30e821d549900e6707b44530af484fd2e101570b810c45196832c865994be16b037b400983d62dbe5b8062e14a82dc435609c6100029ae5384a7894f419b05bd4b7814fb17464cfc47a88e90260460c0c88043⟩,
⟨2904,0x19d1cd1099c4961e80f007783901c40e006a033019007e83ac17009d048821c0f2071,43,0x3a9065090c61c482bbc7c30e681e3814dc39f892000ca290027912082000535ca708ba31af636e8474933f05ec15ccb7516fc2dec5bc8ab397082de846e08ea01a60024426065912be27184b8c97e0cd8⟩,
⟨2904,0xce8e6884ce24b0f407803bc1c80e207003501980c803f41d609d04381e40e2010,28,0xca13f439f8a4022984a389a18b5807ac5b8080014d729c24cfc17b05732dd45bf0b7b16f22ace5c20b7a12be27184b8c97e0012⟩,
⟨4546,0x1e00ef072038819007583841b80c904f0274122087,11,0x32847520e24217a39a484c14d719b02e8c0d30012⟩,
⟨2904,0x92c1d609d04001e40e2068,59,0x3f188759137229813ec1eb11c215de2c404bc85580b1e18085ac01a600245a78b51166f2cc85a546f616612c925868b1296ce2d985b28b67970f23a846e080016e329ee36e899f88f511d204c02b991830322010c6590cd82bd25c20b7a17012df85bd8b7912be0ab84e3097192fc⟩,
⟨1877,0x67444ce24b07e83ac13809004001e40e2010,37,0x16cc1dc43b8c39f913c0eaa37b48d604fb263c5c241ea83d62000535ca7094f129e85b84b7194f7174636e8474933f2dd432c866c17082de85bf0b7b16f2257c4e3097192fc⟩,
⟨5897,0x496190075828013e08704001e40e2068,39,0x5c2c277873f162014dc0ab092015de29007400b9d1d0c47eca7b8ba31af636e8474933f19643360ab397082de85c04b7e16f62de44af89c612e325f81d545ac055c008606440980012⟩,
⟨5903,0x12587f01d60db04001e40e2068,22,0x4908dda148053109e0097923523168a7888f511d204c08c180432de832c895f055c27184b8c97e0cd8⟩,
⟨5903,0x12588901d608704001e40e2068,20,0x2e12426c8c2170f2d9858a0b0b918319644af89c612e325f833603aa8b580ab8010c0c88130⟩,
⟨5906,0xcf03fc1c20b7050027c12c08e,3,0x41308fe11ea⟩,
⟨2336,0x12583ac13e08704001e40e2068,44,0xb46248449409511bb45c48b1909202c2a2900b848b9d1d0c3b4484d91fb29e65bd4b7814fb1af636e8474933f0ae632c866c15fd2e105bd0b8096fc2dec5bc895f138c25c64bf03aa8b580ab8010c0c88130⟩,
⟨2344,0x34de24b0cc03e01d60b7050027813808704001c40b4059,10,0x77a8aef09f02c402ac14f719643360b7b16f2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2973,0x19ba125827813805b,6,0x30105cb0b1e17b02b99183⟩,
⟨2336,0x92c1d608704001e40e2068,26,0x84804f8125025e42ac0b9d12405888b8794f71b744cfc47a88e919644af89c612e325f833603aa8b580ab8010c0c88130⟩,
⟨67,0x4960eb04001e40e2068,39,0x3e9c5778f6a22d6444c1e78b1012f246b027d931e18b6529cb1016df1bce37b4490075516b05bd865916f2257c1570021819125c64bf09c6100019b05b8ca7b8dba267e23d44748130⟩,
⟨401,0x3ac17c08604001e40e2068,22,0x47893c0273806ac65916f4257c5b88b7016df1bd837b497192fc2718400066c08f511d204c09dd0043⟩,
⟨1372,0x69bc1d609f04001e40e2068,19,0x5984478920327804e708f201ab19645bd066c0ba311ea23a49a191e9267e04c09dd0043⟩,
⟨1877,0x12503f41f00eb07082dc13e087,35,0x3c3ca5a918628d83a3ca5093a21f804cdca561393238a5b2cb5c16262ca058c8b30165d2cb8480c9e0139c27184000a7094f329e253d05d1934323d23b448f213ba⟩,
⟨1257,0xd910874350198075838413e09c04001e40e2068,50,0x274855218861d0462605fe1272030418a8308060e01a81f503f000ee109874683d601c83f0075105cb1ab04e3080016fa2dea5bc0a7d88f511d229183160ed100d60048b7016e229f015708f20755032247a49dd0043267e04c06dd1632⟩,
⟨1480,0xcd1089433c19c0c603ac1c20da05f02f014009f04e826812c087,9,0x10f10b9051a874311f7208e3c40a7985f0⟩,
⟨2336,0xd6467404ce1e00cd04001fc0fc07583841b00c104f826c13008f04382000e40710340104070019,32,0x19e6376441f88302a5a54cc5ad0643045450e8220809900ac10986559212173e0f5883386881d183a181d00cd82df45bd4b7814fb00245b80b7111e4⟩,
⟨2344,0x1baacd106301f00eb070834413009004681c4082019,11,0x298461505562804408c971900029f65bd8b7e1702⟩,
⟨336,0x2000eb070836817809f04001e40e2068,72,0xe8205407210aee0aac3e8c6458928201a32a08e610f128d452d48fb904c124046802e414e119b0291876887551b7458c8b1316b82da05828b16965d2c325a78b300d932e085428a7996f52de053ecb7b16fc09e45b88a7c055c1f8e069c27497022c8c5888b2f165c00240644478966124062e8c47a91e911d240009a1933f026047909dd0043⟩,
⟨336,0x100075838417809f04001e40e2068,27,0x17f88c4015009d25c0847896462c4458c8b30965e2cb8480c5d188f511d24d0c316019123d24cfc09814f80ab847909dd0043⟩,
⟨423,0x1baacd109282000f807582dc14009f04e024410e071,20,0x4ae30a82ab04fd07a60b5074b8e1708904e3080014fb174629189dd16e00b965bd8b7e1702⟩,
⟨423,0x1baa08003ac1c209f04001e40e2068,47,0x2f9c2a10c0009fa3b7c3a0893901820298183831500d40fa81f80077084c0f580d397021ab05be8b7a96f029f62e8c47a88e9148c01acb7011e40eaa36e807205cb23860540b7114f80ab800480c891e9267e04c09dd0043⟩,
⟨336,0x8003ac1c209f04001e40e2068,31,0xf582fe03ee2daa2808ac088f213265c200d385cb238605405d188f511d2291831616e02dc453e02ae11e40eaa06448f493ba00864cfc0980dba⟩,
⟨423,0x6f5c1d60e104f82000f20710340164040011,31,0x19344c9090a129e373405b12e325f84e30b7d16f52de053ec47a88e9002415703aa819123d24cfc0980dba278205409dd0426148c010cac095e9⟩,
⟨775,0x37ae0eb070827c12008003c81c40d0021,54,0x5d68b9f17ce24146e68f111848367468194b5290826484b996bd2c6836907720ee31dc019fc35314e12df45bd4b7814fb174623d48f216fc2e04252c9e081500eaa36e847495e90e820304ab383d62dc05b88a7c0a46002406448f4933f02604ee8021855c⟩,
⟨423,0x1bd7075838413e09004001e40e2068,31,0x24f06e681a7016c0c1caf492e325f84e30b7d16f52de053ec4748a4600241d540c891e9267e04c06dd13c102a04ee802183d62dc05b88a7c055c⟩,
⟨423,0x75838413e09004001e40e2068,69,0xf11173e52d422096bd2c6821107720ee31dc01d044d68171018223ecac0153e2bb25590af895f72bd0579caf315e42bc626484a789de1b3a37646ea81a7084c0f589c614d729c25be0b7d0ba311ea291800916e02dc453e02ae11e42df85c08b82150a12964f040a80755032247a49dd0043267e36e8474813029e65bd4b7814fb⟩,
⟨775,0x9282400eb06802dc14009f04c824410e021,13,0xea22c2a17c07ab03a41cce15789c60cd8174618b02240e86⟩,
⟨1008,0x3590230075838413e09d04882380e2051,11,0x2e7c8f98b6016d02d50b42167e29e450c4b7814fb⟩,
⟨775,0xdeb03ac1c209f04001e40e2068,63,0x213c1f8068d060e2f7831e084410e226b447d95802ab25764af895f72bd0579caf315e42bc62648485094f13bc36746ec8dd525c64bf09c614d729c25be0b7d08f52dc453e02ae11e4152c2918b7e17022e0854284a593c102a01d546dd08e929e65bd4b7814fb1d0c069c0c891e9267e04c09dd0043⟩,
⟨1008,0xeb070827c10007903881a0060019,59,0xfc041c961a1b9a3a006ce8556229424ec675819a16b438607508e681e381d04031938c29ae5384b7c16fa174623d49a1806b002415708f20a96148c5c10a8514f32dea5bc0a7d96f62df85c084a593c102a01d546dd08e91d0c069c0c891e9267e04c09dd00432ace5770af48307⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1008,0x75838413e08003c81c40d0019,40,0x1f82f9c45088f6089c26b4430067810c821c41f800e325c64bf09c616fa148c00482ae17022e0854284a593c102a01d540c891e92774010c99f8dba11d204c0a7996f52de053ecaa00307⟩,
⟨775,0x75838413e08003c81c40d005a,39,0x5860b118e801ed42bb8621892e12725bd4b7814fb17463b448f216f62df85c084a593c102a01d546dd08e91d0c57a41838e6709fa0fc0b7114f80ab8069c0c891e9267e04c09dd0043⟩,
⟨336,0x3ac1c209f04001e40e2068,40,0x28ba41307ab16321c6a588064a8e3418b40c1c73384fd07e03a180d3970212964f040a8075523c853cc66c16f52de053ec5d18dba11d24d0c768819123d24ee8021933f02605b88a7c055c⟩,
⟨423,0x36a5b23d37099c1d60c105f028013208704001e40ee041,14,0xab874119d83b804a48da429ae53845d188e9267e0048b841702⟩,
⟨335,0x1b52d9189281d60790388164052005,3,0x1d900a78a46⟩,
⟨423,0x3ac13e09904001e40e2068,48,0x18a42f7c4840c2412462428a420dda2d7a4f207720ee01dbe34244b989921326069c89d8d5829c22e8c6dd08f52bfa1d040a7891e2bd25c20b8108e9148c32cc66c16f52de053eca5f0150002406448f4933f02604ee8021855c⟩,
⟨775,0xbf02000fe071033816c082037,4,0x18a42420491890a⟩,
⟨1008,0xff07e83ac1c00da06082f81700a004001e40d0037,15,0x5984478120427902e8c6dd08f52e025c086598cd82dea5bc0a7d939c⟩,
⟨1257,0x3f81d609f04001e40e2068,32,0x1a120c1c4c90dda12a23560a798dba11ea5c04afe854809fa069cb7114f80ab82478af497082e0452f847481301966336052300432dea5bc0a7d8150⟩,
⟨1480,0x37af9d0133892814209f04c02000e2005,9,0x5e10b9605c48db1088148c5b88aa01581⟩,
⟨336,0x1d609f04001e40e2068,38,0x67609491a3a264c1f805c809d231682a404fd034e2478af497082e0432cca5f01502dc453e02ae0012032247a4a6b94e119b05bd4b7814fb11ea23a452313432774010c99f8130⟩,
⟨423,0x3f01d60e004001e40e2068,29,0xbdf1a3a30006760901129224dc4ef09931bac3560a6b94e129e623d448f15e92e105c08a5f08e9026032cc66c16f52de053ec5230043⟩,
⟨1257,0x674028010006082f816e0b0054826410e080038810407c038,6,0x2e583ee226c0f6876f96e2⟩,
⟨423,0x3fc1d60e004001e40e2068,44,0x7e03168844054802dc13f427493c826982e8c47a934327744cfcaa015810c2818100a80ded0e82053c00996df2dc05b88a7c1000123c57a4b841702297c23a40980cb32dea5bc0a7d8a46008632c866c01a7⟩,
⟨423,0x1d60e004001e40e2068,35,0x27a85ef8d17060e34244b989921bb425440d3891e0c2857f4af486042e1053e0b811701196432cca5f0d5829e63360b7a96f029f636e847a88e9026029180218150⟩,
⟨335,0xdebe9bb3a02310f004001d608003f81f00f2071034019c0b4059,49,0x10c302dc32a4772017013501d04af60b9f029e2f8c5f40be718f227a848409231a2e53d066c16f52de053ec5d1933f034e55006c309910c28291802180131bda5b7cb7016e22000310c30b15fd0c0805404b9894f11ea23a409815e9⟩,
⟨335,0xdebeeaf4dd9d007f03ac10007903881a00b4059,51,0x39b87b50ecf228803b426a8aee2dec2f9c49716fc1a12053cb4f16252d9c5b3c9e10da212e626484a793c01bb037684a58d582dea5bc0a7d933f148c4ee802181a72a8036184c895e911ea23a4098060402a0004c6f696df2dc05b888000c43⟩,
⟨1008,0x37afb22d3766881fc0eb06482000f207103401940b4059,45,0x16cf1dc438ec6e6817c09fa19702350c000a7e061c0730e7017ce253c3a089741324055c09d8d0329e253d0b7d16f52de053ec5d188f511d229189a193ba00864cfc09801a72a9a57a40098ded2dbe5b808000c43⟩,
⟨237,0x6f5f4dd9d007f03ac10007903881a00b4059,54,0xb1296cf1dea4f088a213c001da241426a8c1817ce36746d109732294252467583f015dc5bd8b8216fc161e5428b81014f29ae5384a7996f82df45bd4b7814fb1b744cfc47a93ba034e5500af486140c080540523004311d204c00098ded2dbe5b80b711000⟩,
⟨237,0x37af9d007f03ac10007903881a00b4059,8,0x1bb42484b7a00ed11d204c05230043⟩,
⟨237,0x1bd7ce803f81d608003c81c40d005a,14,0x49c891e01da5bd4b7814fb148c010c6c309912bd223d44748130⟩,
⟨335,0x17807f03ac1000790340160082037,15,0x5c1067589511a0624ec6138a5729ae5384a7996f82dea5bc0a7d8dba⟩,
⟨1008,0xdebe7404940e105080e006e005,5,0x3c5019445109dd1540⟩,
⟨1257,0x1bd7ce808c41fc0eb054829813008003c81c40d0066,59,0x6686758b5a2e085bf0a8517021296475086790f21efa3860a6b94e129e65be0b7a96f029f62e8c9a1933f1bda0fc00d3816e05a8470c2e5831500a800dc25c06042a8023d447481302a9a038c27e80132dbe5b80800068e148c5b889dd16312c924640b15804302a04e3062d00ed⟩,
⟨1372,0xdebe74046210007f03ac13008003c81c40d0066,46,0x85e91bc15de06ac3a084e912c2480c5d19343267e310c1f801a702dc14dc0a795e9054c0c008e185cb062a015001b84b80c08550047a88e90260553407184fd00265b7cb70100001da1a3852301502dc44ee80219661⟩,
⟨1257,0x6f5f3a023107f03ac13008003c81c40d0066,29,0x4e91e381d040d593c00ab84cfc9dd01a71bda0a9801b868e148c010c0099000097018100a8154011ea23a409804fd06005b7cb7016e2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨410,0x37af9d007f03ac13008003c81c40d0066,56,0x33433ac5ad17042df8386078e150a2e041d044a581ab238a5b3c27491c30b960c54153005405a800dc25c00e302dc1a3827e94d729c253ccb7c16f52de053ec5d188f511d229189a193ba00864cfc09801a72a80553430201500600004c6f696df2dc05b8880000ed⟩,
⟨1257,0x37ae0fe07e03ac10007903881a00cc05b,24,0x129e37344c90a671a0633acb82150a1296535ca7094f32df05be8b7a96f029f623d44748130148c010caf495f6⟩,
⟨1372,0x33441fc08e03f41d60e1060816c08201f,16,0x8a603902f085cf0afc31c42e594ac238a53c4a7a00132dbe5b8080013c0⟩,
⟨410,0x1bd7ce803f81d608003c81c40d0066,38,0x1eb03ee1cce172c7b504f22c4a5b3c2ae04e91d9e15780cd134327744cfcaa695811886053caf486140c0805405230ded01da0fc000996df2dc05b8880001a7008623d44748130⟩,
⟨1257,0x1bd7d3703ac10007102d810407c038019007c03a014,9,0x9ad10e211682e785d225c64bf09c61581⟩,
⟨237,0xdebe7401fc0eb04001e40e2068,63,0x24a085e900f0aac15788de11d409e4172c27491902c1c58c4b1596252dec5b3cb7e13c227804e70b8116f41b9a37686ce8da21158122c183914a03340fc062d00ed1bda004cb6f86142dc01810b71138c20005be8b7a96f029f636e847a934327744cfc0a801a72bfa310c0a795e9148c010c4748130⟩,
⟨237,0x6f5c1fc0eb04001e40e2068,26,0x4c90d09060e24844a796fc1bb45bd8b7a16f2257c03b40a78d86132257f4af48d5825c64bf09c608f511d204c05230043⟩,
⟨335,0x7f03ac10007903a01c40d005b,56,0x64202083ec88710d6e0bac4d6813b05de202c4df8ceb13e427d018395f72bca5798af189921ab04b8c97e138c29ae5384b7c08f51b26253c48508e90260291802183022e085428a7980132dbe5b80b7110000c4c3764b7d16f52de053ec30214f82de85c200768150⟩,
⟨335,0x3f81d608003c81c40d005b,56,0x2378172c3540bde0ba418f041c95802bb2310cafe15fa10e24f004f58307135a3754675860f1b3a340c45609e3029e189897192fc2718535ca7096f811ea4ee80d3894f12143764b7d08e90260291802197042a1453ccb7a96f029f65b8830214f82de85c200768150⟩,
⟨410,0xdeb03ac1c20c105b81fc0f2075038816807c01f,39,0x3bd48a2162509fa2bb8b678542161e4f089e009eb0c4837546758be71b3a340c6058da229ae5384b7c16fa1b745c10a8514f32dea5bc0a7d96f62df8380cb7016e229f05bd0b811708⟩,
⟨1257,0x19d00bd05c02800fa04f024010007b03881b80d005a02080f8070037,10,0x4f109a80c78213431a84260d160f58b7016e2⟩,
⟨1257,0x33a017e0bd05c02800eb070833c13c09904382000fe07603881b80d005a0270104070037,15,0x59fc5ce16151d12430c74e8c7909d227c84fb94f229e850c45d1890a⟩,
⟨1628,0x1b22075838416e0a004c824410e04e,19,0x514471a0b9c2c4459fcb0b96151d12430c74e8e6729e450c4b7a8ba3173e5bf0b7814fb⟩,
⟨1257,0x36459d010885f82f4140075838416e09e04c82000fe07603881a00b404e02080e006e00a,21,0x7d905d618f031a84260d160f5832e080b09d245106ac090a1c065b80b7115d9173e5bf0b7814fb⟩,
⟨237,0x1fc0eb04001e40e2068,45,0x54702d613f427486162b0054f8af515f72bd0579caf315e3132406680a780132dbe5b8030216e229f00c08485094f1b265c08b7a0dd92e1003b480016fa2dea5bc0a7d933f11ea23a40980a462774010c0a801a7⟩,
⟨335,0xce806402300e106782c013c09804380e006e020,10,0x16a0e24214600dc0b70012097013f4b710604⟩,
⟨410,0xe703ac1c20de067832410e04e,5,0xb9e28083cd4a791431⟩,
⟨1257,0xd9167402000ff075838417c09e04c021c1000790340138082037,28,0xaac5c200cd09152a80053cb41961a2da85b549d39453173e5bd86c916fc1ab053c8a7a16f52de053ec5d18dba11ea13f4b71068e⟩,
⟨335,0x33a011808003fc1d60e106782f813c09804380e006e020,8,0x2da058549d3814f28a653c8a7a0ba3⟩,
⟨335,0xce803ac13008003c81c40d004e,50,0xb3092031c80470c2e590bd062a2bb81728ba0173e053c02a02d4188600dc082016b02dc0fc0aa695402e105c0827496f029f62e8c6dd08f526864f040d3868e148c038c0090191269803b49dd0043267e12e027e96e20c0805404748130⟩,
⟨1257,0xd64e6882380eb05002000f2071034008003200c,28,0x2cc223c090191c30b960c5462d17022e020b94b7e0ba31b7423d44748a4626864f040d380e3002406449a600ed2774010c99f8130⟩,
⟨1558,0x46210006082f81700b00548298140088,5,0x124924063df4b309649⟩,
⟨2127,0x6eac46010007583841820be04001e40d0037,5,0x139c11e423c447a96d5⟩,
⟨1257,0xcd104701d60d8050024411008003c81c40d0048014008003200c,31,0xc502f08c710b9632a0720169f0c2c3c7085e874115dc5bc8b7b04e929f633605d18a4626864f040d380e3002406449a600ed2774010c99f8130⟩,
⟨1257,0xce804601d609804001e40e2068,59,0x172c720057e217a124c57706160c405bd878e0be72df81d04b8116f42a9c5c20aa3954d09d20a9802a02d40a7e310c851844e006e04100b5816e2dea5bc0a7d8ba311ea4d0c9e081a700d618503470a4601c600480c8934c01da4ee8021933f097013f4b71060402a023a4098014f⟩,
⟨335,0x67401d609804001e40e2068,59,0x42f48de0aee0766172c6ea83d62dec15f82ce837f0a6e5bf02498363195e2454b81062018b4314caf8954e2e101498a9d953a2a8013a40a784b80d1c13f46ac14d729c253cc66c16e329ee5be8b7a96f029f635ec6dd13c101da069c9dd16e02dc418503020150148c010c4748130⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1257,0x67401d609104001e40e2068,47,0x18f00a587640b9e1d042e596f4238627984278c8b24063f1871b8e3522ca43b4a3e13a21ecc399c80014f319b023d49a180122dc418503020150148c23a47678edf2288053c9e081a703222e8c9a600ed2774010c99f8130⟩,
⟨1318,0x24a07582a010007103400f80700370100074022005,11,0x5bd03a097080182560403503ee1ab001ac2130a46⟩,
⟨335,0x33a00eb04001e40e2068,33,0x12031f8e06988e185cb0a4c1a2c1eb04e91dbe45100a786142dc01810b711000174623d44748a46268605409e081a7002406449a600ed2774010c99f8130⟩,
⟨1257,0x66884ce14008c027013009004001c4082005,3,0x17840b885cb⟩,
⟨1318,0x33a20f807582601200800388104070037010007c03a014,19,0x11684508558135c13ec43903d60ba40fb8b7194f72b025c20b7a12be27184b8c97e0614⟩,
⟨67,0xeb04001e40e2068,46,0x1b84b800ac13981d985260c0413a407390a0237a450435412032cc25604aa0139c109e5c200d596f4257c053c009019126984f0407681a702a04d0c9dd0a46008623d499f88e902604b8c97e138c2dc653dc5d18dba⟩,
⟨237,0x6f5f3a024a050826010007103000e0010005,8,0xc0809342e40cb82a80038c27e96e2⟩,
⟨304,0x75830414209804001e40e2011,29,0xc4524343170a5400ed0aa400e802b052809fa336000996df2dc05b8869a0d7b20005500b84150a2e0834a002194f32dea5bc0a7d86a8⟩,
⟨335,0xeb07001e40e2069,9,0xd27196652f8a6b94e119b05bd4b7814fb⟩,
⟨304,0x1d60c105082000f2071,10,0x9803d62288428cb7016e21a6835ec0a78043⟩,
⟨183,0x9281d609804001e40e2011,42,0x3aa80b70c084cfc474824d1970291897192fc271833606dd0d3519d2535c68a0cfa2a805c20a8517041a5053ccb7a96f029f6053c29400e300ac004cb6f96e0200013f4b7106a6089034d00218d7b⟩,
⟨183,0x1d609804001e40e2011,41,0x5b600ee025c03888e9085c283ca7a80b709b400dc353005608904b8c97e0d351a6c33a4a6b8d1419f4004cb6f96e020005500b84150a2e0834a0a7996f52de053ec29404fd2dc434d00218d7b⟩,
⟨183,0x1d60c104c02000f2071,45,0xa8719702918a540cac1a4e36184c40c431cea0f5805b852809fa4000a708cd8174634ec6960dba0e821e9069a8ce92dc05b8869a0d7b29ae345067d15402bd25c20a8517041a5053ccb7a96f029f6053c0218130⟩,
⟨183,0xeb06082000f2071,26,0x65c133f15323b845071160016e04c066c0ba31a7634b06dd07410f4834d467496e02dc434d06bd94d71a2833e80a78043⟩,
⟨67,0x7582000f2071,43,0xff432403d7229245104388adb10a613f4a7a8c5c2950290c5ee93ba016e053cac097082a145b80b8207412dc434b06940b220f4834d469a0d3b008636e897192fc29e653e866c16f52de053ec5d18d7b⟩,
⟨183,0x8c01d60e807083681b00c90548280132087,5,0x133f2e1c3b845d19672⟩,
⟨304,0xce8099c4960eb07083601920a904c82000e2041,50,0x5b00b5a0cb821101e903d61bac0ff47710639267e23a4a7894f4174638d4b678d3b2e0836c4a7995812bb85c206d916f82dea5bc0a7d94f526405bc8b7b16fc1b664a9005b8e292292460c9c60e6d228852a06f696df2dc05b888000043⟩,
⟨183,0x67404960eb07083601920a904c82000e2041,38,0x44039207fa1114b860130264053d4b7916f62bb854ccb7e17081b6636c89520d3b016e53d0b7c16f52de053ec02180131c5245108a49183271839b4a540ded2dbe5b80b711000⟩,
⟨304,0xdebe9004cc24b07582000e20680180080022005,6,0x1c900882bb854cc22294f4⟩,
⟨335,0x1baace80998496199075832015209904001c4082011,28,0x1e06238850286390c9c55fca988031054a2bb8b7b16fc2e045bd0a7a14fb17460c000098ded2dbe5b80b7110001532112021303fd⟩,
⟨335,0x67404cc24b07583841b00a904c82000e2041,31,0x3c0c4710aef140a016031c864e007e5604a999708029e0ff42130448088a5c30a7a0ba300262a647bb11491cda37b4b6f96e02dc440008a200b7⟩,
⟨336,0x33a024b0fe03f01e80eb06402f0100071034010406e011,26,0x21d0aee10885bd8b8216fc29ea57646ea150a2e045bd0abf15810c8c18e420e03fd084c53ccb7d16f52de053ec54c88f4⟩,
⟨401,0x34de0fc07583381980c804001c40d0005,12,0x33a5bf057a8dd617405bd857796f42de43560a6b94f3⟩,
⟨183,0x33a024b07583841b00a904c82000e2041,54,0x86d11cc28da4d0454c0191279e389074a03d207ac0540a000d3b21e43e187710eff1c5c38c078e133f11d2053c05b96cf2d865a94b3396211dda38a471a8f762718535ca7094f329e253d05d18d7b0026460ca541144153245247368ded2dbe5b80b711000⟩,
⟨335,0x4960eb0708364132078,3,0x36cc8b79171⟩,
⟨336,0x13303ac1c20d806482dc132091,2,0x85e970a⟩,
⟨423,0x32ec24b07c03ac1c20a804c81e00e2041,30,0xa808e211d22bb81eb014702ac03043d30741264053d4b7916f62ace5bf0b8217081b6636c46d914f32df05bd4b7814fb00265b7c800014f⟩,
⟨427,0x33a024b0f007783901c40cc86401d60e10648280122088,16,0x23843a188188e121d0039ec71110bd174637b4b6f96e02dc440008c194a8⟩,
⟨914,0x3901b60c704041f20d8068032417c0b805b82c815c09e048023c110087,4,0x29de3974747905c⟩,
⟨983,0xf0077839c1c80e206d81ec0eb07083701b00d0066032417c0b805b82c814009e04b0238110087,13,0xca120b44f68b6e0f9412d23c8846c910329ae53c8a188cd8⟩,
⟨914,0x7803bc1ce0e4071036c19c0c704041f20eb07083701b40d806803301920be05b828013c09d04c8240118087,16,0x23bc3c309a994ef07ae0e4899a900d194e4bf066c11501cdc3b3c87594c3⟩,
⟨914,0x24b07c83ac1c20da06c03401980c906002dc1480a004e8264120087,35,0x3c38a36895e11d247308c70e59295a0e488ec94c31c8046e097e16672ce45a10b4c969f2ca0583cb2b16202c5a408cb0516211c6c3b588c1938c1cdc53cc8a812e3⟩,
⟨983,0x1c80e206782020e407083741b00d0066032417c0b7050027c110087,5,0xe901f283a109ed94ad⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨983,0x329024b08083e41d60e106d03601a00cc06482f81780b7052028013e099,42,0x9b893cd12ca07344b008e921aa50d486d1481208c5128a36906723e6323865383d729ae53d066c00150026599cb39169f2d865884b1216322c4c588071b0ed623064e3073714f322a03b3c6f69000⟩,
⟨1052,0x1e007083601a00c005f828013e09b0400180082030010007402800c,9,0x3142a9031c4abe0ca70c9c465850285e1⟩,
⟨983,0x329024b08083e41d60e106d03601a00cc064830017c0b70520280138099,17,0x11ae07ae5308971962123085898b100e361dac4e307370ded200053cc8a81183⟩,
⟨914,0x67404960f907583841b00d0066032416e0a404c8200082030,43,0x5520abe03140c7231c44748ca824200f5c20e05e100ee03908c205cb072433600098a992c4c58801fe83d6035638d471b14f322a05a7cb4c96722cce3b58a541183271839b86f696df20004510b7016e2⟩,
⟨983,0x46021d08083e41e40e106e83681b00cd06482dc132087,5,0x13531e1c51b4a1f14ad⟩,
⟨1011,0x19d012585001fc0fc07582a012008003881a008201f,14,0x41b84452de823a433203f329e8336054c886d07fa0f58b7016e2⟩,
⟨914,0x67404960eb07083401920b704c82000e2041,55,0x1d0406096f42ac65c20abe958107e634ec732060428da41e48ab0ca707ae530ca610c990724336000996262c40582891b962125c6535c1eb086d035638d471b14f322a05a7cb4c96722cce3b58a5401a7016e460c9c6014f008639b86f696df2dc05b888001144⟩,
⟨1011,0x67404960eb07083441920a80400104060011,18,0x3a080c11a705bd0ab197082afa560431c88e9281253d000996df2dc05b8880003fd⟩,
⟨914,0x19d012583ac1c20c904c82000e2041,47,0x5590abf00c80cc85bd041b94c3298434ec90804452e1c4cfc1c903f307fa21b41eb01ab2c4c588071a8e362d3e5a64b3916671cdc3b589c614f329e833600098ded2dbe40008c194a8228845400d380b7029e5b80b710043⟩,
⟨1011,0x5041d60c80540104060005,5,0x16f40e825c200a59581⟩,
⟨1052,0x33a024b075832015009004001c4082030,19,0xc4a9982a52e102bbcb7a08e90cc818e41fe83d629e80c001f980132dbe5b80b711000⟩,
⟨914,0x19d012583ac1c209904001c4082030,35,0x5bd04090a98298653088a712782d4a4cfc4748e292e18399c224041c2718535ca7094f31af637b4b6f9000230652a08a20a9922a0069c05b814f2dc05b880218392⟩,
⟨183,0xce8092c1d60e104c82000e2041,14,0x3fb07080ec81fe83ea0392016e4b8c97e09ae139c4e300a78043⟩,
⟨914,0x19d012583ac1c209904001c4062028,38,0xc88d3707a4389070c8e351eec37607338dd107ac26882038740271853cc5d18d7b002637b4b6f96e02dc44000a5409ce2288053c8a80db32df85bd8b7914f9264c02dc2af0043⟩,
⟨401,0xce8092c1d60e104c82000e2031,39,0x6441e90e241c32376071a8f761ba2399c4d103d60eda10403cf839222a036ccb7e16f62de453e46ac138c29e62e8c0098ded2dbe5b80b711000295027388a2014f00864c9805b855e⟩,
⟨914,0x34df94812583ac19008003880e8060029,28,0x2ab80ba43f001c604de06b041f883d15fc23a43b8826c04ec5770ab382aa2e102bbc3cf8d902de83560a7a0300002a04d40099000⟩,
⟨623,0x1bd7133092c1f408003881a009203001780a404800a,3,0x9bc57f02aa⟩,
⟨1052,0x1f20f007583841b40d8064030416e0a8050026c132040,9,0x12782d4a4d0851094d729c253cc8a793bf⟩,
⟨1318,0xdd5eb274dda4007583841b40d806402a014009b04c81e00e206802000c0052005,16,0x11bc051820e0dd6146a4efc6c30db31b285bf097192fc174635ec52194fa⟩,
⟨1368,0x3757a6eca4092c1d60e106d03201500a004c82000e206802000c005e029,19,0x23a436f026f025c2bb8b7b05262ace5c20a7a14fb0600460c0a78043026a004c80014f5⟩,
⟨1368,0x1a6ecfee5204960eb07083681900a805002641000710340100060029,44,0x2bb02110ab18dd5025c051c57f0aee0dcc237899f8a352dec10709df97042df836046c9950a2e0415603fa92e325f853cca7a170329f85be8b7a96f029f62e8c6bd9183029e010c09a8013200053d452194fa⟩,
⟨1480,0x3755a6ecd1092c1d60e106d03201500a004c82000e206802000dc060029,44,0x65201f84220afe0b963754577133f02e628d40a396f608384efcb8216fc1b02364ca85170229e653d0b8194fc2df45bd4b7814fb174635ec8c1814f008604d4009900029ea290ca7d07cd0ab05b7cb7012e3⟩,
⟨1480,0x1a6ecd1092c1d60e106d03201500a004c82000e206802000dc060029,20,0x5542bb813b16f62ace1498b8405c80ee253ec1801183029e010c09a80132dbe5b8080014f5⟩,
⟨1318,0xd3766884960eb07083681900a805002641000710340100060029,40,0xfc020f40d60afe05542bb8b7b15dc1b241498b840db31b64107047108e90b901f342ac0d5825c653d0b7c16f52de053ec6bd8300002a460c0a78043026a004cb6f96e0200053d452194fa⟩,
⟨914,0x66884960eb07083681900a8050026410007102000e8060029,16,0x2dec1e5c57707990f0214981c90d5829ae5384b7a96f029f635ecb6f96e0⟩,
⟨1318,0x23007583841b40d8064830413208703c01c40d2029,13,0x13401b624cfcb82170e0f4c34eca7996f52de053ec8a79672⟩,
⟨1368,0x13387003340eb07083681820b805001e00d004001800a4048008,15,0x5c206d91567277e09d85148771267e23a49c616f82dea5bc0a7d8ba3⟩,
⟨1318,0xce8092c1d60e106483041320780388100060029,38,0x9df921024f85024b8705580a4c015c1eb16262d4a59c870c96201c6e38a471c114f2718535ca7094f329e835ec8c194a82288053c993055e026a004c7370ded2dbe5b80b711000⟩,
⟨914,0xce8092c1d60e104c82000e2029,58,0x41c14c203584840222940911d21dc405c805707ac58980d596202d3e5a64b3916671c6a3dd876b11501b66559cb7e17082dec1e7c6c816f42de4290c2930e6e072404d46ac138c29e653d0a7d0ded002a004cb6f96e02dc440008c194a8139c45100a78043264c02dc2af0191⟩,
⟨1368,0x6b273a024b08003ac1c20d80648304132040,23,0x4840a04933f14525898b100e371c703b60737138c29e653d05d18ded2dbe5b80b711000230652a08a2114f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨183,0x67404960eb0708264100071,43,0x4c9057f0ce7267e064820e0d3715de15606ec13bf1ba236ccaee16fc2e105bd84d116f42de41d003a0839203224c9805b814f228835609c614f4174635ec021855e00265b7cb7016e22000460ca5409ce⟩,
⟨401,0xdebe90329024b07582000e40710340124060029,22,0x3e687e00fea20f40d6026f15fc23a43b88276055404d46ac12e325f853d0180001500264000ab395dc⟩,
⟨623,0x6dfb6a5b23d2009984960eb04001c4092030,23,0x1fd440407cd19c81f784180b3e17442ec841f883d15fc356097192fc29e83360aee17082e042c90a6b94e1⟩,
⟨401,0x67404960eb0640264100071,54,0x9ae881226ea4e688b616c31c5438b87720e3003364cfc474826f104e2a647368a0e0e8206445920aee29ae5384a7894f4174637b4b6f96e02dc440008c194a8297c361064114f329ea4c8065916f619685c20b8111501b6632cc05b8cd82dea5bc0a7d8043⟩,
⟨914,0x7c832416e0b00548280132087,3,0x3b849521161⟩,
⟨1480,0x1b52d91e9bb4801fc07581e00e206801b80c0052005,22,0x3e687f5064c290c36f00541b4c1aa413b014625c64bf0a7d077119d81aac09a95672e105c08a6b94e1⟩,
⟨1480,0xda96c8f4dd948133892c1d60da0648264100071,21,0x7a50b901d041c90e2a03364cfc47494d729c22e8c009918329ea4c808a80db3008639b86f69000⟩,
⟨2087,0xce8092c1d60a004c82000e2029,45,0xda61084290c22280c107ac388471a8e2a29e853e85d180132306361064114f329ea4540ab397082e0445846d980431cdc37b480005c8032232c8a5416df2dc05b883d28cb319b05bd4b7814fb29ae5384a5f00b7⟩,
⟨1480,0x67404960eb04c82000e2029,27,0x4c01ed06a8104e1e94a6b94e100264000a7a93202e105c082e40191196432cc66c16f52de053eca5f00b729505b7cb7016e2⟩,
⟨2087,0x69b849614007583a01b00b805482841320880438200082030,4,0x11782388412819b⟩,
⟨183,0x33a024b0758264100071,36,0xc720ff446f03d80724209c9520a0e0e8217207371161032256048a81708264053d46d99702196432cc05b92e325f83360b7a96f029f62e8c0218ded2dbe5b80b711000⟩,
⟨401,0x37af97611203f81d60e00640304100071034010406e030,37,0xb9f1d120f5857a8afc087431e441f89231a2e33900c90aee1bb45bd86c20da62e0432d06410cb31ab0535ca798cd82dea5bc0a7d8043002637b4b6f90002bb857f4b4096cc⟩,
⟨984,0xfc07001f20f407083041780b70580280132037,5,0x968240645d09df914f⟩,
⟨1480,0x37af9d007c83ac1520a004c82000e2030,36,0x15dc2c90b7b0191196832cca5f03d8269e0e48a6b94e12dea5bc0a7d8a46277423a47180e2e1cda5978b690ee32d863b9099f8cb8016e33606f696df2dc05b888000ba3⟩,
⟨2087,0x6eaf3a01f60db05001fc0f807303581820b7059029810e08002080dc06001d,7,0x18102e90f12121452106ed08f4⟩,
⟨2087,0x6eaf6459d00ff07d835214007c03ac1820b70530280132088040010406e030,29,0x13a126984f0441385cb21e60698a44147c1c503da871a16242ca05920b2214e100263b3c6f696df2dc05b888000cb319b05bd4b7814fb⟩,
⟨2114,0x1c007f83841820bc05c02dc1600a0,3,0x480c9a613c1⟩,
⟨2131,0x33441f60f0072038819008e03f81f00f707583841b00d00648280110041,19,0xf587a580d1207c4f687ca0ca727f251e0a5a948429ae538466c0ba300265b7cb701000⟩,
⟨2087,0x37afa6ece803ac14009904001c4060028,80,0x19161a2c54b8f121dc0214c5ef0843135a18f047d890a1bb42108b28162022c038a0a000d3b21e449187c30eff104e27786eb0ee219665c106d98db11b641720b5e96a52ce4599cb6916cc2d385978b0b8e2e1dc83b8c78e0e6d0e824e30a6b94e129e653c4a7a16f82dea5bc0a7d8ba31af6010c6f696df2dc05b88800114f27744cfc47a08e91970336052300b72a9a5604afb15fd⟩,
⟨2115,0xce806643200f907803ac1c20d806082fc16e0a8050010406e021,21,0x127819165244345896823d2535ca708cd8174637b4b6f96e02dc440009df96252d46588cb611624⟩,
⟨2115,0xce807003321900a003e41d60e106c03041700b7054028010007102080f806e021,27,0xf5864583ee24f0172c9b911c3273e480c42196c22d465894b12162329ae538466c0ba31af637b4b6f96e02dc4400047a13bf⟩,
⟨1020,0x37579d011205001f20eb07083601500a004c82000e2030,32,0x7ac399c1fe0f6a1086193c9bf96d22d985b18b2f1617271853c48a78ecf1bda5b7cb7016e2200024286ed11ff17464cfc9dd08e91970336052300b7⟩,
⟨1480,0x1bd7ce803ac14009904001c4060028,34,0x77e12781dec5b00b51162207f84efc2e40db32df85bd84950cb22de85bc8413958129ae53846bd80431bda5b7cb7016e2200029189dd08e9267e32e005b8cd8⟩,
⟨1615,0x37540eb06082dc14009904381e006e028,21,0x3d82d8659787170ee41dc638c07368cb30e8236046c997022de83360b8194fc2dea5bc0a7d8ba3⟩,
⟨2087,0xdd5e9073a0101075838415209904882000e203c,36,0x2de426b4b7b08fb2df85c106ed0db31b6237589e093bf2e164e30a6b94e129e65be0b7a96f029f6010c6f696df2dc05b8880013ba11d24cfc65c00b719b057d8afe9708⟩,
⟨2087,0x1babce803ac1520a004c82000e2031,35,0x58907b51648293a22386d98cb3104e3b90446088d2dea5bc0a7d8ba300863b3c99f8cb819b021c497192fc10c04ee873383d6084c291805b8ded2dbe5b80b711000⟩,
⟨1480,0x67401d60a004c82000e2028,57,0xced032423fc5778dda191636989a793bf2c305b2cb680db32c4a588cb1096202df826b87b516f60fec24a865916f20e101d044138e6707ac1fe83ea04260b9057f4b84064f25c64bf09c60ba31af6010c0098a46277423a4767933f197002dc66c0ded2dbe5b80b711000⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1615,0x33a00eb0508264100071,23,0x56041f717080c285c082e58604196644d81ed113b22885bd4b7814fb2dc44ee847a08e91970336052300b7⟩,
⟨2087,0xeb070030416e0a004c821c0f007102080dc052005,23,0x589477b16cf15dc36980a501462dec36103d28db31968320865994be29ae5384a798cd82dea5bc0a7d8764⟩,
⟨1020,0x36479d00758264100071,35,0x49e077e0ef62d805a88b1103fc2b024efcb8409291b665c08a6b94e11af61eb43b208270b90193c99f88e9197033609dd0a46016e37b400996df2dc05b888000043⟩,
⟨2131,0x67403300f90758264100071,39,0xfa803503d602ac172c7338aee09e43da877b0d5829f61578180114f11e83b3c3b216f62df80ff08b788270b90193c99f88e9197033609dd0a46016e37b400996df2dc05b888000043⟩,
⟨2190,0xfc07002000f907403601820b805b82c0140037,5,0x120312d04e7ca489372⟩,
⟨2115,0x33a00f90758264100071,62,0x31e084313bc2428abe8dd51bb2558cab380c107ac322c93c0d3b111c4dfcb3016c22d465860b6596c42c4a5890b1196212c40214c8ff916f277e4e30a6b94e129e25be8b7a96f029f62e8c6bd914f11e81eb43b208270b90193c99f88e9197033609dd0a46016e37b400996df2dc05b888000043⟩,
⟨183,0x19d00758264100071,57,0x13c227805b2c6d10dd62c4211a835e0ef500b201806758aee135a09f83558156028e1e98ab397042e1036c46d908432de45bd8b7e03fc104e04d43b205c80c9e23d099f88e919704ee852300b71bda004cb6f96e02dc44e3080014d729c253cc66c16f82dea5bc0a7d8043⟩,
⟨1020,0x67444940eb06482dc14009904381e00e2037,23,0x36980a316cb0f3e1d90b10873f1dec0e480090d5817465ba86d996fc2dec5bc895f138c25c64bf052313ba⟩,
⟨1020,0x24a075832416e0a004c82000e2037,52,0x5a83dc40ef0ca600002f780a307580ec81cfc9520d3b111c3698b4d16202da85980b6716c21bd4379c6f583fc277e23d09dd0a462000535ca7094f317465ba817f15672e105bd08a8116f1b665bf0b7b16f2008632c895f00b727184b8c97e0cd8⟩,
⟨1480,0x12584001d60c105c02dc140086,13,0xa29294e58a4b3016df1bd437ac6f6938c200053dc5d18a99⟩,
⟨1615,0x359224b07c83ac1c20c906082dc140099,19,0x3270514969c2c4c5980b11162019103bd873705c8277e2a649c60cd8174645408b79183⟩,
⟨1880,0xeb06482dc14009904382000e2037,42,0x4f3139a102a5464a6106f21bac04f80a316cb0f3e1d90b10873f1dec0e480090d5829e253d05d196ea2ace5604b8416f411e8290032783fc1b665bf002196f62de432c895f138c25c64bf066c00b7⟩,
⟨1020,0x75832416e0a004c82000e2037,32,0x8360f544368fa72dbe37886f687581480193c1fe10002dc25b8ca7b95812e105bd08a8116f1b665bf0b7b16f2008632c895f00b727184b8c97e0cd8⟩,
⟨1615,0xeb060028013208604001c40d0037,38,0x7d3073f07aa0a2c20d8872135c273416a16df1bc437b46ac10002dc25b8ca7b95672b025c20b7a115022de36ccb7e16f62de4010c65912be27184b8c97e0cd8277423d052000b7⟩,
⟨1880,0xfc03fc1f20f407083601700b7,3,0x4dd49ae94c3⟩,
⟨2087,0x75830016e0a004c82000e2037,49,0x9ae10e423fc4090dda0eb0339c0c90dd61dc45b0cb660ee41dc638c0736873f02ac00483278a401ab053c4a7a0ba32ace57f4b8416f422a045bc6d98043196433605920aef07f85bf0b7b16f2257c4e3097192fc2dd402dca6b94e1⟩,
⟨2115,0xce883e41d60c105b82801320870388124082037,22,0x1ec16c31dcc38b87720e301cda1cfc0ab00121746559cb8416f422a045bc65912be27184b8c97e0cd8⟩,
⟨2131,0x6a03300d805c02dc1600a90500264110037,5,0xf7d21e425647b08f6a⟩,
⟨2115,0x7582dc14009904001c4082037,54,0x41d843a084c0f547d3085324f04dfc44716202d905a90b3016482d9c5b086f38deb1bda210c54c8d58200053c4b7096e329ee35ec8a80b2415de0ff0b7514d729c24efc6ed11ff104e2e8c8b78db32df85bd8b79004319643360b7a12be016e4e3097192fc⟩,
⟨1020,0x3ac16e0a004c82000e2037,36,0x145a38b87730e6d0e7e054c6738192002417206e88a4610864efc4138aef07f835605d195672e105bd08a8116f1b665bf0b7b16f2008632c895f00b727184b8c97e0cd8⟩,
⟨2087,0x69bc4cc0f907583041520a004c82200e2049,43,0x512c5d0121017361b6cb130e8d1e441bf06d216202d083df49ba8f611f8c339cb2416c221ea49249cf8192191048186e893bf1ab04000b7b16f22e105bd08c180121dcc378865c116f196433608a80ba3⟩,
⟨2115,0x67444cc0eb04001c40d005002080fc06e030,23,0x339c5a00dd60fc020c842287bd135c1ff42ca0d580ae632e066c083f107a5770b8416f4257c4e3097192fc⟩,
⟨2115,0x2000eb054828013208804001c4092037,50,0x9cd15191bac27784f30815108621b486412102c4c5894b100e332c905b3864414f117465604b8416f4230637888a8116f19642c90b7514d729c22bf865c0cd829e823d05200827267e0ff06d996fc2dec5bc802192be27184b8c97e00b7⟩,
⟨2115,0xeb054828013208804001c4092037,42,0x47f89ae19ce21c80c90dda106e3758a6194c2108629004138afe16483560a6b94e129e85ba8afe97082de800486f1115019704cfc1fe116f1b665bf0b7b16f2008632c895f00b727184b8c97e0cd8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2115,0x7582a414009904402000e2037,28,0x1f343ba0b3912a41dca5024577884329e82e8c6f1115019704cfc1fe116f1b665bf0b7b16f2008632c895f00b727184b8c97e0cd8⟩,
⟨2131,0x67442020f907581c406e029,13,0x76410242900a6194c2277e5bd065912be27184b8c97e0cd8⟩,
⟨2288,0x4cc23008003e41d60e10680280132088,13,0x16221c7258a064d92102d3e53cc8c18de222a032e066c116f⟩,
⟨2289,0x67444cc0f907583401500a004c82200e2037,39,0x10b0903014607ac43d46eb0f751f843f1889f162511e04000a7b8ba32dd45bd0b7e00120f3e3560b6716601910214c39f8de222a05bd8b791183197045bc65912be27184b8c97e0cd8⟩,
⟨2115,0x3ac14009904402000e2037,44,0x240c4e7c520137202ac49e0577940911e25a90b3016c21910214c39f884300243788a6b94e129e82e8c6bd95672e105bd08a8116f1b665bf0b7b16f2008632c895f00b727184b8c97e118319704cfc1fe0cd8⟩,
⟨2289,0x19d112583ac12007103400dc052008,16,0x139a0f584d704100ed80a2c3b88d5829ee559cb8416f4257c4e3097192fc⟩,
⟨2290,0x3ac1a20a004c82000e2037,43,0x10c042289ae139a37441ea96df0c9e37b4736873f11e22c90577940921902f7880014d729c253d0b7096e329ee2e8cb750cb21b665bf0b7b16f2257c02dc9c612e325f8010c65c133f07f8336016a0843⟩,
⟨1615,0x3ac1520a004c82000e2037,30,0x32793bf164837f45778dec1f6439b480014d729c25ba88b78db32df85bd8b79004319644af805b938c25c64bf065c133f07f8336042188f2⟩,
⟨1020,0x1d60a004c82000e2037,31,0x37f47e10e6711e2214c3cf873f0c9e23c816a084319704cfc1fe0d5820002e8c8a8116f1b665bf0b7b16f2008632c895f00b727184b8c97e0cd8⟩,
⟨1615,0x67444cc0f907583601a00a004301c4052008,25,0x28b0ef2215c52013bf139a37f4b6f8dec1bda4000a7b8cb22ace5c20b7a0cb819b01eb43cf8d58257c4e3097192fc⟩,
⟨1615,0x75834014009904482000e2029,45,0x76c135c20ec4e60dd81bb410706e891ff1480055857f0aef1cdc004832782d429e853dc5d18d7b2ace5c20b7a116f1b665bf0b7b16f2008632c84709183197023a41fe0cd80f5a1e7c6ac12be016e4e3097192fc⟩,
⟨1615,0x3ac1a00a004c82000e2029,54,0x4668a050df85c3840c06a902cc1de43b20dda1bac2900a6194c2277e326c478169c2ce05894b1116231ed404d476780121bc4193c3cf87ad1ab0559cac097082de845408b78db32df85bd8b79004319644af89c612e325f8238405b9183197023a41fe0cd8⟩,
⟨2115,0x1f20eb070834016e0a90500264110036,18,0x7778f86193653bc478169f11863c7071d8de229e62e8c8a8116f230632e04748cd8⟩,
⟨1615,0x1d60d00500264100071,39,0x221441b94c329844efc57f0b241bfa2bbc6f60fb21cda210c39f864f2000535ca7094f429ee5ba8b7a116f1b665bf0b7b16f2008632c895f138c25c64bf047080b7197023a41fe0cd8⟩,
⟨2131,0x19d1ca489981d609004001c40d0050,26,0x5d10bb019ce2cf841f9710106410c04d709cd07aa5b7c6ac14f42dc25b8ca7b95dc2e105bd095f138c25c64bf065c0cd8⟩,
⟨2290,0x1d60a90500264100071,43,0x20dc4368ee214804d74b66082711863b8c73694f117465bd08b78db3008623846f6885316482bbca0496fc2dec5bc8b7514d729c2432065912be27184b8c97e0cb819b053d05ef064f11d20ff005b9000⟩,
⟨1020,0xeb0500264100071,51,0x1db04d7083b139837606ed041c1ba247fc52001560e7e23c8009885316482bbca0490c817bc193c8c18cb811c223a41fe0d582000535ca7094f429ee2e8c6bd96ea2ace5c20b7a116f1b665bf0b7b16f2008632c895f00b727184b8c97e0cd8⟩,
⟨183,0x758264100071,58,0x577807425480d4c06187d911781ef439f839007ec02204d70445104c165047088e91bda004c327063707ac5b7c412886d0ae646b052013ba226e424089e11410d500ff08b791501b665604a9996fc2e105bd865916f42de44af805b8d5825c64bf09c6100029e853dc66c0043⟩,
⟨1020,0x1babd4e89984960f907583841920b7054821c0e2030,22,0x4178b3e193a2e80a250e5f1cba59c8b4e0fcf1e543c70738100019b02e8c8c196f628285024a7a12a4⟩,
⟨1615,0x19d1133092c1d60e106482dc15209004001c40a0030,33,0x64b0a4e1a945200d2b26ac13eca5396c210a65b7c6f60deb1bda0ff095210002dc653dc05b96ea2de84d10a0a0db32df85bd8b7912be27184b8c97e0043⟩,
⟨428,0xce889984960eb070832416e09004001c40a0030,29,0x1ac026a0054b880057002626b81eb085309be13ec3cf851c0e7e193c6ac10002dc653dc05b857323063640b8416f4257c4e3097192fc⟩,
⟨1615,0x67444cc24b07583841220800388140060029,34,0xa251453167c376842388321abe26b841e883f075a137c3cf851c1ab053d0a7b8cd8016e15cc8c195dc2e105bd06d996fc2dec5bc895f138c25c64bf00218448⟩,
⟨428,0x67444cc24b07583841920b704001c40a0030,48,0xaf2187440c05270a0a37686eb0a40298653089a00f8f09f6529cb2416c22dbe37b06f58ded07f83eac952073f0c9e06b080014f32dc653dc5d180b70ae6460cac097082de84d10a0a0db32df85bd8b7912be27184b8c97e0043⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1615,0x3757a9d133092c1f20eb07083341920b705481c4060010,30,0x9a9946d25364f489280f971efe3eaca53966d2c905b081ea96df1bd8379c6f58ded07f84a9080014f32dc25b8ca7b8ba326885050a0494f4⟩,
⟨2072,0xd37e5d84cc1ce0e403ac1c20da06c034019a0c904882200e2051,16,0x20b03a2472d0f3528942cf85b394f229e850c466c16f62de437b4b6f9000⟩,
⟨428,0x33a226612583ac1c20c905b82000e2030,39,0x3a7cb15961a2d082060b378e201bda0f4c1eb16df075a13e827d851c0e7e193c5ee044503585024a0a100029e85b8ca7b8ba3016e460cb7a0db32df85bd8b7912be27184b8c97e0043⟩,
⟨1615,0xc803841a00b0054827c122087,2,0x754109b⟩,
⟨2072,0x99849623107583841b40b80548298122087,18,0xa2514351c48386084c11840c9e49247be96492c5658689c60ba323064320a7a0e68⟩,
⟨2086,0x34de26608083ac1c208003881a00a0030,11,0x20dca6194c229e83360b7a0db32df85bd8b790043⟩,
⟨2131,0x1a6f133092c4600eb070836016e0a9050024410e08003881a00a0030,25,0x8360eb02e809280e241efa5860b2316292c5048405d196f4268836ccb7e16f62de4010c41310c829e839a078e16c3⟩,
⟨2290,0x69bc4cc24b075838414209804881c4092005,9,0xb9d00d0426c84c03ad29ee0bd82b98448⟩,
⟨2294,0x1a6f133092c1d60db04c01c4092005,6,0x3404fa18b453dc17b0573⟩,
⟨2131,0x34df948133092c1d60e105b82a412208003881a0092030,19,0x214c40c0c8411ec23c878e0ded0026400066c00b7268836ccb7e16f62de4010c57f14f4⟩,
⟨2290,0x1a6fcbb892c1d60800388140092030,12,0x5bc14d427d8c5b1ab05b8ca7b80b705ec15ccb7b16f2⟩,
⟨2131,0x33a226612583ac1c20b704001c4060019,40,0x19ce2d00b880dd607ac21144190853135c1cfc2ca82dd00d035608c182f60ae620fc59216fc2dec5bc8b7514d729c25770b8416f400265b7c4790afe29e82bbc0d612be27184b8c97e1000⟩,
⟨428,0x19d1133092c1d60e105b82000e2030,41,0x14ab28a651089ae944a1bac37685ad8b3e108a211841909ae09be214c4130afe16482bbc0d614d729c253c4a7914f429ee336005b857323065ba8b7a0db32df85bd8b7912be27184b8c97e0043⟩,
⟨2072,0x19d1133092c1d60e105b82000e2018,43,0x589cb2e9210142c20609df8e6821903c7052003ad07ac1cfc43904300ed837b464209ae2dbe13e826f84fb200053d066c16e329ee2e8c05b857323064d106d996fc2dec5bc895f138c25c64bf002181ac⟩,
⟨1426,0x690b3a226612583ac1c20b704001c4092005,33,0x5921bb037686e891ff076617b0642006811ec3360b7194f7174602dc8c182f60ae65bd06d996fc2dec5bc895f138c25c64bf002188180860290043901ac⟩,
⟨1426,0x34859d1133092c1d60e105b82000e2049,25,0x10a007aa172000980120b244efc520087208604000b7096e329ee4d106d996fc2dec5bc895f138c25c64bf002181ac⟩,
⟨1426,0x19d1133092c1d60e105b82000e2049,17,0x1300d05b7c2ca89cd135c164880014f723060bd82b992be27184b8c97e0818⟩,
⟨2086,0xce889984960f907583841920b703880ec032010,48,0xb9618088e191e9145a28cc9df8a4000ca1cfc9520e5f2cde387c71005b207a60f58a6b94e117460bd8b7516fc2dec5bc8ab397082de84af89c612e325f84d10a0a140929e827302c2058c0ae6460c0098ded2dbe2734a7b9000⟩,
⟨2086,0xce889984960f907583841920b703880ec062019,20,0x1f9e4d089df8f1c2548290039f8426082020986f696df139a273080014f329ee2e8c9a21414⟩,
⟨2131,0x197607583a01c20d80648304152010,7,0x39d48500ded07ac5b7c8000ba3⟩,
⟨428,0xce889984960eb07082dc100071,35,0x46607e5162b2684529c42993bf2548290039f887208601db04d7082628282bbc2c9081803584d1080014f329ee2e8c8c18db32df85bd8b7912be27184b8c97e0043⟩,
⟨1426,0x337597712583841820a1,3,0x46b08de91e4⟩,
⟨2072,0x4960f907583841b40d006483041520a0,9,0xf2a2cbc37f07e492a420002e8ca0a13bf⟩,
⟨2086,0x690b3a224b07581c4052019,6,0x3b6051c257c4e3097192fc⟩,
⟨2290,0x197712583e41d60e106803241820a9,4,0x10301648a5394f7⟩,
⟨2290,0x33a397712583ac1c20d006482000e2037,29,0x5080af218dc2828872148023c839f8826135c13ec4e696e329ee02dc2b991832b025c20b7a0db32df85bd8b7912be27184b8c97e0043⟩,
⟨2305,0x92c1d60e807083601920a904c021c082021,6,0x73a86890d504000a7b8ba3⟩,
⟨2305,0x67444960eb07083241800a904382000e2037,24,0x10e426b831b859012022900a7b80b70ae6460cac097082de850509520db32df85bd8b7912be27184b8c97e0043⟩,
⟨2305,0x33a224b07583841a00c905482000e2037,27,0x466064e8fc9277e2404b4e165e2c503ca89520cd81746460ca0a0db32df85bd8b7912be27184b8c97e00431bda5b7c4791000⟩,
⟨2309,0x19d112583ac16c09803e81c4052005,34,0x1248be8054c038c099059509be23f045089b3135c1db00a314f723060bd82b996ea2df85bd8b7915402ae85c20b7a077111c21e7c6ac12be27184b8c97e0135⟩,
⟨2334,0x19d112583ac13009003880dc052005,10,0x478805e2dc653dc3cf8d58257c4e3097192fc⟩,
⟨2336,0xd37892c1f20eb070830412207c,3,0x42806e88ba3⟩,
⟨659,0xce889984960eb0708324100071,50,0x3de83260dbc015067609ae027c0a4c35584df0ec801945200920123c241409a879f0ee21cfc48080132dbe23c8a048d582000535ca7094f429ee02dc8c182f60ae65ba8ab397082de836ccb7e16f62de44af89c612e325f8010c47081ac⟩,
⟨737,0x9401c40d004902080dc05200a,3,0xb843b208f4⟩,
⟨2337,0xd3789984960eb04c01c409203b,11,0x4c03416df0b2a137c4e6900029ee460c17b0573⟩,
⟨2344,0x6b2449614808c03ac130068028012406e004,19,0x2fa023f820d046e0a880fc82a80a4414d427d8c5b2dbe000000990002dc653dc17b0573⟩,
⟨2345,0x1a6fcbb89984960eb04c01c4092005,7,0x1a027d8c5b2dc653dc17b0573⟩,
⟨2346,0x19d113f89984960eb07082000e2047,41,0xa4012400f5843901922e2020fc6760acb157e51285d115dc1b66010c4d70921125224a057f14f416485bf0b7514d729c223840d615932a805c20b7a16f62de42bbc14992be27184b8c97e00b7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2346,0x19d1133092c1d60e104001c40b6047,45,0xc5f16ea24801eb0a40086021c84140b3e1254356066c15dc2bec36cc02189ae124224a44940afe29e82c90b7e16ea29ae538447081ac2b265500b8416f42dec5bc85778293257c4e3097192fc016e16842d20573⟩,
⟨2346,0xce889984960eb07082000e2019,49,0x7bd071e1f541b90bc2107e2ec05d10b3e19ce06040c1829a1254167c2d100680550356066c02f60ae6569caee09ae124224a057f14f416485bf0b7514d729c22bbc14988e10358564caa017082de85bd8b7912be27184b8c97e00b7⟩,
⟨2398,0x34859d1cbb09984960f907583841b00980388130062018,30,0x90816262c3458547120e68277e0eb41eb0a400e7e10c0439076c29ee2e8c6f696df200050dca250b3e19b053d05ad96f2257c4e3097192fc⟩,
⟨2398,0xce889984960eb07082000e204c,41,0xce717605c4441f895e17442cf86ac15dc1b6626b84908c8411ec010c66c092912502bf8a7a0b242df85ba8a6b94e111c206b0ac995402e105bd0b7b16f215de0a4c95f138c25c64bf005b892a⟩,
⟨428,0x67444cc24b0758384100071,64,0x2d045a745ce0ca91d12514c5d00dda1760345c5e10ce716ea064849010c8277e0eb41eb0a40086021c8419095e125437b4b6f8929190823d849409ae12422bf85920aef052623840d60db32bb8564caa016fc2e105bd8b7a16f2257c5ba86ac12e325f84e3080014d729c253c8a7a143129ee336002180b7⟩,
⟨410,0x3fc1f20eb07083601a00cf064826c10e04e,22,0x8c911d726ba32a49d394b324245a68b6a165b2c5659fcb4196840334514ca6192fc271853c8a7a0cd8⟩,
⟨659,0xd6487f41d60e106d03601a00cf066832410e04e,12,0x1cb439985cf105a2cde59fcb6616ca29e450c45d10f35⟩,
⟨2336,0x34de08003f81f40e206a034014009a005,8,0x1a2e339c5e1019916ea5770b8416f4⟩,
⟨410,0x69bc4cc24b0758384100071034014009c04d,37,0x14442984375849002931bb40668a1a8ba017443560a7891831bda5bd040e8c84008652a066c16f62de45024577806800265b7cb70100018b813f4b7101ac016e0bd82b994f4⟩,
⟨659,0x67404961fc08e04001fa0f407583841b00d0067832413004d,24,0x1d0a3a1835306a80c080c5003f85d813cc31c42e5939a29584758a7894f41bda038c00996df2dc0400027e96e2⟩,
⟨2336,0x19d012587f42000fd07583841b00d006482740e2031,23,0x2688217121a10da0f588de0c8a25c64bf09c60cd81746460c4e70ded2dbe5b80b7110002c345b3cb4f16ce⟩,
⟨659,0xce8092c23810007e83d01d60e106c034019e0c904c01c409a031,21,0x10581d1847cc8c209202cfe58acb6516cf05263cd49c614f22862460ca540ded2dbe5b80b711000⟩,
⟨659,0x33a026612584701fa0f907583841b00c904c01c409a031,23,0x464c6570ca823085a78b1589202d9c5b3ca221442286a5128149951929844e30a788cd8230652a0a0494f4⟩,
⟨410,0xd3789984960eb07082000e206c034019c0a004d,6,0x5d80bc203345770b8416f4⟩,
⟨2336,0x34df9d0133092c1d60e106481c40a204d,17,0x161a1c42428cb4203d307ac2d9c22294f229e850c45d18ded2dbe5b80b711000⟩,
⟨410,0x34de26612583ac1c208003e81c40d004d,21,0xce7033406646ac17082de82480577806800265b7cb70100018b813f4b7100b705ec15cc0d60b75⟩,
⟨2337,0x1ac9ce8099849622507583a01b00d006481c4062028,12,0x7a6101c72f8f2a2cde2e8ca540ded2dbe5b80b711000⟩,
⟨2345,0x6f5c09a0440120064022005,4,0x3a015803c80e3⟩,
⟨2346,0xce809984961900758384192010,9,0x3d007a653d05d18ded2dbe5b80b711000⟩,
⟨410,0x1a6f133092c1d60e104001c409a031,44,0x103048684d10407084c10b8495161712421e7c69d819a1bac0a4c6ac12e325f84e304e7081d1908010ca540cd82dec5bc8aa697082de85024577806800265b7cb70100018b813f4b7101ac016e0bd82b994f4⟩,
⟨659,0x19d012584400a004d0180064022005,7,0x8a402b007907c61120b7016e2⟩,
⟨410,0xd3789984960eb07082000e204d,40,0x105e2e34908167f2c4c5868b0a90a312540f58149819a124053c8a188ded2de42074642004329503360a9997082de85024577806800265b7cb70100018b813f4b7101ac016e0bd82b994f4⟩,
⟨2336,0x33a026612583ac1c20d80678334192010,26,0x644969d2cfe59bcb0c16151c40428c49503d307ac4e30a7994f2286233605d19183295037b4b6f96e02dc44000a0494f4⟩,
⟨410,0x69bc4cc24b0758384100071,45,0x818243426882038426085c104001f805607c61114224092028942d6c59f019a281254cc577970800d0321040e96f42de44b8c97e138c29e8336002182f60ae652a062e09ce09fa02dc00996df2dc05b880d61000⟩,
⟨2337,0x133092c1d60e106482000e2011,48,0xf4c018c28e87411030486852197040cc636046c9950a2afe558cb8415312a5e54cc018842e00ac0f8c22412e325f853cca7d170329f85bd4b7814fb00860bd82b994a809fa02dc00996df2dc05b880d6100029ea0668a0494f4⟩,
⟨2398,0xdd569bb3a026612584041d60e106c032412208804001e0060019,36,0x2ac855f803186640a2c1d042950a43254834ec9df8e271b02364cb81138c29e853e8b8194fc2dea5bc0a7d82f60ae6004cb378e2029502e8c6f696df2dc05b8880010a3⟩,
⟨2425,0x3757a6ed1fe74049610107c8384060019,5,0x64b0a4e145852193bf⟩,
⟨2398,0x133092c1d60e106482000e2030,61,0xd17109a33ac5ba81991bb4375869d93c1278029fc713970417ba0b946d98db112f25770ac0970812bc535ca7094fa2df05bd4b7814fb0086317027e80b700260668b378e2007a62e8c6f696df20005a74b0c12102c4c585485183d62dc05b88a081616295053cca0494f42c3424a849081ac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2336,0x9984960eb0708324100071,70,0x4901435173e2e885b00bc21a2e33ac0cc95dc16ea29fcb8217081bb437581728db11b644f049e012a41a76290c795087129f22578908169d28205898b37961a2c305858b0a8e20214624a81e983d61242502497192fc29ae5384a7994f429f45be0b7a96f029f62e8c02194a818b813f405b80131bda5b7cb7016e203584000a7a819a⟩,
⟨2337,0x1bd7133092c3d01a807c03ac1c20b805482000fa071,48,0x3c2b08041818a19d614d00c902a815fc1b445770f162dec3130b8214001a580b946d98db11ab0535ca7094f329e85be0b7a96f029f62e8c6bd804305ec15cca540c5c1bda038c00996df2dc0400027e96e2035802dc4901593⟩,
⟨2398,0x99849623010e83e41d60e106d03401820a0,5,0x1210277e5248a799626⟩,
⟨2337,0x133092c1d60e104882000e2031,41,0x9211bac5c206d9095e262e5980b5116462c345864b0b961525260f405218e6810e253e497192fc29f45be0b7a96f029f62e8c02194a81bda5b7cb7016e2200053d40cd0448214606b086414f4⟩,
⟨2647,0x133092c1f00eb07082000e2030,38,0x675818305200a7829a02a815fc2bb8ac996f62e085c2069602e51b6636c46d914d729c253cca7a16f82dea5bc0a7d804305ec15cc62e04fd016e004cb6f96e02dc406b08000920⟩,
⟨2687,0x6c884cc14807581a00b40500248064010005,14,0x5d10abe167c2f9c0c0818203140a7829a14f419b05bd4b7814fb⟩,
⟨2812,0x1a40ce8092c2800eb0400104060019,3,0x19202938516⟩,
⟨2904,0x4cc24b0c883e41d60e106d03401820a0,3,0x2578b0d1615⟩,
⟨1943,0x37afa6ece809984960f907803ac1c20c80488200060019,39,0x5bd857707970f0209d403181350a3a1d0473402d407a02d605218afc2b02559c6ac14d729c253e8b7a96f029f62e8c17b05732950004c6f696df2dc05b8880014f50890428c86414f4⟩,
⟨1943,0x9984960eb0708244100071,45,0x15da2b22211053f8dd505502bf851a8aee277e2a64b7b170403485bf069d150a2e045c203cb8a571242428ca7994f42df45bd4b7814fb174635ec17b057318b813f405b80132dbe5b80b7101ac200053d40cd0920⟩,
⟨304,0x4cc24b0758384100071,34,0x57716f614fe5bf0b81158f2e1054bc098003107c810b802b044507ac1a983cb892029ea066800996df09fa5b8062e16e203584b8c97e100029e853ec6bd80b7⟩,
⟨410,0x67432ec26612584401f409804801c4060005,6,0x18805607ac1a9827e96e2⟩,
⟨428,0x1b52d91e9033a026612583ac1b00c905002440e2069,7,0x1d0084e07a51a76535ca708ba3⟩,
⟨996,0x4a00d00300148064014005,2,0x31851d⟩,
⟨428,0x4cc24b07582000e2030,51,0x4270952074007c806b0850819a282c290c5770afc04de53d0a7d0ba305ec15cca5f0db30086361064114f329ea5bd865a15332ace5604b84170219665bd4b7814fb09fa5b8805b8c4529503170a7c00132dbe4b08659013019b04b8c97e1000⟩,
⟨623,0x35e99d0133092c1f20eb06482a4140091,7,0x427095214162dea5bc0a7d8ba3⟩,
⟨1943,0xeb07001a00b40580280124010005,18,0x5610cec17be060c0c1018a053c535ca7094be2b265c20b810cb319b05bd4b7814fb⟩,
⟨304,0x26612583ac100071,46,0x59207970a720aa057f0aee04de428452183d610e253e421701ac0026311427e96df18b852a0b7116f6258453d4a7c0db3196832c865994be02604b8c97e100029ae5384a7a14fa19b05bd4b7814fb008602dc17b0573⟩,
⟨428,0x1bd7d7a67404961180758320130037,30,0x368001d08f206085f90581097816d8075003804280d5029c82a815dc5bd8b7d96f52de053ec17b05730a44038c00996df2dc0400027e96e2⟩,
⟨2336,0x1a6ece8092c1f20f007583841900b704c0160092037,43,0x49e073413422d4452487a716612cbc597051991e91d0c46e09df86040d50290c1eb00380428292c06612e329ae5384a7994fa174652a029100131bda5b7cb7010000ab231709a202a809fa5b8817b0573⟩,
⟨2337,0x33a024b07c83c01d60e106c03201820b7050027c122040,24,0x24f039a09a116a21e9c5984b2f0a3323d23a188dc12e329ae5384a798ba3295037b4b6f96e02dc440009a213bf⟩,
⟨2647,0x3647a6ece8092c1d60c804001c4092021,53,0x9f41b1236206c30cec120c08e42c50604124206486eb0dda146a47fc9df8a430d4c145835414d729c253e85d1852201c6004cb6f96e0200057f415402f60ae6310c4900c4503585c20b81055909fa5b8866c0c5c295036cc021933f11d204c005b8d7b⟩,
⟨1635,0x1b23d3767404960eb06402000e2049,48,0xee01c421703d6124216d8302121a0970136852180370cc6295c29a8c43124053d497192fc29f44cfc29100131bda5b7cb7010001b66010cac08c4503585c20b8105591af623a40980cd818b852a015404fd2dc402dc17b0573⟩,
⟨1635,0xd91e7404960eb06402000e2049,53,0x110d2d023ce89a98b9c182c47cc25e04da0c083a24075003817400f5829a8af508742f78b7b006719085bc833182a829e450c417b0573267e313429100131bda5b7cb7010001b66010c62281ac2e105c082ac8d7b09fa5b884748130016e336062e14a8⟩,
⟨2337,0x1a6ece8092c1f20f007583841b00c805b827c122040,4,0x1242290ca7d10a3⟩,
⟨2647,0xd20674049614007582000e2041,11,0x1920438851625c64bf029104fd2dc402dc4748130⟩,
⟨2920,0x3593a40ce8092c2300eb04c02400e2038,13,0x164019810b81eb12e325f853d06bd80132dbe5b80b711000⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1635,0x6c8f3a024b0758320100071,69,0xb60033a2d6c5d003d21c4839a093c0d2b26845864b5116612cc0597851711c30b961760302092108902da06eb0a35277e48685218a571b0c524c6ca14f52dec2bbc5770663188a06b0ac093442e1036ccb810d5829ae5384a7994fb29f433605d18043267e52a029108e90260004c6f696df2dc040002ac8d7b09fa5b8805b8c5c⟩,
⟨1635,0x33a024b0758320100071,30,0x4900d810a685c2057716f203585bd86260cb31b245bf0331855919b05c0ca7e16f52de053ec6bd804311d24cfc09814a818b813f4b7100b7⟩,
⟨2336,0xd37674049611807c83ac1c20c904f02600b0037,21,0x74010300b08521803802d61810a7d14a829ea428c85e83d60198004cb6f90000a4413f4b7016e2⟩,
⟨2337,0x34dc1c00cd03e41d60e106d02dc140040,7,0x28a49df8a43271853e85d19344⟩,
⟨2336,0x1af4d37674049611807c83ac1c20c905b82600b0037,34,0x78e0740097a03e82478516124258987a70f4f0b6c3a188dc062c1240428c1e983d601984b8cb7a96f029f62e8ca54052209fa004c6f696df2dc05b8880014f5⟩,
⟨2659,0xdeb6b234819d012584601f20eb070828013809104001c40b2041,50,0x952074014c60b086ec82532e2459bc25e96322c2e3d3c7400e861da218102ec05cb2df45bd4b7814fb174623a4a0a0c4c2e045c20a540c5c2bee55ec29015632afa295c43892fc25c613f405b933f026039a43318ded2dbe5b80b711000⟩,
⟨2659,0x6f5b591a40ce8092c2300f9075838414009104001c40b2041,22,0x9520e750e800b0812585b60be0298c5d188e9026037b407180132dbe5b8080004fd2dc402dca0a0663⟩,
⟨2971,0x6bd358f9d0125847023004101b8064022005,9,0xa60b6c091804b80562dc414880718516⟩,
⟨2659,0x1bd6d6469033a024b08c03e41d60e104001c40b2041,24,0x14c6428c1eb0b9b2a9055f052b96f52de053ec474813009fa02dc00996df2dc05b888000c4c2e045c20a540c5c⟩,
⟨592,0xd64674049621508003ac1c20d806482801220710288090028008,23,0x3264b13161a2c2a0f485ad02501cd211209c614f319b05bc0a7d8ba3230652a06f696df2dc05b888000bde⟩,
⟨592,0x6f5b591a6ece8092c2300f90758384100071,58,0x5cf8c8d088205b81eb025017bc2110aec15632aca0f903d302a6026a53e43a08dd51e4a28d49df921a1486298c490170418985428b81170829e653e866c16fa2dea5bc0a7d8ba305ec15cc47494a818b837b407180132dbe5b8080004fd2dc402dca7a9344267e04c0a0a0663⟩,
⟨113,0x6f5f591a6ece8099c4961180758260120071,21,0x7700e216d87688097085c05b81eb06a625c64bf0474933f09fa004c6f696df2dc05b8880014f5⟩,
⟨592,0x3591a6ece8092c2300f90758384100071,37,0x9212cc258ac9a00d3b00c653e43a08818217a01c490d0a4314ae5604ab3825029e653e817b05732950148827e80b711d2004cb6f96e02dc44000a7a9344267e04c0a0a0663⟩,
⟨592,0x1a6ece8092c2300f90758384100071,36,0xf4a018ca7c87411030290c52b95812ace5c2085e90a31b0c5c085b40d942df80940a6b94e129f40bd82b994a80a4413f405b88e90260004cb6f96e02dc4400033194f5⟩,
⟨592,0xd3767404960f90758384100071,44,0xc61e98a7c87411e4a4efc52197041898295ca8517022afe5590b84153e2a7a5500128134429e653e8b7a96f029f62e8c17b0573267e52a062e052209fa02dc4748130002637b4b6f96e02dc4400033194f5⟩,
⟨2116,0x2000eb07083681b00c906082dc1520a6050024410e040,9,0xc8b2c325984b300a16271833605d18e69⟩,
⟨2336,0x19d012588c03820eb0708324152091,25,0x11c2206240cc3278e7b1c3a5864b0516602cba4b8c5d19183214639a46f696df2dc05b8880010bd2cce59c8b4c969f⟩,
⟨2659,0x1a6ece8092c3200eb07082000e2030,57,0x19919d62d686210e1d29ae5384aee04481cd234ec73a8ba31bac4f004220740028e23a4b820db129e6004c290156725c6428c52b94f500e20b9462e1540195836cc66c06631bda5b7cb70100029504cfc0980bdd2b025c2027e96e2016e36c812800432df05bd4b7814fb⟩,
⟨2994,0x1f00eb04001fc0fa0710340134060005,18,0x68b8ceb109a06645ba94d729c25c106d894f32bb85c206d900432df05bd4b7814fb⟩,
⟨2659,0xd3767404960eb07082000e2030,62,0x5aa167a176446108f49626142e5858b0a8a631bb437589e093c0108834ec73a8740028e1480971938c1746460c474933f00265c106d894f3195836cc66c14a82ace2f7452b958129ea428c734807105ca13f462e15402e1036c812800432df05bd4b7814fb026002dc3318ded2dbe5b80b711000⟩,
⟨2900,0xd6467404960eb070830416e0a90488220098040,24,0x16a846108f4967a2c4c285cb0b161507a42d689c616f029f62e8c8c194a80890428c78e0ded2dbe5b80b711000⟩,
⟨592,0x69bb3a024b0758384100071,59,0x223c4b4139b142e58686210ceb03322d506eb13c01a76211073a8f1c29f2298c73490a30890295c5ee80712bb85604aa00cac2e085c201728db31b6236c812814f529ae5384a798cd82df05bd4b7814fb1746010c474933f026052a062e04fd016e004c6f696df2dc05b888000663⟩,
⟨741,0xf907583841b00c90548280122087,4,0x254839d48000ba3⟩,
⟨1901,0x1a4007582a00e2031,2,0x3a0076d⟩,
⟨2659,0x359219107e83e41d60e106c034014009b,14,0x651147d231e52b0a6114f129e83360b1316152d965858b4e9618⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2900,0x34839d012586441d60e104882000e204d,60,0xcae37684ef0516298626889a10d2b1a7606746eb0a63177e2d9c5c6967f2c3458546ac138c29ae53cca791431230623a4b6e09ce1bda198c6420043295033606c30d902688207499f96fc2dec5bc8ac097082de8428c03480132dbe5b8080002f60ae6317012804fd2dc402dc5c30130⟩,
⟨2919,0x6b2748211e07c83ac1d00e106d03601920c605b828013a09b048823c11a08801d00dc03e019,15,0xd8c4d10c790a144efc64893562d3a5b08b3816711ebc4e3066c03a0⟩,
⟨413,0x1a41ce8092c1d60e104882000e204d,54,0x8de14c21bac067469d8b670b9617605b0060417403a187480e241cf63a005aa0b861ab0535ca798ba3230623a499f8130139c2074642004329503360b7e16f62de45550b8416f4214601a400982f60ae6317012804fd016e39a43318ded2dbe5b80b711000⟩,
⟨413,0xd20e7404960eb0708244100071,50,0x32b89de0a2c37684d114c3277e32646eb162614c65868b0a83d216b606749c614f31746460c4748130139c2074642004329503360b7b16f22b025c20b7a0448214601a400982f60ae6317012804fd016e39a43318ded2dbe5b80b711000⟩,
⟨413,0x67404960eb0708244100071,20,0xa381db43a0019d05ca428c27e8ded2dbe5b80b7110000cc6207405b8c8404a0010ca540cd8⟩,
⟨413,0x33a024b0758384100071,33,0x6cb062801cc600007717d016d802080cc012e01581eb06a6033a5534aa017082dec5bd0b79025018b81488474813001c6004cb6f96e0200013f4b7100b7⟩,
⟨592,0x12583ac1820bc05c02dc14009f048822010e040,7,0x28b07a711e91d0c46e09718ba3⟩,
⟨872,0x67404960eb04001c407a020,64,0x7121fd41b407cd17661f6c5cf8dd61d544a609520740058400dc25c060404a0279897192fc0a4413f4474801326885550afe8e691bda5b7cb7016e2200037688ff90a100e232d0aa000b7174650586228c5c2950198c6d980431486295cac0970829ea53e8659133f02605c08659819d19b05bd4b7814fb⟩,
⟨2077,0x67404960eb04001c404001f,63,0x1ac04528ad913e224083110bb3173e3758755129825481d00161005c006e185407b84b80a4413f447480131bda5b7cb7016e220002ca864115fd1bb447fc85080711968550005b8ba3282c311462e14a80cc636cc0218a4314ae5604b8414f529f432c899f81302e0432cc0ce8cd82dea5bc0a7d8368⟩,
⟨2900,0xd7a092c3bc19e07f03e41d60e006d032417c0b7050027c11c08804381f407802000e8064012005,29,0xe432ce42d685fe0e0b1f9e4a9078e05e60bd01d0018a02c200a840005d180e3196853d465914162a9a5c20b810cb319b05bd4b7814fb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7829fc01d803a007200e001b8036006a00d00198032006200c0017802e005a00b0015802a005200a00138026004a00900118022004200802a1801f003c007400e001b0034006400c0017002c005400a0013002400440080928001e0038006800c001600280048008000e00180028004000600080008000 else 0xf401e403c007700ec01d403a007300e401c0037806e00da01b0035806a00d201a0033806600ca01901f2006300c40184030005f00bc017402e005b00b42d5002c805800ae015802a805400a60148028879700a0013c027004d01da0130025804a009201200238046008a01100210041008000fc01f003d) else (if page<3 then 0x17002d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8b9b052624a404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c0214042008301040204040007f00fc01f403e007b else (if page<4 then 0x1f003dc07b00f501e803cc07900f101e003bc07700ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c401864c9406100c1018002fc05f00bd017802ec05d00b9 else 0x27204e009b8136026a04d00998132026204bc097012d025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd01f803ec07d00f9))) else (if page<8 then (if page<6 then 0x2ec05d40ba017302e405c40b8016f02dc05b40b6016b02d40fc00b4816802ce05980cd016502c8058c0b1016102c00fcc0af815e02ba24140ae015b02b405640ac015702ac05540aa091e02a605480a8814e029a05300a5814a029205200a38146028a05100a181420282050009f813e027a04f009d813a else (if page<7 then 0x37606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681aa035206a00d301a50348068c0d101a10340067c0cf019c033206600cb8196032a065047b0193032406400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e09d205f40be017b02f405e40bc0177 else 0x3f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc)) else (if page<9 then 0x47408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112098f044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc else (if page<10 then 0x4f609e813c827804ee09d813a827404e609c8138827004dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944127824e049a0930125824a049209205088247048c0914122024304840904120023f047c08f411e023b else 0x5760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405240a44148028f051c23c4146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c)))) else (if page<17 then (if page<14 then (if page<12 then 0x5f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e105c80b8c17102e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc else (if page<13 then 0x67a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c20183030506080c0c181030106000bfc17f02fd else 0x6fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e)) else (if page<15 then 0x77e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f else (if page<16 then 0x8000ffc1ff03fd07f60fe81fc83f807ee0fd81fa83f407e40fc41f783ee07da0fb01f583ea07d20fa01f383e607ca0f8c1f103e107c00f7c1ef03dd07b80f6c495085307b40f641eb03d507a80f4c1e903d12e184c9c1e803cf109c0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0 else 0x882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c2010401))) else (if page<20 then (if page<18 then 0x902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a11102218442 else (if page<19 then 0x982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a12102418482 else 0xa02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d04c9827384e609ca139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c2)) else (if page<21 then 0xa7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149429205230a4414844bc852015f8209828f851e0a3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a14102818502 else (if page<22 then 0xb0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ad855a0ab2155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a8815082a08540 else 0xb8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616442c8058f0b1c16342c6058b0b1416242c405870b0c16142c20583))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xc08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b8e17182e285c4 else 0xc86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e18782ae061d0c38186c30d06190c30185c30a86140c26184830886100c1e1838306860c0c16182830486080c0e20743030605) else (if page<26 then 0xd0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca1990331066106d0198032f865e0cba196c32d06590cb0195c32b06550ca8194c32906510ca01938326864c0c96192832486480c8e19183228644 else (if page<27 then 0xd8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a203438686 else 0xe0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c6))) else (if page<31 then (if page<29 then 0xe8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c203838706 else (if page<30 then 0xf0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ab87560a4c1d503a987520ea21d403a7874e0e9a1d303a5874a0e921d203a38746 else 0xf901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e583ca87940f261e483c887900f1e1e383c6878c0f161e283c48788)) else (if page<32 then 0x1010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c9 else (if page<33 then 0x109a2130425884a109221204238846108a2104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a441408251048208c41108211040207c40f081c1036206840c8817102c205440a019b102620484088810101e0644407080d1018202c4050809 else 0x1118222c445076d29f222249900888110e2218442888411062208440888010fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a421441fe0850)))) else (if page<40 then (if page<37 then (if page<35 then 0x119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888d else (if page<36 then 0x12242444488090f121c2434486090b121424244840907120c24104818902120023fc47f08fd11f823ec47d08f911f023dc47a88f411e623bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c42188ce else 0x12a625484a88950129e23c8480894e129a25304a5884f129425248a50948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c1256249c49309251248248c4910307123e247448e091b1234246448c0917122c245448a0913)) else (if page<38 then 0x132626484c88990131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af888e07b006b04ae895c12b625684ac895812ae25584aa8954 else (if page<39 then 0x13a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0b68 else 0x142421101280a10141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d3))) else (if page<43 then (if page<41 then 0x149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e248451b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c2ac0a26144a28905118a221442288020e0a1f143c287450e0a1b1434286450c0a17142c285450a0a13 else (if page<42 then 0x15202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029f853e8a7c14f6295c53d0a7914f0069c53b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905310a6114c0297c52f0a5d14b8296c52d0a5914b0295852a8a5414a629485288a50 else 0x15a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a91)) else (if page<44 then 0x16222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad1 else (if page<45 then 0x16a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac595082716522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a1a722c6058b8b16162a2c505898b12 else 0x17262e485c88b90171e2e385c6865c17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ab8b5616aa2d4c5a90b51)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x17ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba217422e805cf8b9e17382e685cc8b98172e2e585ca8b94 else 0x1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17b62f685ec8bd8) else (if page<49 then 0x18b231605ce8c5718ac315462a0c531a3a31486288c50189e31386268c4c189631286248c48188e31186228c44188631046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a else (if page<50 then 0x1938326c64d0c991930325c64b0c951928324c6490c90191e32346460c8b191432206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a else 0x19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d))) else (if page<54 then (if page<52 then 0x1a3e347868e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf219e233c06778cee19da33b06758cea19d0339c6730ce519c8338c6710ce119c0337c66f0cdd else (if page<53 then 0x1ace35986b28d641ac635886b08d601abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e069b8d331a6434c46980d2f1a5c34b46960d2a1a5234986928d241a4634886908d20 else 0x1b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec0388130033a198c05b8d7a141e35e40218d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d68)) else (if page<55 then 0x1bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d4814f1b50369c6d30da51b48368c6d10da1 else (if page<56 then 0x1c4a38907118e221c42387c70f0e1d1c38386c70d0e181c2e385870a8e141c2638447080e0f1c1c38347060e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa17206fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de1 else 0x1cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c8839087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e26)))) else (if page<63 then (if page<60 then (if page<58 then 0x1d4e3a987528ea41d4647087510ea11d403a7c74f0e9d2e163a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e69 else (if page<59 then 0x1dc63b881c90ee11dc03b7c76f0edd1db83b6c76d0ed91dae5c3476b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d580b947558eaa1d52193c8278ea8 else 0x1e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a1d5478a0f131e243c447880f0f2e1c3c387868f0c1e163c287848f0807ae3c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee4)) else (if page<61 then 0x1ec03d7c7af0f5d03563d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f22 else (if page<62 then 0x1f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c0c2c3dec7bd0f791ef023c07bb8f761eea3dd07b98f721ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f61 else 0x1fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa0))) else (if page<66 then (if page<64 then 0x203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe0 else (if page<65 then 0x20be417882e905c20b6416882c905820ae415882a905420a641488289050209c4134826104b2e2441288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020 else 0x213c09bc84e909b2134426484c1097212c425484a0b192126054084910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c641888309060)) else (if page<67 then 0x21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae124042b485610ab215442a485410a7214c429485210a321444284850109f else (if page<68 then 0x223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de else 0x22bc45748ae115b22b445648ac131f22ae45588aa915422a645488a89150229e45388a6914c229645248a41147228c45148a21143228445048a0113f227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then 0x233c46748ce119b233446648cc0a63232e46588ca9194232646488c89190231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f else 0x23be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3242446888d0919f) else (if page<72 then 0x2434164890c9218242e485890a921424264844908120f12bc2d60907120d2418482c90512092410481c90312052408480c9011201240047fc4210818262e47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e0 else (if page<73 then 0x24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b else 0x25364a6894c9297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b))) else (if page<77 then (if page<75 then 0x25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c else (if page<76 then 0x26384c6c98d131926304c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc else 0x26c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a213430eb04d089a09340267e4cf899e933c26764ce899c9338266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49940ba326464c88990931d)) else (if page<78 then 0x27464e889d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b21363 else (if page<79 then 0x27c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a4 else 0x28465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e4)))) else (if page<86 then (if page<83 then (if page<81 then 0x28c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a129424 else (if page<82 then 0x29465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a329464 else 0x29c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a4)) else (if page<84 then 0x2a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e4 else (if page<85 then 0x2ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca931525 else 0x2b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab31565))) else (if page<89 then (if page<87 then 0x2bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a5 else (if page<88 then 0x2c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e5 else 0x2cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb131625)) else (if page<90 then 0x2d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb331665 else (if page<91 then 0x2dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a5 else 0x2e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e5))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 36, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5860) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5897, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank30625) j)) : ∀ i<5860, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
