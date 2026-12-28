import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x19d0c40030d0315070231bc029e5d01830e0a0730080301b501cb2fda01b0300e020827222d19210d0401c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190403348b01e10f0c03018128100c090230e002cb20510f072907031b02bb019609021f20011e0903378208291304032eea1b02bb166a1f4110080402e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020100804050201af2902050307100f0702030b010205020034e8010131be018602010183010101e0100807040201f008040341050130fe0283302d5330180712330a0104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef03aa080f7a05021001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,563) else (0x33e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233841a40201741060330891b02e07a1711060433847a170a0730060301b718082804032f33fb42025a193007057131e601832718050401c038020501c0300807100f050701061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c010230010310010331a96d4001a0050e0b06110b0717011106010a411c03041016020c01023801031801030808020204040220581e020608020404020101872f34bb0264071110080501cf140d0305018732ff01e003070b78020701a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070204872f8603a909180f11283009022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f060330ff01f00708063b582008043485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a033383224f13291004210802318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a09030909032eab028b30027e4f090810031503050d00,553)) else (if page<3 then (0x30a402ce0408057358070302e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af112001100503318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd022605032d01f72f8502af0401d70a1e08032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080201e01c03120a49060531881f1c0445572907080271018007071206060201872d02a52d32a8045c350803378a04251004032eef02b33d0183201f05030c0901071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e50917280301850408050900,561) else (if page<4 then (0x4a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c142404032d3488713e2e020208070c04140c012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f8502b32008051142285f090233fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301b702d22fa60291520454070333d43003040c1406030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023298370602205049070330a302a33d350e403807033192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f04032f33fb3d7238050401c027020431c61b213807180818080334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c030080705130c050800,603) else (0x2d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d080705080201c01f190703021f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc260918060430b501b1100f091206071909034331d9021c1f061a0a07100a02318a018040200f05035c02fd31d9780f0910170a0707090c02328a0e1808060c17110705041b0c01318a0180370a1621011a080133d1611638040236da250335040301bb140c21040332a55940241b091803180901039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060332d72d02403817190918090301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b707090714050700,602)))) else (if page<8 then (if page<6 then (0x32b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a060201e133842a061c06085009090204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090131e62308187805025a2e901b02bb1662081f41090201f730cf0180103137060201f92f8502b31e0a5808372909023192740c2f1805032d33a402840838410e010207180b04030c090315050407080a0f080719070256232067040304872ee903a728084f060333c6280f06220811070204b52ebb03cf08103f050c2b09012f8602e0351e1b0c48070232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f07022f8602e053081f3a060301c11e020401ef010801bd2001b608120807120e090201da071f030403050202021b060401d60305021008071908035623018703045b34b801a2030501c01f0811040303860d01020712060711080a030187029032d57a3a05042f34b86e0c093106040907060a215827090107070b0231a93001873a0701062408012d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213320050800,614) else (if page<7 then (0x1cf111e030301c038020401e018060111050102d75028060105040612100a017131e62b40010204112709080903100e02338c048a020f07050407050e0a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b10240202061200123c0198030102cb0f0611110818220182090101b4338323082830060231bd460a04018c150a07020335050a090107030c09631401018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c080102ba33bd14532450060133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807030c1217780e0230891b02e010432728070234b97107010502041d080236da0c0c1c040233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d53081820173c050800,620) else (0x180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d21920070413060302de0623100509060302e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a012c30d202e0110208032409010908060116200843120101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c0201e0111060600,410))) else (if page<9 then (0x517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b6231820071806022d31d301b81f09100f3a08670a03019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b0101e019040205050707010a290609060516070201c020100f0306060130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f280821040402a730e6252223100e5808052d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e3217220404018e32201801060f07022d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380810070400,533) else (if page<10 then (0x348301b90206348f01ad020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b52c030534a83501aa110405180703020c0807070301e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f20090117070131e628180f11030409030902328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106070201c0172404110501338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090335bf115a0711020c3a080434a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060501e32d31cf01f8071a0701971107050b0543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e02201906050c081100,590) else (0x420103083802022020020204a201036201032018020230010310100202018d333f03033001031008080301400103200206030120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238070109040061480c0305073507420f0f0b022d33d901d9020510080741090101e0100807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b06022f8602e05b1f09310e070201af14350303019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a8040201972006022d33a95001a80711100f20090333ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd231107051c080800,461))))) else (if page<17 then (if page<14 then (if page<12 then (0x60010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc0309090401040101020b020001cb30f7010b091102013c1f0437370d0103860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080101b7091f080a0e060236ef1008070811060336ef1008071108060336ef1008071207071f08013d432f301907051a08013192740c052a11071911150a0133ef0f071208071917080230a403e102380710060201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702379903041701020c070236fb1b0a170304080708012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d090800,426) else (if page<13 then (0x19d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b0305038c0c41030436da113c030436e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010133b0010132bd01010492010131e601e0020101800b0200,497) else (0x32ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a080435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014002020d0400,413))) else (if page<15 then (0x30a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e020210100202300e020f0400,390) else (if page<16 then (0x31d9023b03032eef03b337400402103002022f85048a02032020020220010310101003016e2f8502bb68582006031b02e00b01971910060233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f3003061b0602348f69671d040336eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d3320180705031108002eea1b01bb01a50a1801b90701318b0307090f08180199080132af01032eef038a20080189050131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012f8501bb01af141d100603318a1c03110c0309041809022eea02fb0a291f0503019f2eea02fb331807117808012eea1b01bb0196193128017709012eef03aa081376050102d22f8502ce050d0a2a1e28610a012eef03aa083e4b05012c01b401f831a60304290713383e0b012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f0302043806012eef03aa085e2b0501500a262604022f8602f01b0f0869062a080104872f8603a9096127060132ae01801f0819480820080103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a10018918100700,567) else (0x20010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e3380061277050233cd01037131e67a030333ae4f02033392023b030333980104329118370303019d2f8603ad022b400602202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a4010110600,402)))) else (if page<20 then (if page<18 then (0x402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407012f02d32f8502e05340280715090132d93303d7280b0617070236e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a1830040213038c0502160204122b09022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040110400,522) else (if page<19 then (0x30a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e016370904013808150300,453) else (0x1c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012f8501b301c01709220e700801308a01c02018031606022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c442030012c1a290a0132a7383128040130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808170400,463))) else (if page<21 then (0x20010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee02032f33d4019a030320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030102e00b080f3810090730090234b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a217092001801018070102bd2f6f2f8502ca081801b108023298710b0520570602702f85028b556b3f11170801712f8602e07a4805025001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb020402eb504f030320200202201808030102d32eab02b32d5b280e11290902348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f26030705130702081801c00303400103200206030133ac30343e04020a08781f230506010180403f1113050240010320040202358f022e200a170304190900,471) else (if page<22 then (0x3285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a08000180010133ac30077004012d32cf01f80711014e070101fb0411074805012905236e4105012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d450303180802020233cf019e030335b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070120010308023e030101ff030e133c190600,397) else (0x1e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b7018024040131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231d9401073040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a050233846b0304300826070101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e021b0400,423)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x32b2010232870102173285018003012fa8018a01c32004170a780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a080130da0c0180052a11031d08022f85028b01c7182009081308011010020101cf102003060f0c0701202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f020634c2550b1f09080f030608110b02400103200202020180601f060b300603338f601f070a0729070330e201ef5a02019c0711072302041801021d0f003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c030306381c0700,504) else (0x34b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f05043191552b400f300a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a2004022fa601e01f120a20661a2209013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203012f8502e06b0f5105020180601f090906290702019d3191018040480810011f0900,513)) else (if page<26 then (0x432eac03ea0303019d2f86039a084805032eef03bb020432880c2f030320200202432ead01b201f8073808182009010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801019e2f85028b5543283f070232ac01804708302106010180400b34031e06012f8502e06b0f341d060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080132ac018047083505030180403f03020418070134881b023c5f200a07022b280850090502018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050230e60180063d0419060235af3c4738040331bc3702b70e2a50301108020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c040432ee1031601f090810200900,547) else (if page<27 then (0x40802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b060132b801037131b1086f04016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f8602ea054a0a264007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a01042eef03b3084f040232b80908460402404002022f8503ea2020210500,408) else (0x33b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c090101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c0904014001023808250300,333)))) else (if page<31 then (if page<29 then (0x32d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c050330d002c42107171106033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c2007013291186818040131fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b8010432d7350e720e050132cf3010018304022e319601c01f19290603339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f329010206504280700,459) else (if page<30 then (0x31d9018f020334a8080187030310010308010301e334dd02043485010433d7018601200402021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd01037131e67a030333ae4f0203019d2f8603bb1f4005020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a0702019d32e002043291183737040302fa21300303019d3390020433de4f07090402300808030131d802e012312f05032f31bc02fc6b0749060230a402a301af0f211906020b06017f191106022f8502e00a180828210731100a0236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b10f012001a10501018731fa10030233ab0104019d329007090189050133c40180280300,455) else (0x1f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad70040201b430a302f210306b0602038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b37703032f34bd026b1005022d35b0020331d90187020334dd0182020334e57a02032f34bd027304030808020208057b07040233a75e020333d70671030401b63383224f0f050333fe010433df010535b20e79030434b9010634a90e7801070140070110010308023e030131d9018708033d050110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4018f2020290600,450))) else (if page<32 then (0x20838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c7087804023397022051040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c0309382c0600,380) else (if page<33 then (0x1f00f03020438060101ff0603073105015b33b301866a0708060433b301866a0906031e070201f00f03021c050201f00f061b04027131d80e0d3e0f110f08047131e66b010e05047131e66b0304052d33b101f001020c06040192020b0109050301f00f020501f106080306050301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c02067131e66b0f09050434b96a010d01070218080301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01866a0f031e060333b301866a0e01051c07080201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090101811e213f04022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e061c4e220e1208022f85028b0180401f20030e0801019e30b208565f0625160911063f050c0e012f86028a019f08191f29070235ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130a302e04a081949060232e15201ff212136103a080235ad010634881b023c7f05034330b701a2021c3f0603018041023c040304e12ed202a6130b1807410f09270b032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c01011008382f0400,585) else (0x2ee902e73f1107090712560901019c32904f030230a103a3020332d5010430a302e043030333ae1837030230a302e052280402019d2f8602f04b0403019d2f8603902b1f0502019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603b2030402bd019d2f8702e24f2810300801019d2f8603bb1f162a060102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c330603019d2f8603bb030402e05b1f0303019d32b810180403318e07090f20091916080332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b070133c43737030235b208061032301e20080201f831ce184f040332ca010433c6010532911837300709060101800103400808030134a217092048380a0631090002df0b073178050102e00b2a0e18600601028e30b71b02d20e0a18120e2216410c01028e30d301ac020201b9200302020317010e0a070f0938301400,500))))) else (if page<40 then (if page<37 then (if page<35 then (0x8102b07110607030e520a0101c0380601052b060201c03b03011c14060231d702e00310080720070431b601f803030f050401a33f070710050331b601f80303120d060302b803152a040501cb380717040432f9093a03061e21070704053f070304090712070201b718290601210f0702019b1c190703170502080a0a0201c0380728080502182006010512010908070a0201c038072e020502101a06010e050531a501b13708101106032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219080332ee08080511191107090f0a470a0d01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a0605012d33eb01800d02200e3b080401804f20090601053208000180010133be02047704012fa002ba3505050e096f080131da350a0e09071256310900,506) else (if page<36 then (0x1e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a2906025c32c901800606730e0310090301fe010e0a0920060235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d0205080101ff020c0a2c050235aa40481e2005025c33c6211f51171e07020401022f33a3020196026401020c090435901b027c0e050534b96b020b0135060336d701061e1f050336d703041e1d0201040801400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010331e6350202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f51506010f60070131b601c03828015f06010e0a11190e0907110802101a070707030d030e52360b00,512) else (0x32f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e81056050306024003015a2eac02e00a11074907032f8602e00a110720290f3a090134b306090840050434b306111030191633080132f102047818050235ad027c030432fb02b0150a20033e0711310a010801030210020201f807050c013006012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a4060819050234ab086521040334ab08066a16050334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b33cf0e01202029161009035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f12060135ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070201fe010e0a0c1a06022d33a901ff0819050334a20f31480f05040199070701071206035c2d33a901807818060434a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e170a370900,540))) else (if page<38 then (0x35af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d07012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05022c5b32cf01f804065b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d060101990707080120060201f807140d0f11060134a20f0e032069060301fb04031e17050234b208204c2616090701039a02060105080404080414080c01010605060709061a06380a00018733c82020018a050103af0102380802020602020201e107110707021a060101800a0140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c00711101709010710690b013801c70513200505071007620b0101e302a42f8502b32d233061080140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150370900,530) else (if page<39 then (0x1fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060135af027a0212060a0219070a0133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003014040020238080201018002060301043902000189702f8502b32d53081f39380a00,474) else (0x1b40101f62ecf019001cf290711480a01150a07020f080a0e03060f0a0c0202e02a05040117010e0901470b01019d2fd502023801c003041f021e020711263a100132a7010431e641102831050101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09203c0700,496)))) else (if page<43 then (if page<41 then (0x1fc030903150f0c070134a2110f20411f060333d8510193041805022c5b32cf01f8071107071109022f8502b301800e32050335820408057b1806035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f072905020218080231ae2601a10e0a07230703030306082b030717080232ee03040e3b050301f103122a11050301c03f020501050c101d030e070302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a26190702010710090202ce040f0f1a18060301fd16290502110960080101f92f8502cb150a090f0828090234a2070e221917060202d3328f100810050233cb0103019d5a2fdd01f908050202a4161019070a15070302b1151102170a17070402a515101905020a10080409050a070210070a0f080502590d0101f72eac018b0284040f090405570a012e338f0818040230f301f9261907050501991629050202180f5109011001b0102f0501031018500a0132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070231d20201be02201f060332ec490e101148400700,570) else (if page<42 then (0x40c0202080870030140200202021e0202041c0202081802021010600301140d021504050f040b0818101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030135b10402082b0f0c1015080a0202060202040438030102a72820080553081305370a0131d240330233050134a50477100402702f85028b556b0f0602020e0202040c0202080802022eab02d30d0a390f210708025b2d33e0450183030507022d35aa030203050233811c4601af0a093802031a0f01300d0135b2047515040235af7c070e04022ff602cf7c0c0905022fd9029010203710062a0801021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a060134c9070f020707190701019c2ee902fd09202048070235af7d0c1208180601318a0180080632050234a70c066a04042f31bc02e70f063b0721010707210c0233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb041103032d33a901f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af018912140c410600,513) else (0x220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e70410400,314))) else (if page<44 then (0x1808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030334e801045b34e60204348e010435b2010533cf019707030333e76719060110060102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060333b20a062b100f090116200a02081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a502025b34e5220180040133a106122a6f050101b530bd02c601406106013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e40080131f0018801b608330e21013f090132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c0701368b072807091906011101112f3f0502110140390612060101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020820470300,432) else (if page<45 then (0x1e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06013201ae0b070a03031009160a02083b0e0101ad100f04433a0601181b03d12e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b040001800101308902ed0e2a1809071117280a012d35a8020334e501045b34b8720303432f1003022d35b002032f34bd0273040335c0423703030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b9010634a906087801070120080101f92eea02fb5b17111f070110010308021e030110010308041c030101f708060a1805011010020231d101fb073509570810490900,443) else (0x1f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060334b70a2a1707080a070201f00e0105410206020f050119040633bc06110416100f0901390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d129087d06012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fa0201de100216270703339d150a090830030c4509012d31cf4001a01c0606181c444c0b00,430))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x1008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703101010030131bd01e0031c0702382f110f0a010180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001031001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331cf01e31b030431f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e01050438404e0800,359) else (0x180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c510400,367)) else (if page<49 then (0x2eef039060030130a302da40084e05012eef01042eac03ad024104012f33ce20403e05017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d3499018003010e1101053b3f060101d001fc020401807c02012105012f35831e621e050102e0150261190501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b277103905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e02570300,371) else (if page<50 then (0x1e01f060338050301ff0603083005030196019a0e110403020b08050196019a0e1107020803080546019a1f07020902131a050a0201e01f03060833023b080133ef01045b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080131e920281001971009201803040e2b0d01070309080429182808011f0908010e0a17011809025b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a0a02319c02ad0718093805021101270b0134c20103135a26030130fc02d30e0a6805023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f08294908060a080106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f0030101805b0200,484) else (0x393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f0603083006020705050806052407021404060b070821070201f10711070702081818400a0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060308353b600800,410)))) else (if page<54 then (if page<52 then (0x1b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b0084043050231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f0104039b01040397080402640500,376) else (if page<53 then (0x1b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04002d35b602013481010133d30101019d32e6020132d00101018801010180010135aa200472040133d010205e04017132a30241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d101f80e081002200f310e0a0134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010135ba05235f040135bf0a1029040232ff0523203f05012e34b7112307070907120e100b010d2320300f050108020e03010804020202020c0301018b33cf050182040201e532fa2b03030d235703022f34bd021c0e0c02043709022d35aa02030808080301100206030110040202020204030101e333cf0e7907016907006f2ee50202592ee30180680400,396) else (0x34fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc010101800101018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020035e1010101e134d50201358d01022d358b02022d3589018003012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b040672100001800101028f5a019e2ee91c02b32d53081f0a011b02e06b03022f8502e00a6104022f8502e02348040252190f030102020c0301702eea02fb530817060232ad181b02ff4b0806026b07020202060202040408030130ff02df6a0303338c02df2a4009077107002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050132eb0e12204905020220203108050101b732eb404906027007000180010102040c03010404086f0400,415))) else (if page<55 then (0x18001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6120f1b2808100180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad0180030133af01fc0d261140060133af01fc0d024431060130a402d20e2a1110240701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090134a301021211051e1b01230a0102e00a084021050134a30e08120f12070721100a0134ff0d12291807050d0f090132a702912a45040234b82a0a390204780700018001010206027704000180010134fe023e4c750500,488) else (if page<56 then (0xf061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b01bb01963105061b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d060502ba100a160a0709050a090316121703070710070809031001d010080a0706032e070a0301a708120906330604029f380705041808050909020f05050f08071b08080806080c02319601f00807180207070212200601060b060302b61e122104045602eb0e01091006040f0707050b030806080205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c03806012105011b1b02b0150a090830080202cb152a0901171a070103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d808120f110807090f090201860c00,517) else (0x180103080802020602020101a004030802100f07032f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de02100803060401e010090305328101e70205020801020409031b01830401d90e05080403410a0231a701de02100b04033e08025f010b019907070802100f1130090231f3018801b60812080707050804030d0b04110704018801b608021f020f0f080301c0032e03045001af11070917060501b728080a04045001a807210f11010e08030106120f28050401910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807060301f10703042105020804030d09020425080301c0310e051c05020a3505040107070901170a021b6b180401d90a03060f090502b0150a09080729031509022202af11010f3f060302c9010802bd01081001b01020010e060402d9200107071006035b32af019f1f3a05040198019f0718023806042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804061001b0300804063e010701af290a03070607070907050312170906010606030703021a040803020c0e021e1a070502840e1122040602d7021e0218050211080201e11707050c050201e019060533090101870800,537))))) else (if page<63 then (if page<60 then (if page<58 then (0x28809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a630030709070308030216043401a50a05132b010c0b022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f170403120a2a0e10050302d9082003050f06130f19050508060a201110060402e120070305308a01c0200804030907080302ca3f070307100106080301d70a1a04040302ca460307110303070301ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e19071308050201af181910040401c02007090f0503200b05070305030708013801a81b04050330070301c020020501af18191004041c140c0309040f070302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238080201870400,478) else (if page<59 then (0x2ee010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a0707050704060202b81f020f08071f07036901d008050a070a0729090402b81f020f0f1a050212090130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509130602029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09050301b7093f0315050202bc010838019f09100f05053801ab0d0b04191007030f052303051901060e0a090f200504190f02061009061907090f070201c31a0a18040301af1120070a050301bd0a160a17050401c0200709010e0a01870800,470) else (0x1e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060202cd050d0a2a05030c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e0105130701366801dd03070711070302a71806010e05030708061b07050301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c1428050213029c0807110403020b04121e0c0207080622081117070202d10806123005032d32fb01c038040432a101be2119040401cd01db070305070f211104060e10019f3b06010707080301f107030410050201f10707050b050201c807180139050301c901076001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707170603070806030e2a10070301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e0604101117030502bf0611020f0811070501e92008030502fa070709071201870700,485))) else (if page<61 then (0x1c0201f030401e0180703020c060101e007090f040401b1040c040b033507022f856b0216042b0901a50a18290b03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d07020f29070806030b0101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d302011b2e2162019a03120a070a490b0110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202b1070831040402b8081021090e060202bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f12050433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b04220701202001870300,525) else (if page<62 then (0x328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b0316070401c103111020040807031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f090107010609080202b13f0306080703060802182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af12062011071008023602b0070e0a1130070301e3028d432ec70830025e019f0f21290c032f850107028f432eac01b301c00505432eac23019001a61a060531f102c61102200504019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f05040107070504090f0c01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e100706031f1a030201091504080302b81807201f02060302e9600301030e060138060107070310010d090101c0201807050c01880700,562) else (0x2101fd020903070e200e240a0102c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac0730030402ba29070908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0102bc1d3807040201e9201803040f060102d9010601e9010601c52018030402fa0e0907050a060102d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700,401)))) else (if page<66 then (if page<64 then (0x400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c140c0321090132fa0105300f04031a080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301cf18020601e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a26018a0b00,446) else (if page<65 then (0x10100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c0201c030201c030020301e010020301e7090c03018d0500,383) else (0x101010030102a42eea1b02d20e2220070301f92eea1b02d20e221907090f0a0140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090102d22eea019e01d008050a1830090201c00f300302041f070202fb0a090f121e060201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e0202301002018f0400,440))) else (if page<67 then (0x2b9010602b4010602b1010602ad010602a81804031130060102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080120200202018731fa020301f72eac038a03033010020233ab070920040101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c03012f851b6f01d60a1820070207140d0f08180602400103019d31f62a0303100103019d329709080402071101061805042f8502d307060b1719070802020602020404180301062219070315060131ef400202103002022f85038a02032020020220101001910400,389) else (if page<68 then (0x200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b080101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c10070102b30428070e03010f080102ca0106051c01110a04060c060a0d01241d020109120109080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc180403113001940700,396) else (0x33ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c06022f85018201d108050a1107080202af010602a81d07030402ab2503080430060132d801e00e0a07052b070101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f0622190710070101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab101008040101f10312132018070701400103200206030131d902cd04182024060201bb061f011e0502018b0201c03d0502040602110a02400103200404030101f103120a40050301b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b5180801970400,422)))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then (0x1fe01180c1d23060101fc03041e1f210601400102040102022002010818020101b90719071906060132b80194040e0a090830080231e946019a150a07020404032d050c0120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e41070131d702e0120302349101031808020233d001045b33ce1f030302b70718030333e801045b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805020708060a1805023499010320010308010334c601103001990500,382) else (0x1e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a090830060260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050146019a150a0306080f26090101e01e01050417060201e01e01050c0f24070101fe01091b1d23019b0700,437)) else (if page<72 then (0x2f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a104001b1b0196019a150a09070301e01f030204083007011b1b1302a404071b01ba01980e0a070a0f2109010309080b03060b040d1c0a0107080603070908180802018b01c31c20030618070104111017030e06020703021c1703020c0802018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327040603060718080302040803018b01ff0603080502060e13170a050301c11e200504010710080102d20e0a070a0708180802018b01c31c20110503040708012805052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030120200202021e02030102040e0a0702083001019f0a0001e01e01050438060101e01e01050c30019e0700,452) else (if page<73 then (0x2ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70930030401b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083001a10400,365) else (0x1ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090102b0010732ab01f8070708122107020201020199070f1220010e0701291001ec030d170409100406090c016f31e04003020838020230100202019d329007090805012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f03020736060240010310020603014001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a704040402041e070202a609050a1e032001a60800,415)))) else (if page<77 then (if page<75 then (0x818200301400102300102041002010e01014e0201fc0104142b0d08013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a171010050202a40a030f2005100701339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e070134e301032d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315182001a90700,396) else (if page<76 then (0x21e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110010302083803011001030220020208182003013001023e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f03061823060110010304202001ad0400,398) else (0xb02a50703040810070302b70302020a0e1111080101fb04111004035b31cf01f906110e0217080201ff0819030c080901b80800060240030101f80304030e310601080103021030030102a4020d062d05012d32ab01f80711050332ab01f80707080210070231d101f80711040402b007070a0e02210701080103022002021010200301020d060a04021d070101ff140e0e12050101ff06020402040e2a0a0501083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020101f906051309050302b007070a07070220080201f80705130a1f060202b7070a07070217090101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03013a01011008020202060202040438030110202001b10400,418))) else (if page<78 then (0x1fe011414190501029d01140a0d1601be070004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff0405080b0520070101fc031216040201fc030319040301ff0301180c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc020121040201f903031e032006014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f107050c070722070101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e070301990707080207070220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f8071404181101b80700,477) else (if page<79 then (0x8010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e03101701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be0900,361) else (0x2d34b202032d34b002030808020201e333ce0f030334aa010502b70708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090010010208010204200201201001c50300,313))))) else (if page<86 then (if page<83 then (if page<81 then (0x100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8102001c90500,334) else (if page<82 then (0x1e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b1180506040134a90e1101050501349c01022d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c01d10400,328) else (0x801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d029132fa0c04025b34b902033385010334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e1040034f301011c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f850102432eac02f0030102022003011801011c0401db0300,330))) else (if page<84 then (0x1ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034e301013381010132d30101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01e70200,319) else (if page<85 then (0x1e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284028d0200,278) else (0x1c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb02a90200,278)))) else (if page<89 then (if page<87 then (0x18f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c602cf0200,280) else (if page<88 then (0x1940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b010101970101019402f90200,278) else (0x6001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b0200019803990200,244))) else (if page<90 then (0x4301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016403c50200,216) else (if page<91 then (0x1533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004703e90200,236) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a302002b36a102002b35f702002b35f502005901012b35c9020001e101012d01b602015901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014333bb0200,164)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5860 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5860, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨94,0x33a024b07582000e2020,71,0x21435503161590132c12580440072086002f0db52ce058348f50f2d1e58472472e11990b6417fc301065b258e0be42b8052311b803ac00a04fb163231a099095281c80372cb5d16bb2d7a3f808f110821ab2325ca8d8d5526084fc86148c42290835586c98d51146629a8aae16e32dba3258b6816cb29ac5344a6a8c951aae32ec98d8d58⟩,
⟨1538,0x67404960eb04001c407801e,86,0x74214242510302843d8bc5065204e03ed813c0f881fb03fa889511e6331c62f89c0205a36d4b38160d23d43cb4796034a0afc472472e0eac233216c82ff8d31258e4b80a5985700a4613ec46e00141ac631a0a6793212ba257607200dcb2d745aecb5e8fe01b7247888410d59192e546c6aa930427e430a462114841aac364c6a88a3314d45570b7194d129aa325498d8d582dba32586ab8cbb2da05b2ca6b005e⟩,
⟨1627,0x9f81d60cf0648280122087,11,0x5968af8103a1bf2427872f8f13299c50349820e40⟩,
⟨1538,0x33a024b07582000e203c,60,0x2e0225c5ec09df11e0333847985870c221808a5994bd0ae0148c27d88dc00285268aec005e17362e2432d8dcb2d745aecb5e8fe02d6e36e48f110821ab2325ca8d8d5526084fc86148c42290835586c98d51146629a8aae16e329a2535464a931b1ab05b7464b0d5719765b40b6594d6⟩,
⟨5860,0x8741fc0f607003681b00d7067031813c096,3,0x47008769670⟩,
⟨5861,0xc805301980b0050024411c088036017009a044,5,0x33806bc2f107928f34⟩,
⟨94,0x19d012583ac100071,80,0x1a283dd835b13b61b0a37e0b5296482c7a57c0b7201911d5e3c50a2a0d8317b02fec66709df11e023cc2c386110b6427f42be89d30d8a18085cd8b890cb601786dc91e2210428cc7200a6a1ab25760aae151b26425b8c9f914d11b265b746148c97192a3258a4d0d571aac372c00a16ba2d763108a4216bd1fc052cca5e94d519765b40b6594d6260835446aa857011b85adc98d8d58⟩,
⟨1538,0x19d112583e41d60d806082dc14009803880dc052005,29,0xeb01d213744d0099b0eca36e40a611e21b6252cca5e94d3260815c08b216c52dc65b3cb6b96d12d9a1e5869892a226d24b1c9700769⟩,
⟨1538,0x92c1d60c90500244100071,52,0xf680ca04cd86d8199e016026e86a30d4a0a08035875d146018083b4813b0f2c005039c96ba127224e884f93f01a623f80a5994bd29a635548b202f90ae0237098d8d582d8a325465d95422dc65b3c6c996d72da25b34951005e26d24b1c9700d51⟩,
⟨1893,0x359224b07e83e41d60e106c03401520a004c024410e018,8,0x1d0413d88bc119d293c534c9821164⟩,
⟨1893,0x24b07583601a00c0050024410e08003880c0030005,53,0x3290fb604f01a507b409c81fd05a08ae2101c527c41b89cb101436d43b296be192a32ec6c98d5111c81ce4174154216242b7830116d72da25b34b6294b3297a0be431988dc1ab028c0aae16e32d9e4a8802f12c725c0266c26e91640ae0534c6aa9369⟩,
⟨1893,0x12583ac1b00c0050024410e08003880c0030005,27,0x2d2041390a317881d944cd84dd29a635542b81164192a32ec5890ade0c045b5cb6896cd25444da496392e02d8a0178a5994bd⟩,
⟨2087,0x4960eb068824410007103400c0032005,18,0x413899b16901644851806f1788459017c85702d9a3254951005e26d24b1c9700cbb⟩,
⟨2361,0x34de08003881a80d004d02480c0010005,8,0x53c20740c58ae22adc56dcb7196cf⟩,
⟨2105,0x92c1d60d8050024410007102800c0032005,36,0x233a30f4a4f8db523b836e441b88391070266c2c8806d29a6459017c85702d9e325465d8d931aa2209c5890ade0c045b5cb6896cd25444da496392e02d8a0178a5994bd⟩,
⟨1893,0x92c1d60d8060028012208704001c4060005,55,0x527c63e080a2c0245e0afa95f01bfc2e285720839169024e441385750a0c140c15607650c6634c4a6794d32608459064a8cbb2ab8364c6a88e3f0e720ba051815422dc65b3c46e0d5816242b7830116d72da25b349511369258e4b80b6294b3297a0be42b8005e⟩,
⟨1893,0x4960eb06c030014009104382000e2005,53,0xf1817f8074072f84ba09b02e280790ae4186214d4037806d0b2213744dc899b10c41d9477d0e3f29a64c106aa91642636546c472073905d028c0aa116e32d9e23706ac0b1215bc1808b6b96d12d9a4a889b492c725c05b14a5994bd05f215c002f0016⟩,
⟨2087,0xd64e5dc4961180758260092041,13,0x57604b8085c156053509f231047f016be29a6459017c8570⟩,
⟨1893,0x12583ac1800a004882000e2005,42,0x368aea09f03100635076529a64c106a88c95197638fc6e596ba104e546c6aa8fe00e720ba051815422dc65b3c46e0d5816242b7830116d72da25b349511369258e4b80b6294b3297a0be42b8005e⟩,
⟨1893,0x92c1d60c00500244100071,19,0x503b296ba104e28c07f00d552da25b34a8d96e32d9e2b7830112a200bc4da496392e0⟩,
⟨2105,0x69bc1d60c105b82a414009104381e00e205a024810003200a,24,0x1e582d0472f8a0318d42e285750ae215c801bc03692c726d24c109cd8d932dae5b44b668c951976004c71f8efa⟩,
⟨2362,0x12583ac1820a004001c40ce05b,28,0x18b024cc67c0db923c431a82cf05a0188032ec982057011b84c6c6ac15d82dc65b3c6c996d72da25b34951005e26d24b1c9700d51⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨426,0x4960eb0500244100071,64,0x263a512c91a81aa1eba59e4afa15e52d365884b00963b2c7058e4b1b8a0318d413e041c893a1df438fc39c81571994066c0098dda273636c4544076516242b783010d31296652f4a6993041aaa459017c857011b85b1464a8cbb2a845b8cb6793211b265b5cb6896cd254401789b492c725c0354498d8d58⟩,
⟨426,0x24b0758244100071,21,0x8620c66266c51809b421021a880d514d311b8356064a8cbb2ab85b8cb6792a200bc4da496392e0⟩,
⟨1538,0x24b0758300100071,17,0x6330d06217451814d31aaa23706ac155c2dc65b3c951005e26d24b1c97001aa⟩,
⟨552,0xce8892c1d60c105b828413009003880dc060020,39,0x1f02e302281c8e17f456f04b609b014d477d003900781ce402d0dcb0028146829183d92d7413d861e91fe233c47107f014d3192a32ecb6896cd2a1c546cb7196cf25444da496392e0⟩,
⟨1587,0x24b07c83ac1c20c906082a4140087,9,0x16391ee03ea49440e4727e03f80982139b⟩,
⟨1893,0x1ac908c02280b404901b8080032005,2,0x820535⟩,
⟨2105,0x4960eb04001c4060020,52,0x106e10e04cd83d909ba13e43b2893a1994066c5890ade0c661ce40ac00131bb436c41140d311fc052cca5e96be29a64c106aa857022c82370b62951b2dc65b3c990931b1ab006a89cd86021b265b5cb6896cd1aa23254951005e26d24b1c9700cbb⟩,
⟨2103,0x4960eb04001c4060018,46,0x41b843813360f6426e84f92d7c15c08b20db126082c4856f06330e72056000a069f29a63f800d508dc1aaa37689cd93212636356035108390c04364c6a88c9519765b5cb6896cd25444da496392e02d8a0178a5994bd⟩,
⟨2103,0x24b07582000e2030,60,0x18d431c8a418b8a099e0f645720bc401e4037803685350a4620dc49d0cca03362c4856f06330e72056000a0dda1b621a7c35108391a623f80a5994bd29a64c106aa82f90ae02370b62951b2dc65b3c990931b1ab006a89cd86021b265b5cb6896cd1aa23254951005e26d24b1c9700cbb⟩,
⟨2105,0x65dc4960eb04001c4092019,40,0x18e42e282678ae4178803c803680131bb414d463511fe1882520ca698d5505f215c0a8d96e32d9e4c8498d939b0c04364cb6b96d12d9a354464a92a200bc4da496392e01976148c46e0d58⟩,
⟨2105,0x4960eb04001c4092019,20,0xb2201b44cd8438085c00501ec96ba10723f808b202f90ae04a8802f1369258e4b800d50837⟩,
⟨2362,0x19d1075826c13009003880c4036018,8,0x85c266c1ec84dd09f24da4b5f14d3⟩,
⟨2666,0x67472ec24b07c83ac1920c105b82400e2031,24,0x26383ebc77d128813721ce44cd840f085c372c1ec96ba1fc0533ca69930426424fc064a92a226d24b1c9700cbb⟩,
⟨94,0x12583ac100071,34,0x39c851e0c6637684cd91fe137429a856f0839127420dc9cd860203544c846c996d72da23254b6692a200bc4c6c6ac11640ae04b1c970136929a632ec6a88d55⟩,
⟨426,0x19d112503e41d60c904801c4062019,45,0xdb901d24cb06da96b0272e3ebc0758efa2510372c00a073907b0266c428075d084821887f014b3297a5af0b5f14d326084e5898d88e411b8326c51b16c52dc65b3cb6b96d12d9a4fc064a92a226d24b1c9700cbb⟩,
⟨1538,0x6c8c49410007c83ac1b00c9054821c0e2030,19,0x1a884a6064b2d3c58e47d78f701df4391c7f01304146c2370990131b193632ec9cb1288⟩,
⟨2103,0x6c8c1d609004302000e2030,14,0x325869f1b94372c7f014d31aaa28d89cb0c9b00bc32ec6c98d51⟩,
⟨426,0x67441d60c904802000e2019,30,0x39c806b0c04004c41b81aa1fc052cca5e8a362d8a0c04aa116e32d9e4e6c9cb005e27e0364cb6b96d12d9a354464a92a226d24b1c9700cbb⟩,
⟨2103,0x1b52d3789281d607101800a403200a,20,0x788155006b0f2c34c47f014b3297a239046e0c9b197628d8b6b96d12d9a5508b7196cf⟩,
⟨2105,0x8003e41d60e106482a4140091,10,0x7b796232d3a37247c592881d0c3f8098213f0⟩,
⟨426,0x197707582000e2048,30,0x41b875d0e7220e484081aa2736364cb6b96d115bc3254b66830125445b14b5e84f92d764b1c970136919765af8a698d511aaa28d89cb005e⟩,
⟨2103,0xda969bf2ec0eb06482000e2029,41,0x82b176c32245c516790cb6427c84096a926560f646c28db5019005303ae87961a625ad451b08dc2636326c00a0dcb2d743f80aa116e32d9e4e6c9cb005e27e0364cb6b96d12d9a354464a8cbb⟩,
⟨988,0x19d107582000e2048,28,0x8480f7030112880e7220dc9f8139b1b265b5cb688ade192a5b3495116c5258e4b809b48cbb1aa228d89cb005e1b965ae80d50fe0⟩,
⟨1538,0x3647a6fce865d84940f907582a40e2048,20,0xc04216c9f81288273605c856f0c95272c239046e0c9b197628d800a0dcb2d743f80b7196dd⟩,
⟨2103,0x6c8c1d60c905482000e2048,63,0x208c5cd8b471712039464b8e4c1bee29d832d906711ee05e86dc89cb2be84cb06c296232d605aa8b268f661f5e391c94412c725c04da4a5994bd299e5b40b6594d626083568b5a8a36272c237007584fb2d7a0f706aa80141df44c6c64d805e1976372cb5d01aa1fc0364c6a8951b2ab856dcb7196dd⟩,
⟨2139,0x1b2307583a01b00a904001c4090030,42,0xee11c90d1018e00bd09cb1b6a4e5ca5e8d551b960058b5e951b2ab823dc6dc91e21b263544982139602e4325cb688add106e53581ee00142d7406a87f016e311c84c6cb6e88dc193632ec51b005e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2362,0x6dfb6460eb04001fc0fa0710340134060005,10,0x67c083f198e2d800d18d31296656dcb7196dd⟩,
⟨2666,0x1b23d4ee5201d60d8054828013a09104001c40d0030,33,0xb8a105642945e2119d1b6a24e85a40df41c7e4c8000a0efa1b963f806b18d73299e4e6c64b96d11b7247886c98d5126084c6c64d8cbb2dba468c9cb005e⟩,
⟨2139,0xd9183ac1b00a904001c4090030,44,0x23cc58f08e4864b02ee1a805350d1410b6468c40888f71b7247889820d5526404c6cb5e951b2ab805c81ee00142d7406a87f016e32dba239046e0c9b146c4e6c64b96d115ba20dca6b0cbb1b2635449cb005e⟩,
⟨2881,0x67404ce11807583641820a9050026010e041,5,0xa5014ec309c7f016bd⟩,
⟨1538,0x36460eb05482000e2048,60,0x27302558b4d8f5b2d4e5aa86c28db501d238fc4cd03d910a021842120db910b647885a0939b02e4359464b8d732da22b7441b86022a365b8c6c996dd258e4b809b494b3297a53589820d5111c8237051b1320272c03ac27d96bd07b8355400a0efa2636326c02f0cbb1b965ae80d50fe0⟩,
⟨2103,0x33a024a07e83e01d60e106c034014009804380ec040005,16,0x1e812d82e305ff233a3bc89ce13962636239046e0c9b197628d827d96bd⟩,
⟨2103,0x3ac1b00a904001c4090031,70,0x2c02640bfe0c702e30df31c303d6c994939d1b7223a86da88372bb05744a94151b2dbe5b8c6c88d921d0c52cca5e94cf2da64c106a888e411b84c8007584fb2d7a0f706aa80141df44c6c64d8e471b965ae87f0067210a0266843092c725c05b349b49081272c427c1ec8424146c01780d50add2da25b5c64b060219765b40b6594d6⟩,
⟨2103,0x1d60a904001c4090031,26,0x53b0910106e42041ec84241aaa28d89cb08dc193601786e596ba03543f801ee0c9619765b40b658add2da25b5c30114d6⟩,
⟨2139,0x1d60d905482000e2048,32,0x1cf005d0608018027e024400d68c2726d235446aa8a36272c237098d8c9b00bc00506e596ba03543f801ee0c9619765b40b658add2da25b5c30114d6⟩,
⟨2320,0x33a024a0a002e816e0a90500270130091043820006e030,8,0xc2017fc4088e78272c239051b16bd⟩,
⟨2320,0x3ac1520a004882000e2048,47,0x46749ce0828169a2d1c6fa11a312205570b718d141b242e247260e86213e196c9b496d3260835446aa96b511b84c809cb03dc1df44c6c64d805e192c32ecb6816cb1c8e2b74b6896d70c0453586e596ba03543f8041b885b⟩,
⟨2678,0x4940f907583841b00c90548298140088,15,0x2530b1c969e1ee03ebc944139b1fc04c1046e13202636326c65d9396⟩,
⟨191,0x1d60a905002000e2048,37,0x1772a363bc8b7180bf1b2429d81ec86a012205b4c6ad0d511aaa237000a03dc1df44c6c64d805e192c32ecb6816cb2d9a391c56e96d12dae1808a6b0dcb2d7406a87f0085b⟩,
⟨191,0xeb05482000e2048,29,0x26500b417182ff83d9233c471084080bf106e325830116d02d96535851b139611b8326c02f0cbb00285ae80d50fe009f65af41ee0d55⟩,
⟨1538,0x67432ec0e10608284130080038810406e005,11,0x994212005a0b8c17fc1ec919e2388420427d96bd⟩,
⟨2103,0xeb05082000e2048,27,0x4003ae96e30e765b7464a8c960c041a88b6816cb29ac28d89cb08dc1936017865d80142d7406a87f004fb2d7a0f706aa80bf⟩,
⟨2139,0x7583801500710208064014005,15,0x550803596e30e765b7464a8c9629343f80a5994bd19765b40b6594d6⟩,
⟨2320,0xd9189281d60710148064014005,20,0x8d819dc6b28100027601ac3ae8fe0296652f49cb08e411b8326c65d8a3601d65508b7196dd⟩,
⟨2998,0xce804001d60e106c032414009d04c021c082021,8,0x1c3057d484f8e401cae1a803411304⟩,
⟨3414,0x36460eb04001c4090030,51,0x4d0cb4d895629e85a9c8f30db51b0a58f04e5864b0c702ed88d1881111c84c806e5939b2ab85b8c47b8db923c44fc056f073b1220216c05f84fb2d7a0f706aa80141fc00c0cb5d01aa1b2635449821396106e4c6cb6e88dc193632ec51b005e⟩,
⟨3414,0x1b2307582000e2048,60,0x12ac47989a1969b2c784de4a7a16a72d5436d46c280e913361fb438108500fe21f2c6ab0db923c44fc06b28ade1ade1cec488139b2dc6364cb6e92c725c04da4a5994bd2608354447208dc26404c6c64d8cbb272c03ac41b885b017e13ecb5e83dc1aaa00507f003032d7406a851b005e⟩,
⟨2998,0x67402000eb07083601920a004c021c082021,3,0x2ed834396bd⟩,
⟨2103,0x1f20eb06c02000e2048,67,0x20d04010bc42b661fb08ce953e0f8817186da099a049c0a203e805dc139626803ce803b2dbe53946dc16e302002ed88f1139b258e4b809b494cf2daa5b40b6593041ab44e5846e131b193632ec6e580eb106e216c56e94d60eba28d802f02aa09f65af41ee0d55060604ec39d96cd2da25b5c6ab00bf00285ae80d50fe0⟩,
⟨3415,0xf807582000e2048,35,0x1a03ce95422dbe5b8c6c88d92299e5b4cb6816cb29ac354447208dc193632ec18180142d7406a87f004fb2d7a0f706aa875d0e765b34b6896d71aac02fc51b005e⟩,
⟨191,0x7582000e2048,21,0x83727e0355c56e96d12dae355842d80bf09f65af41ee001406065ae80d50fe029ac355451b005e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨337,0xce866881f20eb070836015008003880a4032005,58,0x2fc8c7f26384974b3c967d2c1a58f0b1d96392c6e47988d191c9102217fc47b82531b700544144154202761d743bc815b1a6252cca5e94cf2daa5b40b6594d61ab423909900b1901d60ab005f80712736372cb5d0fe023c41808b5d88dc146c355498213962636326c02f0cbb⟩,
⟨426,0x3757a9dce866881f20eb070828013e08003881a007c030,34,0x35008400c965820b00960d2c7858e0b1b91e6234620449b493041aaa239046e0a3626404e6c6e596ba2d763f80b6b96d12ab85b8c8e4931b193632ec9cb005e⟩,
⟨337,0x67433440f907583841b00a804001c4032005,52,0xb3c27842b309ac1336132c26b87ed00721d9438108500ce41fc43e581aa0bfe094c47b95d82a3636e4b7196d11a225b3cb66873b02a24b1c97013691fc035684720b1901d60ab005f807123c41808b5d88dc146c355498213962636326c02f0cbb⟩,
⟨426,0x1a6fce866882000fe07582a414008003880c4032005,43,0x3614b55019b1eb6333c8e4890c0bfe1d9412995d82a365b5c6dc96e32da25b3cb6693041aa2355447208dc264003ac15600bf00e23be898d8c9b197619c89cb0e3f07b2109051b005e1b965ae8b5d8fe0⟩,
⟨988,0x9282000eb07083201520a004f824410e006,23,0x473c81681d12c1a58dcb2391e61eb6468c72e11c91d5839e09b494bd26084c809cb0efa2636326c65d8e3f⟩,
⟨426,0xce866882000fe075838415208003880c4032005,37,0x4950aae094425b05ff07b8224c4cd01aa07b22140339085410c2109096392e026d2356858c801601d60ab005f80711b965ae87f006022d76237064d8cbb272c28d802f0d55⟩,
⟨1529,0x67433440fe0758278100071018006402800a,36,0x5d61f403fd06310c701268311155a2a5257486dc05572a325454a8d861004a212d834405ff1a625b54b6816cb29ac35686aa88e411b8326c65d8a3600bc2c6415600bf⟩,
⟨2103,0x2320fe07582000e2050018008003200a,28,0x5e418c441908341a2630e0aad15b41b705b8c2ab95192a305454a8d8d312daa5b40b6594d61ab428d846e0c9b00bc32ec58c80bf⟩,
⟨300,0x6f5b3440f9075838417c0a004802000e205601f00c0040005,36,0x2d4c46d8a7a16381b6847984e589d3102218e00960d132dc65334b6a96d02d9653589820d5a1aaa239046e0a3626404c6c64d8cbb16324e6c9cb005e08700f64b5d80bf⟩,
⟨189,0x6f5c1f80eb04001fc0e20680180080022005,13,0x830017a34c496392e026d228d846e0c9b00bc32ec21c00bf⟩,
⟨189,0x33a19a207c83ac1c20d804001c4032005,65,0xd14268c17e805e8dad23ae46d481696a62c1a58f0b1c163723cc0e804e589d3102202340b1955c2a1c04b01240837014210e01ec86a007b8472475606280bf206a80a891e20c04533cb6a96d02d9653589820d5511c8237051b13202636326c65d8b19002c03ac15600bf00e24e6c9cb005e1b965ae8b5d8fe0⟩,
⟨300,0x33a39a207583601520a004001fc0e2030,33,0x99b107018c421c068407b229a84088d5511c85ae8b5d955c2dc65b3c58916d72da25b349511369258e4b80b6280bf296652f447b88dc193632ec51b005e⟩,
⟨300,0x33a39a207c83ac1b00a004001c4032005,42,0x2cf09e10acc135c4d608930eca00e44cd88500ce4218809608f71b7247887f01304272c4c6c47208dc193632ec51b02ac017e546caec16e32d9e1ce448816d72da25b349511369258e4b80038805e⟩,
⟨189,0x19a207c83ac1c20d804001c4032005,19,0x61c8cf108102585570a8d96e32d9e4a8805e92c725c04da46aa8a36272c326c02f0cbb⟩,
⟨300,0x66eb346118070830414203801b8064010005,5,0x4b60bfa00e48e206a2⟩,
⟨337,0x3346100075828010007f0388080032005,42,0xb1e11e62d544de46c28c370336472466785fd121812d83b280391fc0534c9820d5111c8237051b13202636326c65d939600bc0ab005f80712dae5b44b66951b2bb05b8cb6792a22d7a4da496392e0⟩,
⟨426,0x353a10007583841b00a004f82000e2051,15,0x59d46460dc523a631c85c50ae417883f809cb131b1936017865d80bf⟩,
⟨189,0x7c83ac1c20d804001c4032005,51,0x58f0b5511e628404de441801aa23922d202fe89390a0c19c80a88db923c404b0589151b2dae5b8cb6896cf2d9a4a88b6296bd017a4e6c69892c725c04da4a5994bd299a5340a69930411c8237051b13202636326c65d939600bc0ab005f8071⟩,
⟨337,0x10007c83ac1b008003880c0032005,78,0xa1210a2168e17e072d8e5612741a803410d850c9657d0b5316702c1a4cc0b1e163b2c7058dc87391e62d3658b48d18806102235449900b19192e2c48a4d14b3297a358c63414cf2ab8473847b8db923c4013c98213961df4216c7560dcb2d745aec7f005ff04a6546cb7196dd192c5b40b6594d611c8237051b16bd055802fc0388d5501d6535064a80bd2636326c02f0cbb⟩,
⟨337,0x8003e41d60d804001c4032005,56,0x2d543d6c6c28e3f01ca0f64428042402a24b1c9701369296652f4a678d5a1aa24c808e705ff04a6546c07588f71b72478802796e311c8355415600bf26084e58b6e8c962da05b2ca6b08dc1df4372cb5d16bb2d7a535064a8fe02636326c65d885b017a01c451b005e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨79,0x3e41d60d804001c4032005,66,0x9158f5d1dde5884b168806299603940ee0e3f13960f646da80a32744054477d08f7239c372c6dc85ff2d74478812996bb009e546cb5e96e329a82c48b6e885b192a3258a4d00bd055803ac96392e026d23f80a5994bd299e5b40b6594d6260835686aa88e411b828d8990131b193632ec9cb005e163202fc00b0071⟩,
⟨163,0x1a6fcbb04001d60d8054828010007f03e81c40d0030,28,0x14d41a181ec81aa087018e041809cb1b6e34c4a698d5511c802fcb5d0c952dae5b44b66955c2dc65b3c47b88dc193632ec51b005e⟩,
⟨189,0x34de0f907583601820b705001f00f0037,19,0x25589cc11e62d3658f0b5396aa26f236146da930426405b3c9cd8c9519765b5cb6896cd⟩,
⟨163,0x3e41d60d805002000e2005,46,0x4cd88ee10c43328051819b017a36e48f10d312608354446e131b193613e4b5f14d32736325465d93962bb02c48b6b96d12d9a5b14a5994bd0e72056caa116e32d9e4a889b492c725c002fc51b005e2d7a13ec0278d55⟩,
⟨79,0x1f20eb06c02000e2005,30,0x3e0229055213901ec919e21021a88051950e2dc63254b6792a22d7a13ec27c804f00e24b1c970136919765af8a698d55146c4e5802f00bf⟩,
⟨79,0xf90758360100071,66,0x24c09bf0a6a3604283021726a417f44ab11c923cc468c8cf05c404b0272c47b95d12a5e546c0fe939b1b6a36e4b7196d10558000064a96cf2d9a0c04951135c2d7a4cb027c96bb2d5e5a8cb1d96a92d3a5ae86e480140026013c96392e026d23f80a6696be29a64c106aa8a3611b84c8098d8c9b19764e5802f00bf⟩,
⟨163,0x7c03ac100071,72,0x17542d805710cf8168e36e46fa0a85273a333473c03dc1c7e066c5368db51de417fc12980eb0c04005877d001405583784b5d04fb2d761cecb5e82e829a80c14b6696d12b6e5570aa1151b192c5b5cb6f96e31a12364c6c88d9226d23f80a5994bd299e5b4cb6816cb29ac4c106ad0d511aaa239046e0a3626404c6c64d8cbb272c017858c80bf⟩,
⟨229,0x19a2ca403c01d60d904c0124082038,17,0xc401924155c12482ac0d0e13ec65d8b19184e0c0c07781ad2d7c534c00a0fe0⟩,
⟨337,0x19760758280100071,67,0x266c43103130b9a1390308008800da1a182fe8aea07b838fc39c82e8162455b8aae15422a505b5c1ec8c4027365b8cb6880d518d43254b6796cd25445b14b5e80e501de06b400b0dcb00280c0cb5d0d31258e4b809b48fe0296652f4b5f14d3260835686a88d55272c239046e0c9b197628d802f0b19017e309c02780a3⟩,
⟨426,0x32ee0f907583641820b704c01e0092041,30,0x8ab11d9239245a42fe85c4042e0970a8d939b2dc60ab06350c952d9e0c0495116bd09f25aec96392e026d23f8065d96be29a64c109900c27⟩,
⟨79,0x3ac100071,31,0xf6484080d5192a4a88b5e80e500280544b5d01aa184e013c05180bf11c84c6c46e0c9b272c28d802f0d551aa234c496392e026d23f8065d8d5a⟩,
⟨94,0x33a397607c83ac1b2071,48,0x15d438fc3510739043014781ec88dc00da0ab04cd80de033a13e04dc8b1215bc546c6a716d718804fc08a816e32da231a864a96cf2d9a4a88b628d31258e4b809b494b3297a534c65d9304009e366861383030028372cb5d0fe0⟩,
⟨163,0xf907583841b40d9050027c0e2040,20,0x1b7235508e68d8514445b74b529637289c51b8a2b14cf260836fc0278a3329aa31a86cd0cbb⟩,
⟨191,0x6740496118075838013007102c0124010005,20,0x11b8252857616e300a85b745890c29192c5268a5994bd29a032ecb6816cb29ac2c64a420c42⟩,
⟨163,0xcbb092c1f20eb06c82600e2049,25,0xa3238802fc5198a3b0bfe324863505d32908535465d8d5a1b34309c2e301ad00283f8015604fb2d7a017818196ba⟩,
⟨163,0x65d81f20eb06c82600e2049,10,0x728984272c28d80518d5a009e5ae8b5e805e⟩,
⟨337,0x33a00f90758364132071,20,0x1b084c6c5348a6819364e5851b1484185c30ec64c8c96228e454065d96d02d9653580278d9a⟩,
⟨413,0x32ec24a07c83ac1b2071,37,0xbd617dc3258b6c810501c23610a8d931b11b803ec2808a6914d027304c20d4d19364e5851b0cbb2da05b2ca6b004f1b34309c07605c6035a0050b5d0fe009f60544b5e805e⟩,
⟨426,0x34da0f907083681b2048,4,0x2da22b74a3793f0⟩,
⟨94,0x197607c83ac1b2071,16,0x15ba4fc8b688c29192e06a86211484033a028c0a8805e19765b40b6594d6⟩,
⟨94,0x7c83ac1b2071,16,0x1a9c520cb688c6a2d9a4a88b5e96bb00bc4b1c970136929a632ec0278d9a⟩,
⟨163,0x12503e41d6071,44,0x12ac4e608f3169b2c785a9cb55139e26f253d06d691e202e40050b5d16bb2d7a535064b16cd1b085b4498d88dc26ae29a453409841a9c353464d9396146c3f8065d96d52da05b2ca6b13041b7e013c6cd005e⟩,
⟨337,0x1bd7d7a69bb3a194813383f81f20f607582800e2041,34,0x4a50f031d801cecb4f014d26a45b7ca7a14e51b5a36e4a6796d52da05b2ca6b13041b7e017800a0dcb1fc05210a6880a314d02164534804f11b84c8498d951b⟩,
⟨413,0x10007f83f41f20eb070836016e09d,6,0xb4d96a7263e46d4a7a1321⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨476,0x1bd7d7a69bb3a194813383e41d60e105f82800e2041,40,0x1c123814722094a1e061cec0a696df29ca36d40ce85c60ba617fc8e5015112ac4da4a6796d02d9653589820dbf00bc459000a0dcb1fc05af4a4214d1014629a042c804f11b84c8498d951b⟩,
⟨1529,0xd9169bb29010007f83e41d60e106d03601800be05b82800fc07c,25,0x10e828ca3abc78a01ab28943ea068a134426a436b0b4d96ad2d604e1499d14ce29a05b40b6594d60028372c7f01321⟩,
⟨337,0xdebec8b4dd9d0ca4099c1f20eb07082800e2041,44,0x1d802528b550f0329101ceca2c814d28945b7c99814e502a236b46dc85f903b8533ca6694d02daa5b40b6594d6260836fc02f00141b963f80a688a8814d02164534804f1860521062100a311b84c8498d951b⟩,
⟨337,0xdebec8b591a6ece865204ce0f907583840e2041,6,0x6ac9084224a0544a8d80a3⟩,
⟨337,0x6c8b591a6ece865204ce0f907583840e2041,25,0x11cb0bfe5aac2e996990b8c4c7c0ce94f41b7036d00a8932126365b54b6816cb29ac36fc02f00a32d7a29a0534804f⟩,
⟨413,0x33a024b08003fc1fa0f907583841b00b7,11,0x472c2ff96ab0ba65a642e3131f033a4c84b5e94f4⟩,
⟨476,0x1f908003fc1fa0f907583841b409b,14,0x8ea945922ca52208db16a62c0c5a68b4c969e26d25334a6814f4⟩,
⟨1529,0x3fc1e008003fc1d60e106e036013e09b,4,0x191c45d08ee0cbb⟩,
⟨1530,0xdeb6c8b4dd9d0133092c2000f907583841b00c005c01f80f8005,49,0x1125233a06ac9de9288284c4874a1790b52706469886991a4236e45942fc96792d564c38b1b16062d525a9cb5296aa29105164a250d14268e36b096392e026d252cca6694ce29a053d00ce81dc1b7036d0b6a96d02d965358a421164⟩,
⟨1530,0x6f5b645a6ece809981f20eb07081c4082005,52,0x2a460280a9e83dd051001a40d595f50f3a04ec15516aa0e7613ec9bb927922604d582fd08d1033a5b7ca7a14e51b7036d0b7192c725c0533ca6694d02daa5b40b6594d61ab436fc02f02f90ae05af4a688a8814d02164534804f1860521062100a3⟩,
⟨1611,0x1bd7d7a67432ec26612586401d60e104c01c406e030,13,0xdfb210839004a5016d29a04c1000a0dcb2d743f80a87151b⟩,
⟨1611,0x6f5f6459d0cbb09984621f807f83e41e80eb07081c406e030,18,0xa250ed5268e4494898064b2bea5800b6816cb29ac372cb5d0fe01860521062100a3⟩,
⟨1611,0x1bd7d9169033a197613303fc1fa0f907583840e2030,25,0x144a268e51649ab148826ee5aa832588d103b80674a7a12c725c05334a6816d02d9653586df804f00bc4590a4200a3⟩,
⟨2054,0xd916a733a194813308c01f20eb07082a40e2041,39,0xcc15483fc21540f447070f561c8844940d58add251034506d61279299e5340b6816cb29ac4c106df805e05f215c06e594841510028c534085914d2013ca8705fa2d9a00507f0169e⟩,
⟨2103,0xdebed435399a2cbb09981f20eb07081c4082029,23,0x41c827d83d915ba01a446a80c802b61e740a694d600bc0be42b800142d743f80a6896cd014621640279542⟩,
⟨2104,0x3645ac7ce806601f20e106d02a4132087,3,0x38487221125⟩,
⟨2054,0x6c8b5399d0cbb09981f20eb07082a40e2041,28,0x21420e4842051402da13ec41c1600100c5340b6816cb29ac36fc6e596bd290831080518859009e5438a8d85fa2d9a0050b5d0fe0⟩,
⟨337,0x3645ac8d4e67432ec0f907583840e2041,25,0x64b1b7236d4a7296df106e1cec40305fa02a2533cb6816cb29ac0050b5d0fe02d7a5344b6680a314d02164534804f⟩,
⟨1530,0x67432ec11808803fc1fa0f907583841a0098038810406e029,23,0x17fc8e1025121080aa8075816d09f6534017c857000285ae87f016bd2908216498d819d014601786df804f⟩,
⟨1530,0x35399d0cbb04a023011007f83f41f20eb07081c4082029,28,0x1eac391475891250bf44f9456e815b26d25340a6b11640028372cb5d0fe029084c6c468819d00bc36fc02792c725c05344b6680a3⟩,
⟨1611,0x67404cc24b08803e80e204902080c0022005,6,0x1982a907f8111817c8570⟩,
⟨337,0x1ac8d4e67432ec0f907583840e2041,47,0x58048b295f0233a47081e890aa1c7e42101ec864b15ba4a209a792790e7617e898d81dc033a53d0aa1151b2a1c36e46da96e32dba0544534885914d04da4a6814d6260836fc027805e22c800506e596ba1fc0521005196cd⟩,
⟨2054,0x33a026612583e41d60e10608244110087,8,0x23e40f44855044629a04c10a4211ff⟩,
⟨2103,0x37afa6ece865d84cc0f907583841900900388124080030,25,0x77901a0283439d89fb02da34c4a6816d02d9653586ad005e22c80050b5d0fe0290847fc51994d501465438aa103d9⟩,
⟨2103,0x1bd7d3767432ec26607c83ac1c20c804801c4092040,7,0x10b041b83d9258e4b80a6880a3⟩,
⟨2103,0x6f5f5399d0cbb09981f20eb07083200e2040,27,0x1de4034887b0e7613ec71f8e3e100c20dc56e8d312da05b2ca6b0d5a05f215c005180141b965ae87f016bd14665354b669542⟩,
⟨2103,0x37afa9cce865d84cc0f907583840e2040,23,0x11180b683dd0e9e47c843d873b27ca18cc41b950e29a0366800a0dcb2d743f80a4211ff14665354b6680a3⟩,
⟨2104,0x6eab5399d0ca409981f20eb0708304122071,28,0x2ad8550001f006915d821ec39d8d1315ba13ec71f8e401c7c0b6040314d029ac356817c85700028372c7f016bd1884028cb6696dd⟩,
⟨53,0x1a6ece809984960eb05b02a00fa0710340044010005,30,0x195007d05d600d441889962b665430ae2953e2a8054f4a9e013b01a01cec69882f90ae031084dd8d541a72013c22194d008584b1c97014d1⟩,
⟨2112,0x3755a9cce809984960eb06402d812007d0388100022005,25,0x2490aae148c29a00eb0d4013984fd80350552344c56e96d02d9653586ad02f90ae03108b6e88d1258e4b80a6896cd⟩,
⟨53,0x1a9cce865d84cc0f907583840e2040,39,0xd4031879d0e762850319884007b220e08f10db82dbe3550a7296dd1b685b8c41b94cf2d7c534cb6a96d02d96535802f00141b965ae87f00a2423fe28cca6a80a32d9a36fc0279304⟩,
⟨1949,0x37adba907f03f0102071,3,0x35506dc0db4⟩,
⟨2103,0x1bab07f03f0102071,3,0x35506dc8db5⟩,
⟨333,0x1bd7da869b84960eb05401c406e005,4,0x29a21ec39d94d1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨337,0xd646a733a197607c83ac1c2071,37,0x94a0c6627ec0a696df18605394b6e88372a361e748f1131b11b800d451211ff14660544a6794d52daa5b40b6594d6260836fc027805e0028372cb5d0fe02908310805196cd⟩,
⟨2104,0x6a733a024b075838019007d038810006e005,22,0x39d814c13f621e4589094a15ba52cca5e96cd293430a462114842a365b8cb6e8c9619765b40b6594d6⟩,
⟨332,0x1a6e12583ac1c00a803e81c406e005,12,0xf38053043d873b296652f4a4d0c9619765b40b6594d6⟩,
⟨332,0x1a9cce865d81f20eb0700304140071,38,0x21603d902da41f84fd814c1070234498d91e2106e36d451212c725c053409820dbf009e017800a16ba1fc05344b668c2918845210a8716e32dba325865d96d02d96535854400a3⟩,
⟨332,0xd646a733a197607c83ac182071,30,0x19805a085835641ec84fb2104448c351014c258e4b80a6800142d743f80b5e94d12d9a028ca87151b2dc65b7464b015119765b40b6594d6⟩,
⟨1327,0xd646a733a197607c83ac130071,42,0xb6931b0a5e3c0c56e92790210216c28a04fb29a04c106df8d9a00bc0be42b800141b965ae87f016bd18523108a4200a32a1c546cb7196dd192c054465d96d02d96535842c8a3302985354b66804f⟩,
⟨51,0x1ac8d4e67432ec26607c83ac120071,40,0x2d3c39349a792880e760af056e80330c960ff01ec94d0260836fc02f00a30028372cb5d0fe02a1c5b8c42c94f41b6a29a0519814c29aa5b3402796dd192c054465d96d02d965358898052f⟩,
⟨51,0xd646a733a197613303e41d6071,54,0x92e8dfb2d00356c7070fa61d3a3b548380e3e006652cca5e94cf29a04c106ad005e1b965ae87f01130219e2f885f28bfb1ab853d06da91641b7e36e453496dd14d028cc0a614d52d9a013c6340d9a2db83258614815119763108a4200a32da05b2ca6b052f⟩,
⟨51,0x6b235399d0cbb03e41d6071,44,0x2d365a9c9a90d5d2674362498d803317c42f945fd8d5c226014bca7a0db91b6a29a45340a3302985b74b6e0c2918d032580a894cf299a5340a6a8cbb2da05b2ca6b0dbf009e366802f11642908310805196cd⟩,
⟨332,0x3757a6ece803f41f20eb07082dc140071,9,0xdb914d2067451213041b7e013c02f00a3⟩,
⟨332,0x1babd3767401f20eb07082dc140071,10,0x51991e214d020dc6da814c29aa4c10027805e⟩,
⟨337,0x6a733a197607c83ac132071,41,0x14881c065164722144b0e7635702fd14f41b7236d45348a68006a4c6c0a6112522605334a680dbf009e36688b20dcb2d743f80a4200a32d9a35cc64b8cbb2db85438a8d95422dc65b74b6b8033⟩,
⟨53,0x6a733a197613303e41d6071,36,0x20fa421039d8add02da01ac0bf0859006a52cca5e94d029ac4c1002782f90ae0028c00a16ba1fc05b3464b8cbb1aca35cca87151b2a845b8cb6e96d7006613ec0a896bd⟩,
⟨51,0x35399d0cbb03e41d6071,20,0x210826000a605232636237001a84fb02a2546cb7196dd192e5b5c01994d12d9a32ec05196bd⟩,
⟨53,0xd64e9bb3a026707c83ac130071,16,0x210826000a614d10146325c65d951b2dc65b74b6b931b0a46237027d96bd⟩,
⟨337,0x37af9d0133892c1d60e105082600e2005,7,0x59442e8653210847fc35108dc⟩,
⟨363,0xce865d84ce0f90758260120071,34,0x3198653080c103c42c8ade02d61d9406a06a007b253406ad004f1b963108a8d852311b813ecb5e803502a25b8cb6e96d7192e5b440198cbb00285ae87f000a3⟩,
⟨1327,0xdd5e9bc1f20eb06082dc140071,8,0x1b6e20dc6d891e22608013c02f00a3⟩,
⟨109,0xd4ee9bf3a194807c83ac1520a004c02440e2038,37,0x1cf1cb82d202ff84d815c40948079006d0a6a0ab056f0e3f107236fc027805e1b960058a420c971976546cb7196dd2dae5b44075806f00283f8017c85701884028c27d96bd⟩,
⟨463,0x69bf48024b07582a00e2019,3,0x146839d087c⟩,
⟨53,0x67432ec26707c83ac130071,33,0x19d1b7236d45348a68131e073c036852f02d6054401a8523263623709b48dbf009e017800a16ba1fc026ec0518c9719765b8cb6e96d72da200cc27d96bd⟩,
⟨109,0x26612586442000eb07083601a00a0,4,0x23ea5804afa95f0⟩,
⟨363,0xce865d81f20eb0648280130071,33,0x98f085818cc203040f10b205b422303dd00da4f9496392e026d253406df804f00bc00506e596ba1fc026ec0518c9719765438b7196dd2dae5b440198035⟩,
⟨413,0x35939d0cbb09984960eb06402600e2011,23,0x2b78a68850f085821c40b683e6088c4b1c97014d0009e0050b5d0fe018845438a8d96e32dba5b5c27d96bd⟩,
⟨1295,0x1a6f133092c1d60c80388168032005,4,0x15bc01b817c8570⟩,
⟨1530,0x1ac9d37092c1d60c805401c4032005,17,0x690e7621ec68412c725c04da4a5994bd05f215c06b28d732a845b8cb6e96d7⟩,
⟨363,0x67432ec0f90758280130071,27,0xf440368e3f215417e828783d9033a05aca6813041b7e013c02f00141b965ae87f00c420146325cb688033197613ecb5e8035⟩,
⟨53,0x33a197607c83ac130071,27,0x263c216085902da0f6484211ff02d600d496392e026d2534002780142d743f804dd80a3192e32eca8716e32dba5b5cb688033⟩,
⟨363,0x33a00eb04c81c4062011,5,0x9fb080c103c42c804f⟩,
⟨413,0x6b273a00f907582640e205002000a0022005,39,0x1ffc3f68cca0e04066c41880cd1a722b786840db1142a263c39d073b1a624b1c97014b3297a4c106df804f00bc266c4dd80a326d235946b995b72dc65b74b6b9125192e32ec0b589fb⟩,
⟨411,0xdebe9bc10207d03881a80d005002480c004e005,6,0x3788cca1062066c69c95b7⟩,
⟨411,0xd4ee9bc4cc0f9075832017007103400c004e02400a0044010005,26,0x1b93db269650786da819b282650985a40b2d01282b786988d5a1b7e013c02f0c9719765b8cb6e96d72da2110c05194d0⟩,
⟨1030,0x133092c2000f907583841b40d80648280132087,7,0x3d587588e4527ca4da4a681164⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨411,0x6a774df9d013303e41d60c804c81c4022005,27,0x66c2428271018004ec0ce864b05522c4856f14b3297a0be42b80d651ae65438aa116e32dba5b5cb6891300886028ca68016b⟩,
⟨413,0xd64e7401f20eb054826410e071,28,0x289651646ae14f4291036e46da8e0314d229a072209fb299a53406df804f1b344590a4200a31ae65b70b6e96d72260449464b8cbb⟩,
⟨332,0x6a773a026607c83ac1900a804c81c4022005,21,0xd00298066c0b580a32a845b8cb6e9125192e32ec6840d651ae64da496392e0296652f4b6b96d1⟩,
⟨332,0x33a197613303e41d6071,22,0x71f03d307b205302030dbf009e017800a1484014644c08928c971976067401a96d10066372cb5d0fe0⟩,
⟨363,0xd6483e41d60da06402dc1500a004c822010e071,18,0x92e93322cfe38086371369296652f4a678d5a1b7e013c02f11640146325c65d9130⟩,
⟨411,0x11803e41d60da06402dc150071,10,0x92e93322d0052cca5e94cf1ab436fc027805e⟩,
⟨363,0x1af6d64e6881f20eb06d032016e0a8050026410e071,27,0x43b4b4c91d7266044b4a26116509e03b547d416062c00066c725016b26d23f806df804f00bc45900518c971976156c8980eaa⟩,
⟨411,0x35921fc0fc03e41e80eb06d02dc132071,16,0x28b25220a258837225a4c7ca6694d01b7e013c02f0c9719765b74b6b9130⟩,
⟨51,0x19d0cbb03e41d6071,42,0xa328eea289820dca64945d29e8066c999169e1c0657ec7588e451da005ac98d814c033a449489800352dba325cb6b96d1006630c462114842d7a4da4a678cbb1b7e013c02f11640146372cb5d0fe0⟩,
⟨53,0xd3788c01f20eb06d02dc132071,23,0x5194a47944b106e5324a2e94f403364cc8b5816aa2d3c533ca6714d01b7e013c02f16cf192a32ecb6896cd⟩,
⟨53,0x65d81f20eb06d02dc132071,26,0x215016e07b214bc7228e441c7c44587a19606006a3aa88b200a30028372cb5d0fe02d9e3254951003326d24b1c9700cbb⟩,
⟨332,0x65d84620f90758368132071,33,0x2920e722c487220e3e05b02b787010eb1222c5818a5994bd00bc45900518dcb2d743f80b628c9519765b5cb6896cd25444da496392e02260235001a8033⟩,
⟨363,0x19d112583ac13208904381c40d0037,5,0x7390524391071f02d8⟩,
⟨363,0x65d81f20eb06d0280132071,58,0xa2c91d50bf236e46da8a6314d229a05180b180e720a4815483d92c0242a8afd8f561c2205ac5890ade080c52cca5e94cf29a036fc027805e22c80be42b800a31b965ae87f016c52d9e35bc64a8cbb2db85b5cb6896cd25444da496392e02636235001a80332cf45aa8b58014c⟩,
⟨53,0x32ec0f90758368132071,34,0x9041383291046dc6dc8db52c6a29a453416051460447888b112202d65ac0b55014c006a5334a6714d01b7e013c8b200a32d9e3254951003326d24b1c9700cbb⟩,
⟨332,0x67444600f9075836c132071,21,0xa68146036d4891118a18fe5aa8b3d14cd1b7e013c02f116401465b3c64a92a226d24b1c9700cbb⟩,
⟨363,0x33a20f9075836c180071,16,0xb4e36e46da8a6914d028c06df804f0ae0459005196cf25444da496392e0⟩,
⟨53,0x197607c83ac132071,22,0x86b8fa623d244880b5963c029800d48980fe0260836fc027805e01463254951003326d24b1c9700cbb⟩,
⟨332,0x32ec0f9075836c140071,26,0x287931b0c6614bc00a0dcb2d743f80b678c9525444b1c9700cbb188005ac39c851e133626e49b484f829a600d40518033⟩,
⟨411,0xce8892c1d60c105b02841380710180064022005,22,0x2e3007c02580898291844311a84c6ca6814d3192a32eca87151b2dc65b3c9511369258e4b80351005a⟩,
⟨332,0x197607c83ac1b6071,34,0x420850f11b808a00cd842e07b24204351014c0e7214784cd816b09f026e48d90c4029a6028c00a0dcb2d743f80b6696cf192a4a880199369258e4b8065d8035⟩,
⟨363,0x32ec0f90758304142071,46,0x71b0e4725104f9439c850f02c44c6c99608371b6e3614b5796a92c9413d8b029603187a46788bc91c429a0534c0278d9a00bc459005180141b965ae87f016cf192a32ecb6b96d12d9a4a880199369258e4b8001a814c⟩,
⟨263,0x65d81f20eb05b02840e2019,67,0xe083da0b8c00fa2cb4113008d07b219341560aec133616b856f05910b18179c9440107269e49e439c806b296652f4a6814d300bc0be42b800142d743f80b6296d72da25b34a87151b2a845b8c351085929e807706dc8a691b6a29a0b678c9525444da496392e0197605308b200a31b7e013c98d88e411a828c00b58033⟩,
⟨263,0x32ec0f907582d8142071,59,0x12b031c84c10c202ff06c185fd268e4d488ba12792d561ce4b5281580130111861883ad09da13ec08388e411a8534c02f00142d743f80b6896cd2a50553caae16e3006a1a8842c94f403b836e45348db514d028c00b596cf192a4a880199369258e4b8065d814c22c8028c6df804f⟩,
⟨263,0x197607c83ac142071,25,0x131f2642041c0ee14f41b7236d45348a68146005ac6df804f00bc459005196cf192a4a880199369258e4b8065d814c⟩,
⟨363,0x197607c83ac16e071,25,0x131f03b853d06dc8db514d229a0518052f264236fc027805e22c8028cb678c95254400cc9b492c725c032ec0a60107⟩,
⟨411,0x32ec0f907582e00e2041,44,0x277a4698a1d1165191617e464716792d565818b5496a52d545220a2c944b268e0770a7a0db91b6a29a453414cd29a036fc027805e22c8028cb678c9519765b44b6692a200664da496392e00298041c98d816b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨413,0x49623108003fc1d60da06082e0140040,10,0x8b291cd234628888f4963c2c0c4da49821164⟩,
⟨110,0x34de26612583ac13c09c04c01c4092005,6,0x3704f6187a534c17c8570⟩,
⟨552,0x1ac9133092c46010007a03ac1c20d806b035414009d,10,0x9de943a2180322c64710d3235e534065d967a⟩,
⟨658,0x7f82000ff075838418209f,5,0x1383239a4770a6714d0⟩,
⟨552,0x6b244cc24b11804001fe0f907a03ac1c20da06c02e014009d,4,0x289608a09a3969e⟩,
⟨110,0x197607c83ac170071,50,0xa479465237858c49bf144b2c6e51748f48228234601b814916b0033a2b783198739106e05886db8db11460066ca6714d0260836fc027805e014600506e596ba1fc05b3c64a8cbb2da25b34951003326d24b1c97000350298041c98d816b⟩,
⟨51,0xcbb03e41d6071,46,0x3da032813361b60667805809ba0510352828f0f3804ec28d08590e7228c093c9357131801b846a016b006a5508b6b96e32da25b3cb6692a22d8a00cc00a16ba1a624b1c97013691fc052cca5e94d3009e15c08b200a3⟩,
⟨53,0xf907582600e2041,38,0x9a7928803b853d056f0db91b6a209c5348a681b7e013c02f11642906325465d96d12d9a546cb7196cf254c4b1c97012790e72147827c96be133626e8a69936901465af4b5d8033⟩,
⟨110,0xf907582600e2005,29,0x11e027ca143c98d852f23fc28c001a87390a3c13e4a6816be29063104b5e96bb133626e8a6993692d9e32549530033258e028c9700cbb⟩,
⟨263,0xf907582640e2040,30,0x8f48fa72346463414916b0033a20dc6db8db1224428c07f013041b7e013c02f148329a65af4b5d96cf192a4a9801992c701464b8065d9130⟩,
⟨94,0x7c83ac132071,39,0x4458b0310af2d545220867945928960bcca7a0db91b6a29a45340107299a53406df804f1b3401788b202f90ae0520c4cd89ba29a64da4b678c9519765b44b6692a600664b1c05192e0⟩,
⟨51,0x3e41d6071,32,0x231a47348d18837144447a46db963b1b6237248ff1357002628c0037003500bc3254b6796bd254c5aec01980a3258e4b807f014d319764c106df804f⟩,
⟨53,0x375797707582600e2040,37,0x118d05244694b5816aa033a36e46da8d501a9e364c93c16d70e725b448ff051e192a5b344cd96bd145e13e495309ba29065aec96392e026d232ecb5f14d31b7e013c0198a36⟩,
⟨94,0xe084001fe0fd075838418209b,11,0x45948d2918a05245a98b5596012c7058dc9b494cd⟩,
⟨110,0x19d112586681d609e04e02600e2029,8,0x133626e428f116509ec4da4a699164⟩,
⟨110,0x19d112586681fa0eb07082d81500a004f02600e2005,11,0x46740d6806e2154056046a073929a036fc027931b⟩,
⟨110,0x6eaf4de0ff07e83ac1c20c105002600e2040,39,0xf7406a050f0a9613ec62116bd00dc5818afa96aa26364e788e6932026b626308ef8a2223d201789bc96d02d9653589820dbf009e00cc8b20a362a365b8c00a16ba006a3f80b6896cd⟩,
⟨163,0x8003f41d60e1068028013a005,2,0x8ce81ad⟩,
⟨110,0x3757a6f07f83f41d60e105002600e2040,54,0xa31931623943230a4793832cf05aacb4995f31e5a3a0072e11dc0bfe174c2e300a31c7e01bc0e789800a50263c27d89bb18845af4518006e1b265b5cb6896cd258e4da4a5e94ce29a032ec9820dbf009e00cc17c8570146c546cb7180141b965ae801a8fe0⟩,
⟨110,0x1bab07f83f41d60e105002600e2040,32,0xb8c028c2e990aa02da17fc98d887b239a4c808ef8a2223d201789bc96bd1466535003714d029aa4c106df804f22c828d8a8716e300285ae801a8fe0⟩,
⟨111,0x8003fc1d60e1060828013e040,6,0x51091cd23b85338a681304⟩,
⟨263,0xdebec884960eb0708344130091,13,0x8dc129442a884f94d02a3630c0621148429a85b34b6896d7⟩,
⟨332,0xdebeb232ec24b0758260120071,16,0x85805b46ac83d9258e4b80a68150e2a360050b5d0fe029a85344b6696d1⟩,
⟨344,0x364426612585201d60e106c03401400870388064020005,19,0xf85760d0915ba0b601ee83d100da5340a6b13041b7e013c0198c4229a85b34b6896d7⟩,
⟨110,0xdd583fc1d60e105002600e2040,48,0x13fc3be84a5014d263623700ac0107088c05300d685c60ba617fc0378c3009f63108a4216bd14665350b6696d12dae5b7c6c98d911a9e36d403714cf29aa5b40b6594d61b7e013c0198a362a3655b8b7180141b965ae801a8fe0⟩,
⟨354,0xdd5899c1d60e105002600e2040,39,0x27f86478efa1294053498d88dc197636fca8d80141b965ae87f016df1b225b40b6594d6299e053001a96e3146653546180c4229085350b6696d12dae28d86c98d501b7201b80278033⟩,
⟨110,0x6eac1d60e105002600e2040,40,0x7c0ab05760d0915ba323c0ac016209f63108a4216bd29a8041c22316cd02985b44b6b8d931aa036e403714d019765b40b6594d6009e00cc17c8570146c55b8b7180141b965ae801a8fe0⟩,
⟨337,0x6eaf3a00eb07082600e2040,20,0x85805b41ec898f02a242108ff89bb258e4b809b494d0146c5438b7180142d7400d47f0006e⟩,
⟨110,0x37560eb07082600e2040,36,0xa5009246c9805a0a965b5c61e80ef09ec0f64b68919e23884204b668a3025440544351006e258e4b809b496be29a65b40b6594d6006628d8a8d96e300285ae801a8fe0⟩,
⟨191,0x37560eb04c01c4080008,47,0x28887960e5c239a46641eb05ff15ba094805f92c7260836fca8d8dcb2da21118841014c192e5b8c51994d51b72354002780eb00285ae801a8fe00a8e310851b052809f65af4a6a0c951b2632580370cbb2da05b2ca6b0033⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨53,0x1bab07582600e2040,53,0x137f28904ca49b8131b2d605aa86fd163b033a47b093c073b15ba0b1803002d8017e4de427d8db91b6a4208a4216bd1aa0353c0a616d1146653506c98c97192a32580370dcb00285ae801a96e31fc0533ca6a8cbb2da05b2ca6b13041b7e013c0198a36⟩,
⟨110,0x19d008003fc1d60e106c03401920c105c022010e040,10,0x2e305d31c3017fc0ce806f2d7a52108ff8a36⟩,
⟨191,0x3645a6e08003ac12207e03e0100032009,33,0x108f2c78477c6d6806e24f0427c647873b15ba0b1803002d82daa4c10a4211ff14665354a6a0c9619765b40b6594d62da25b5c0098de1254c4b1c51b12e0⟩,
⟨337,0x3f81d60c904c02440e2040,53,0x9fd26404c6c2ff815804a455b8a8d93791b7036b4b6a91ff1466535407580131bc214a02a88c30188402fc27d96bd1aa0353c6b00d722dbc535c0198dbf009e323ca4214d407ac3f8095316cf258e28d89700446213e3258b6e803519765b40b6594d6⟩,
⟨337,0x1d60c904c02440e2040,31,0x1b41ee931b264001b80a8909f07ac323c7f00dbf009e378495312c725c052108ff8a3329aa28d8a6a16cf192c5b7401a8cbb2da05b2ca6b0446⟩,
⟨191,0xeb04c02440e2040,54,0x1f0aec11b82528ab70db800de17fc129055715ba054405f94d02daa35686df8d061a9e354002791ff1466535464b0cbb2da25b5c07580131bc24a9896392e00a5015446180c42290828d8b6e84fb2d7a5350b678d601ae400d4b6f14d700665b40b6594d6⟩,
⟨53,0x7582600e2040,40,0x23c24c8002f1379263636e06da0d53029802fc8ff8d501a9e3258b6b8a3329a24a98a6a0d601ae45b74b67803522c828d896392e029aa32ecb6f14d72daa5b40b6594d6260836fc0278033⟩,
⟨191,0x758260120071,36,0x1de417fc98d8253193601680a603d914d6325865d951b2dc63648b6996d02d9653586f0852701d60050b5d16bb1fc013ecb5e94d42d9a5b44b6b8d9314ce00d40278033⟩,
⟨332,0x1bd7d3709281fe0fd07583841220870408104060019,27,0x51647b0137e1df438fcb1b873b23c24c80994810026364de43408c9b272c533465d93041b7e0050b5d16bb2d7a3f8084214d4⟩,
⟨53,0x3ac130071,58,0xb5593831e5a477072e11ca0bfe4c6c2e981580b8c0f5864780a30214041c28a0c42290805308420446017e00506f096ba09f65aecb5e94d42d9a5b44ab7151b192c5b5cb718db91b263648534885914ce29ac01a92c71fc05338a680cbb2da65b40b6594d6260836fc0278033⟩,
⟨191,0x65d84960eb07082a00e2041,5,0xa6614ce013c0198035⟩,
⟨263,0xdeb892c1d60a803c01c406e005,12,0x2d9a5b440a696d72dbe364c6c894cf2da05b2ca6b0033⟩,
⟨337,0xd91092c1fa0eb07082dc0e2010,10,0xb6692a22da20f3cb6b92c725c04da40198035⟩,
⟨344,0x24b08003fc1fa0eb07083041700a0,4,0x23d801789821164⟩,
⟨354,0x1a6f12584a01d60e106d02e012208703c81c4060029,19,0x2b783a88c701c0438388a616d12d9a34c49b494cf19764c106df804f20de459071f0035⟩,
⟨354,0x1bd7cbb099c4960fd0758384122071,31,0x28cc0b1073a10f8263c4dd9484146005606dc96dd02a2354008380bf1ce64da4a6a8dbf009e111883788dc22584c6c01a95420028372cb5d0fe0⟩,
⟨363,0xdeb892c1f80eb05401c406e005,12,0x2dbe0534a7296cf1b6a353c08394cf2da05b2ca6b004f⟩,
⟨354,0xdebe5d84ce24b0758384122071,27,0x47a4b1c8a301c0e3afc4fd816b14d6058871f0dcb00285ae87f016d32da05b2ca6b13041b7e013c019906f11b844b098d8035⟩,
⟨363,0x65dc4960eb07082e0140071,21,0x11ec00bc36e46da8a2f1aa0353c5338d932dae5b44b6796cd254c4b1c97013041b7e013c0199164⟩,
⟨337,0x4ce24b0758384122071,22,0x6da0d4f02a235806b916dd2dc605880b5912c26365b78a6b96d52da05b2ca6b004f006611188378035⟩,
⟨354,0x375424b0758384122071,20,0x7a238f80368de122a44a98a6a16dd2d9e4b1c97013041b7e013c223106f006a42a80a894d0⟩,
⟨365,0x6c884960eb070824410e071,17,0x14d407a25b3403696d122a45b5c9820dbf009e111883790aa02a2534071f0035⟩,
⟨411,0xd3709981d60e104c8220080010,5,0x112f07a628cca6a14d5⟩,
⟨411,0x67404960eb070824410e071,21,0x6d22980f44a4213041b7e41bc85514d02da25b340cd8a671b2605b4019804f1c7c05442230035⟩,
⟨94,0x4960eb070824410e071,20,0x23d801788978a30033636e46da8d501a9e299c6c9816d260836fc027803320de00d48b20162⟩,
⟨94,0x24b0758384122071,19,0x51248a411462906376cb5d0dca1b96017885501511fc0533ca6814d31b7e013c8378035⟩,
⟨94,0x758384122071,30,0x9b816a626fc58e0b1b91e1265236e46c9131b225e4de45348a6714d6326c9cb0a3600bc41bc65d96d32da05b2ca6b13041b7e013c0198035⟩,
⟨337,0x12503ac1c2071,29,0x13702d4c4df8b1c163723c24ca46dc8d92263644bc9bc912214d2299c5358c9b272c28d865d96d32da05b2ca6b13041b7e013c0198035⟩,
⟨344,0x6eac1d60e105c02800f2071,26,0x4c7873a137627ec51800ca02b055086dc8db52dc64da46df803507b2017800a16ba02d605447f00d0614ce353c6a8004f⟩,
⟨333,0x4ce0eb07082800f2071,41,0x5ff052436e02e996b0029a1718507948413f65af4b6f915202f828cca6a14e52dba5b3c0ac0d5014ce533ca6a96d52da05b2ca6b13041b7e013c8b208dc00285ae80b5912c263600d40a88fe0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨333,0x2670758384140071,39,0x29ac50e93772d545b347608e091c0e3b0072216d1020e5b5cb718d881b2636480a68dcb00285ae80b5912c263623707f014cd29a05354b6996d02d9653589820dbf009e00cc01a8151⟩,
⟨333,0x3ac1c20b805001e00e2041,45,0xf1b2c025aa89f295fb1c042b747058e440c9602fc5359369299e53409820dbf009e45900a683d900bc00506e596ba02d63f806c4150e2dc63648b6996d02d96535843c803529085350b6696d12dae364c0198151⟩,
⟨263,0x1d60e105c02800f0071,55,0x5178512883717c44724037818c0bfe2b7400f007c0ba603b002d874f027623542e3073b020e05f051989fb029a30c062114842d7a21e4a6a16cd2da25b5cb718d931b245334a6814d52da65b40b6594d6260836fc0278033006a0f6402f00142d7405ac0a88fe0⟩,
⟨263,0xeb07082e0140071,38,0x6dc006f2a8417fc06305d30e7617184fd96bd2dbe05f0519887929a85394b6781581aa0299c083801407b25ae80b58fe0299e5354b6a96d02d9653589820dbf009e00d402f0151⟩,
⟨94,0xeb07082e40f2071,24,0x194550839d16e3131e0050b6789bb07b25ae85198a30145e299c68313691fc05354027805e02a244bc8950035⟩,
⟨94,0x758384172071,16,0x17e28cc95316cd2da25b5c6c9805e225444bc96392e029aa00cc01a8151⟩,
⟨94,0x3ac1c2071,17,0x16d71b265b4453396cd14604a888911125020e017896392e026d2013c0198035⟩,
⟨51,0x1d6071,40,0x26ee436cb550fa50ea606748f61379225e448ca42073b10f636e46da8a33146c27ec6a80d4f14ce53506c996dd192a325802f0035006636fc0278fe0299a5340a6a8cbb2da05b2ca6b1304⟩,
⟨53,0x34800eb07001e4052011,23,0x1e840628410258e4b80a5994bd29345508b7196dd192c5b40b6594d600285ae8b5d96bd29a8325465d8fe0⟩,
⟨79,0x4001d60e005002640f2040,52,0x26363b00596969217184bc821b0bc400a803701548af4162a2b740d6073b006a0f640bd94d0260835240198d6318d0533c18296d1192e55b8b7196dd192c5b40b6594d60028372cb5d16bb2d7a3f806cd0a3329aa5344a420c42146c535064a8cbb⟩,
⟨94,0xeb07002e01520a004c81e4080036,40,0x22ca06648e48af414362b74b1c9603247a381c75f8efa11aa23709b493041a923258b6816cb29ac00ccb688c97002828cca6a91642908310851b0e441b965ae8b5d96bd29a8325465d8fe0⟩,
⟨94,0x7583801700a905002640f2040,34,0x7610add1c042bd0613892f00bc39109b493042dba352464b16d02d96535801996d1192e372cb5d16bb2d7a3f8051994d522c852106210a3629a8325465d804f⟩,
⟨79,0x3ac1c00b805002640f2040,55,0x37ec56e88b21c7c235446e0af41b060f6449a897012fc00d43d087720e7601786be0db527424e806df804f26d252cca5e94d0260852686a480332da2325cae216e32dba3258b6816cb29ac372cb5d16bb2d7a3f8051994d522c85344a420c42146c535064a8cbb⟩,
⟨94,0x3ac1c00b805001e4080029,54,0x6cc0db91b6a0674511969225e442ac6df84c809a009cc11e07a102760aa8a5994bd29a04c10a4d0d4900660c14aa115c414665354614948401d60f6406a054718840050b5d0fe00a5013ec0278a362a365b8cb6e8c962da05b2ca6b16bb2d7a535064a8cbb⟩,
⟨79,0x1d60e005c02800f2040,55,0x38907400dbf0bfe2f10268025200a803c81560b1515ba38fc734073b00bc0f6406a00eb0a50151c27d804f18523108a420a3626d24c106a480331ac631a0a6783052da2325ca8d95c42dc65b7464b16d02d96535800a0dcb2d745aecb5e94d4192a32ec7f00d9a⟩,
⟨94,0x8003ac1c00d00548280132091,18,0xb490e6f25e44c106a48c962da05b2ca6b00331b965ae8b5d96bd29a8325465d8fe0⟩,
⟨94,0x92c2000fd07c03ac1c00a905002440b0041,35,0x4ddcb550e091c0e3b0098d90ab00bc28ec56e9088299a53409820d4900665b4464b81811b960050b5d16bb1fc0546cb7196dd192c5b40b6594d62d7a535064a8cbb⟩,
⟨84,0x7583800d005a02c0140092011,11,0x150154830500285ae8b5d96bd29a8325465d8fe0⟩,
⟨191,0x2000fd07583801b40b805002640b4048,14,0x974111f15ba2b289820d49192c5b40b6594d600665b4464b8cbb⟩,
⟨94,0x92c2000eb07003681700a905001e40d0058,40,0x2d244bc87600bc4263601501fb80bf07f8109c52803d900bc36d452392c725c04c106a480332a365710b7196dd192c5b40b6594d61b965ae8b5d96bd1fc0366802794d11884535064a8cbb⟩,
⟨94,0x49610007583801b40b805482800f2058,38,0x7050a502c485800844169215ba4bd458a8d1400bc4c106a480331ac631a0a6796d1192e36680c08dcb00285ae8b5d8fe02a365b8cb6e8c962da05b2ca6b004f2d7a535064a8cbb⟩,
⟨94,0x10007583801b40b805482800f2058,42,0x56e810b250e13ec8f28eba26524de46dc8db50d0229bc5370a4e2636326c9cb005e260852686a480332da2325c0c08dcb00285ae8b5d8fe02a365b8cb6e8c962da05b2ca6b004f2d7a535064a8cbb⟩,
⟨191,0x6c8c49410107581e40b0041,7,0x23704850c9b272c34c4a678cbb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨94,0x7583801b40b805482800f2058,31,0x19101fe042707b242205438a8829a202fc6df805e258e4b809820d4900665570b7196dd192c5b40b6594d62d765af4a6a0c95197636684c1804f⟩,
⟨263,0x12583ac1c00da05c02a4140079,36,0x1ef44f9cb26931b1d86380875e12871f2413ec56e854715e831088b2136929a04c106a48c962da05b2ca6b00332da2325c6e596ba2d765af4a6a0c9519763f80613805e⟩,
⟨333,0x3ac1c00da06c03241820b70548280082037,50,0xa120e5b046c38e0b06805a150c4e84b3a164d2c844f84b0f81770d0813ec97403d91f5e48f07138ebc1c8e3c2c9438e87296653409820c971a9200cca87151b2dc65b7464b16d02d96535800a0efa1b965ae8b5d96bd29a8325465d8fe0⟩,
⟨337,0x8003ac1c00da05c02a4140079,51,0x29c049a895626ee479c75d14cd29a05b7477d0b15192c358c63416d02d963b047550e071c123910b550ec024563b6876414cf1b965ae8b5d8fe0260813ec29b8add029a23709cb0c27009e5358b688c9700bc5af4a6a0c952636326c0838cbb⟩,
⟨94,0x3ac1c00da05c02a4140079,41,0x8e2274036fc0a896b01d8013ec29b8b1515ba053498d88dc19364e580838c2700bc4c10b6e8d49192c00cc6b18c682da05b2ca6b14cf2da2325c6e596ba2d765af4a6a0c9519763f804c1804f⟩,
⟨263,0x4041f00eb07003581820b70548280132041,22,0x75d9460150c4e84a5e8d49192c5b40b6594d600665a607600dcb2d745aecb5e94d4192a32ec7f01304⟩,
⟨263,0x3ac1c00d606082dc1520a004c81e40b4041,38,0x5238af41b6a345056e937725ea4ba008396aa2d2438247038ec01c885334a6813041a9200ccb688c972b885b8cb6e8c962da05b2ca6b0dcb2d745aecb5e94d4192a32ec7f00d9a⟩,
⟨94,0x1d60e005c02a4140079,42,0x56e810b1d0e1a040c10a4e017e06042a38b4109f6041c98d8c9b272c5210a320c4000bc4c10a4d0d4900665b4464b951b2dc65b7464b16d02d96535800a0dcb2d745aecb5e94d4192a32ec7f0004f⟩,
⟨191,0x4a02300c105b81a00820370148064014005,4,0x49c0aa8075813b⟩,
⟨263,0x9281d60e003c8104052008,32,0x2b8331c4318284050434c46b18c68299e5508b7196dd02760050b5d16bb2d7a535064a8fe00f425268a5994bd192c5b40b6594d6272c237064d8cbb⟩,
⟨263,0x9281d60e005001e4082029,51,0x2444738886327401a906da8cea1af8117856e805d00c4041c27d80bf2636237064d93961a624c106a48033060a5b4464b951b2b88372c09d87a1296652f41ec80c92a845b8cb6e8c962da05b2ca6b149a00285ae87f016bb2d7a535064a8cbb⟩,
⟨79,0xeb07002e0140079,52,0xea437ec6df8e0e1ce213ec16c0add00d209e817207500ec03108a4214d1020e0f6406487a102761cec02f0983009e52cca5e94cf29a04c10a4d0d4900660c14b688c972a845b8cb6e8c962da05b2ca6b00141b965ae8b5d96bd29a8325465d8fe0⟩,
⟨94,0xdd584041f20f1060010406e030,3,0x2028a7114e3⟩,
⟨263,0x99c1f20eb07003681b00c90600280082030,26,0x745969102ca4ba0765805e11b84c10b7196dd0028372cb5d16bb2d7a535064a8fe027fa352464b0cbb2da05b2ca6b0033⟩,
⟨333,0x92c1f20eb07002a0140041,63,0x4cc0a368bfb1b7e011028f884200c61a0c27d8e8b2d363ac4b48968f2d244bb89f3810727fa2b740a8075018521d805440c42290853448b21369299a5338a6816be29a64c106a480331ac631a0a6796d1192e546caae16e32dba3258b6816cb29ac00506e596ba2d765af4a6a0fe00ee21cec64a8cbb⟩,
⟨337,0x3e41d60e00540280082030,39,0x1a8074581002d2213ec97413fd1dc42b7442181502608358c63414cf2da2325cb7196dd0028372cb5d16bb2d7a53507f0073b192a326c9cf9396029a352464b0cbb2da05b2ca6b0033⟩,
⟨337,0x1d60e005c02a0140041,62,0x150018b184e2e245a382ae26a442988520d1415ba255897912f525d04798b48169b2c785aa0b5396aa1b0a4de4a7a0db707b21d7c2070151263623709cf8c9b272c05349820d4900660c14b688c972adc5b8cb6e80142d745aecb5e94d41fc0364402794cf2db83258b6816cb29ac1cec64a8cbb⟩,
⟨344,0x4ce10007583801900a003e81a0080029,47,0x11982ee80ec19ca17183750cc702f809cc0ab894a0ed2237069894b32608358c63414cf2a365508b7196dd192c5b40b65813b00285ae8b5d96bd1fc028cca6a8c291884521051b14d4055c2b74a6b16d1192e0c1464a8cbb⟩,
⟨354,0x3ac1d20e005c02a0140091,53,0x94a1d3e234086b8a18143a58f0b0316002d1a5a4897910ab02b04ff468a12c725c04da4a68151b2dc6372cb5d16bb2d7a3f8039d8c291884521051b14d41b6a28909cf8a3329aa35240198151192a364402794cf2db84c10b6e8c9619765b40b6594d6⟩,
⟨363,0x1d60e807002e0140040,48,0x27e425289a788d026f8286050e969b2c785818b47969225ec3b2c96392e026d25334a6713042a365b8cb6e8dcb2d745aecb5e8fe0273e28cca6a8d91009e533cb6e0d49192c5b40b6594d6006630a46211484146c535064a8cbb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨208,0xeb07002e01500a0,67,0x283cb490c2725e40150a0a0436284c2e305968b47012813ec242806904f4034020802ae07b2056056e816227fa34500b58db514484e7c621148429a245905198a3602a204ec39d92c725c05340a6a93041a9200cc18296d1192e5508b7196dd00285ae8b5d96bd29a832547f00d91009e533cb6e0c9619765b40b6594d6⟩,
⟨337,0x49610007583801700a0,45,0x13f2269e2b74b4d81080a285a3c27d92f61d961caca6694ce26085b4464b951b2dc65b7400a0dcb2d745aecb5e8fe00f4805ac94f00d01a9200cc6c8804f299e5b7064b16d02d9653586148c422908535064a8cbb⟩,
⟨263,0x24b07583801700a0,50,0x77d123d11aa041c329042707f80f644e58e8727e436d46dc8a8729c4538c6df815118522a20621148429a24b1c97013042ab85b8cb6e8dcb2d745aecb5e94d4192a3f800b5929e01a035240198d91009e533cb6e0c9619765b40b6594d6⟩,
⟨79,0x7583801700a0,39,0x25305a0969b1d8058f0b4796922636237093e939f19364e58083816b253c03406c8804f299e4c10b6e0d490066546cb7196dd192c5b40b6594d61b965ae8b5d96bd29a8325465d8fe0⟩,
⟨208,0x928172060,4,0x26364c8064d9396⟩,
⟨263,0x10007583801b00b605402800f2041,39,0x39c456e84fb10840b9003407600f4204ec39d94b3297a4c10a4d0d4900660c14b688c972a845b8cb6e8c962da05b2ca6b00141b965ae8b5d96bd29a83f804c614d101a0013c64a8cbb⟩,
⟨337,0x3e01d60e005c82a4082037,29,0x1822110151c4a504fb22544c106a480332a365b8cb6e80142d745aecb5e8fe018523108a4200d029a832546c98c9619765b40b6594d6⟩,
⟨263,0x4001f00eb07002d8140041,22,0x3a80760020e1cec0a88d93192c5b40b6594d629a2521062100d0009e53504680c9519764da496392e0⟩,
⟨333,0xf90758380140041,5,0x14d24f203400278cbb⟩,
⟨263,0xeb07002d8140041,54,0x23307d10dd01f104bf018900ba01943700cea198e09e80a2074c0ec01e8409d8dbf0e76041c0a888d01a624b1c9701369296652f4a4d0d6318d0533caa115c42dc65b7400a16ba2d765af4a6a0fe013185344068004f192a364c0a68c9619765b40b6594d6⟩,
⟨263,0x758380140041,29,0x12a0a28151c39d84fb24e644b00838d93029a546cb7196dd192c5b40b6594d600285ae8b5d96bd1fc0263062100d0009e535064a8cbb⟩,
⟨79,0x3ac1c00a0,55,0x11982be8cea098616c81398284047800e809507a102760aa807585470e76234027d8d9324f04c8089793571466041c621057001a026300278d31258e4b809b494b3297a5354a4d03052a365508b7196dd192c5b40b6594d600285ae8b5d96bd29a8325465d8fe0⟩,
⟨180,0x7583801820b6,43,0x1b1418b007800f82f142d90248049602d002d052301d60f6427d90822246546ca9416e32dba3258b6816cb29ac0050b5d16bb2d7a3f80351004f11a04da496392e018523108a420c9b2636535064a8cbb⟩,
⟨253,0x6f5f5e9ac7ce8092c0700370128080032005,13,0x3160b64092c07e8061010a1b0c36506c52d7a546ca9400eb⟩,
⟨263,0xeb07002d8130008,58,0xb25168f1ef44bb89fe8f141b222fec2a38c2704900924a6794cd299c4c10b6e0dcb0d44013c47200eb07ac028027d8a330168535400a16ba2d765af47f0152827ce25286148c422908326ca6a151b2dc65b744680c9526d24b1c9700d49192c32ecb6816cb29ac00cc98d94d0⟩,
⟨263,0x75838016c098,49,0xf082d1e4fc89770e68250e1cec163010707b24f9c050094a09f65334a6714d026083524019951b2a505b8cb6e8c962da05b2ca6b00141b965ae8b5d96bd1fc023409b492c725c030a4621148419364c6ca6a0a330168535464a8cbb⟩,
⟨180,0x3ac1c00b6,50,0xb478f08250e4f9c9740aca15ba36fc1fb86351084109c1ed9070020e28cc05a0c422908534464d88d026364b1c970136929a053549820d4900665b4464b955c2dc65b7464b16d02d9653586e596ba2d765af4a6a0c9519763f80351004f⟩,
⟨263,0x2020eb0700264082037,13,0x427101853449cb0a7d258e4b801ed804f29a8325465d8dbf⟩,
⟨333,0x34dda3fce80284132040,3,0x448c5198a36⟩,
⟨216,0x6bd03e20eb0700360132088,27,0x36079f96a62c005a38b4916dd192c5b40b6594d600283aa86e596ba2d765af47f0112c01680f6c0a6804f29a8325465d94d5⟩,
⟨337,0x4960eb0700360192099,35,0x48f477d08dc0cbc041c6df92e801b030a4621148426083524019955c2dc65b7464b16d02d96535835100b4029a013ca6a8e451b965ae8b5d96bd29a8325465d8fe0⟩,
⟨337,0xeb0700360192099,32,0x1921cec6c991291dc429f49cb0151260852686a480332a845b8cb6e8c962da05b2ca6b00141b965ae8b5d96bd1fc00f6c0a6804f29a8325465d94d5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨344,0x2000eb0700360182099,57,0x16921c263910979073b17880540110042713340c3803e00ec015017182ff9118223a4b1c9701369260835240198d6318d0533ca8715282dc65b7464b16d02d9600506e596ba2d765af47f006a2225802d00a694d505522b740a894d62da2325c1ed804f29a80c1464a8cbb⟩,
⟨216,0x10007583801b0099,48,0x15e801506c98bc4253c345097912f501b0391039d81501852109c621148429a24e580ac12c725c04c106a48c960066358c63416d02d96533c00a0dcb2d745aecb5e8fe007b6053402794d4192a535456e815129ac5b4464b8cbb⟩,
⟨216,0x7583801b0099,10,0x53e8a8701b005440a6804f29a8325465d94d5⟩,
⟨263,0x8083ac1c0099,36,0x247a3be846e0a870864041c53e8dbf26083524019955c2dc65b7464b16d02d9653586e580b407b617702e301ad01b00050b5d16bb1fc05af40a6804f29a8325465d94d5⟩,
⟨337,0x12583ac1c0099,55,0x5968b468b8725e42f105c48226044a41148b982a90bfe2b2821385d3290853448b212c725c05338a069304192e352401983052a1c0534a6a83182a505b8cb6e8c962da05b2ca6b00ec00f817180d680d807b60050b5d16bb2d7a535064a8cbb1fc01a880278107⟩,
⟨84,0x3ac1c0099,71,0x5a4097916a81788522002a0db5162a29b856e8d9322523b842e68843084e266830808e4063817fc46e111d19364e580a8810718ae02b818c007c01d817180d68c2701b005341ed92c725c04da4a6694d029aa4c106a480331ac631a0a6796d1192e54a0aae16e32dba3258b6816cb29ac00506e596ba2d765af4a6a0c9519763f80351004f⟩,
⟨216,0x12503ac1c0041,38,0x5e28be606300b6803e05c60490465c02d017707b2237016f106719360c14a8d95282dc65b7464b16d02d965358351004f01d60050b5d16bb1fc0149c27d80542d7a535064a8cbb⟩,
⟨263,0xeb0700324152091,18,0x77d10852608352464b16d02d9653580198dcb2d745aecb5e94d4192a32ec7f000b4⟩,
⟨337,0xf883ac1c0041,56,0x1e282fec7bd0d140490309c14107600554040409d873b020e390085010572c945860b4796921a9200cc18295421b9603ac29394d115102b740840c292908310806c00142d745aec7f004fb00a85af4a6a0c950d44013ca8d96e32dba3258b6816cb29ac5b4464b8cbb⟩,
⟨216,0x3ac1c0041,42,0x1ec8107084e197828f8dbf25d0054456e810818523108a4214d101b04b1c97013041a9200ccb688c972a365570b7196dd192c5b40b6594d600285ae8b5d8fe00d44013c27d80542d7a535064a8cbb⟩,
⟨263,0x7583801920a9,37,0x92c0a8e23706c9923d27424e809cf8dbf1df406b098216dd1a923258b6816cb29ac00cc00a0dcb2d745aec7f000b409f60150b5e8a3329aa52106210a3601b0535064a8cbb⟩,
⟨53,0x3ac1c00c9,62,0xb4d946d2d1e4cc0973939f17f634500800d910490309c0600410006a146c080813b0e76041c96392e0299e5338a6813042db83524019951b2a845b8cb6e8c962da05b2ca6b06a2016803aca688c292908310802d03d9210428cca6a804f146c036000a16ba2d763f8027d80542d7a535064a8cbb⟩,
⟨53,0x1d60e0,74,0x9d613be269e2d00a0a16552d3658fcaf494262d1c5a3cb490b2d168e49f494f00940e761cac9cf82e00202364446e05390216252856e803507b230a49901082188452105198a3601b003ac27d805401681a8802780142d745aeca8d96bd2dc65b44a6a03051a925b74b6e0c97192a32589638fe02966533ca6694d0281a535465d96d02d9653589820033⟩,
⟨79,0x26608003e41e20eb06403041520a6,45,0x1411284c3fe881c1187231040048bc919e275838f47250faa1d184d147b4129e258e4da4a5994cd299c503493c11642c0c5890af48dca2d243f80b2d168d2c7e5a6cb4796552d1c4bc8a1d8035193632eca681304⟩,
⟨84,0x3c01d808003e01d60db0680320136098,6,0x8888c8028c8516065d8035⟩,
⟨79,0x26608003c41d60c806082dc152098,25,0xa1822f201500278efa2cf259986e5163c2c0c5a44b47969225e42a208b2143b19364da47f014d019764c1001a9278⟩,
⟨180,0x23108003ac1b40c105c02dc140040,5,0xa182c7858189b49304⟩,
⟨216,0x3ac1980c804801a00b005001b8064010005,18,0x151156e03165b8c5a40ade2d9e5b3495106a004304b1c97013691fc001c42ad8c0e⟩,
⟨216,0x4961f008003c41d60c802c00dc032005,16,0x254c2b781ec806000b4036085494181788345097912f5258e4b809820035⟩,
⟨263,0x23108003ac1b40c105c02dc136040,5,0x117901684da401a9606⟩,
⟨337,0x24b08003e01e20eb06403041700b702c00dc032005,30,0xa8d81042dc61a8856f16cf191c4a88888918723105210a321458020e59e4b3316912d1e5a4806c0a8822c84b1c97013691fc032ec01a855b⟩,
⟨344,0xd37832011405801b8080032005,5,0x151b02085b8c56f16cf⟩,
⟨354,0x11907583200f2058,14,0x56e96d1161a5b5c6b916dd2dc63038a8a951b1a625b40b6594d6⟩,
⟨363,0x1f00eb064030412005802080dc032005,23,0x2410ae216d70d022c38b7196d102b02b78b6796cd25445b14b5e818202c4060069892c725c04da47f0055b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨365,0x11884001f00f107583201820b70548160032005,34,0x51893f0d0c1a040ac12a202e830389948d141eb63a087460e3f1df43728b1215f5258e4b809b48fe029a64c10854908102d628d80a8927811b8013c2ad8035⟩,
⟨337,0x4001f00f107583201820b70548160032005,13,0x169202da4bc8854816b146c0544982003524f02370027855b⟩,
⟨337,0x2000f107583201820b70548160032005,35,0x45888b31204240a471054411e6145625580d6935426a648bc91712352d363eb0b1e16062d225a3cb49127d253c054446e004f26d23f80a68140d260800d42ad9278⟩,
⟨363,0x7583201820b60508160032005,13,0x15811a84a888ff86a2258e4b809b48fe0006a326c98d8cbb⟩,
⟨365,0x1a6f07f03f01f00da06c81a00c0037,6,0x6cc0db51b7224d863516cf⟩,
⟨379,0x49611807f03f01f00eb06d036412006802c00dc032005,10,0x1ec80d4254c53500b68523258e4b8065d855b⟩,
⟨337,0x10007883ac1900c10548160032005,46,0x858c6a15bc1a8046a88d402f6460c8bb0e8022ca067402a0c0e253c34508d18a221f54288c8f4016b2cf259986e5163c2c0c57d4b48968f2d244bc854411642876326c98d815126d23f80a680cbb260800d42ad9278⟩,
⟨79,0x10007883ac1900c1054816406c019,12,0xa6a5b4456f16cd1884235446a004f1936237065d855b⟩,
⟨363,0x1a6f08003c41d60c806082a40b2019,18,0x7d612352d244d4c93e929e1880364c29a96d70a6e5b4456f16cd1fc04c1001a9278⟩,
⟨379,0xd3704001f20f107583681820a9,9,0x72b26a649f494f0fe0260800d43d21278⟩,
⟨379,0x24b08003c41d60c806082a40b2019,14,0x6c985340a6e2b74b68854b02f63108a4216d02d965358a6a016b⟩,
⟨409,0x8003c41d60e806082f81520a0,10,0x7d6122e2d24479497b0fe0299a53389821278⟩,
⟨411,0x24a0f884001d60c1054828013e087,18,0x7d011a31c7a47987ad963c2d1a5a489b48fe0260849e077d0eac23924c6c64d8cbb⟩,
⟨463,0x2000f807883ac1900c105481e0032005,62,0xc58239168e2e24a0c142925e4066c68a0199199a03a0265823a13960f643500db523920f7077905ff08b60b2056e81722adc546cb6896e32dae5b7c6c90d931b2252cca5e94cf2da65b40b6594d6260800d400b055b01d6148c0278a362636326c0bd8cbb1b965ae8b5d96bd29a805ac0a88fe0⟩,
⟨476,0x1a9dce809283e010007c03c41d60c103c80dc032005,39,0x25fc26b886304740894779005a00fc05dc1ec86a016902e2885494182852345097912f5260800d42ad80eb0a4628d898d8c9b1976372cb5d16bb2d7a3f80a87151b2dc65b74b6b96d1⟩,
⟨79,0x10007c03c41d60c806082a4032005,49,0x8e214dc34506da8e8c0c3217fc0bb96a62d5658900cd968e2d1a5a480ee01722a50546cb7196dd0a7a5b5cb688add0a7e14dc0e796d02d96535801a855b0a46013c51b0efa2636326c0bd8cbb1b965ae8b5d96bd29a805ac0a88fe0⟩,
⟨79,0x8003c41d60c806082a4032005,14,0xb4d934f2d1e1cac93e929e009e05ac613815124f03f8098207a4⟩,
⟨337,0x7c42000f907583a01b00a9,9,0x12351f584d3c93c8fe026085a48b4d968f⟩,
⟨379,0xd3703e01d60c80600164032005,13,0xd93021404302a4851418845210b5e8a3329a85358a6a9396⟩,
⟨379,0x3e01d60c80600164032005,7,0x364cb6b85372da22b78b66817b⟩,
⟨411,0x1f108003c41d60c80548164032005,5,0x151253c05ec613804f⟩,
⟨463,0x7c42000f907883ac1800a9,29,0x11b726fc476c98b935428dc518891a81511f584d14785129e24f24b809b494bd299e4c1001a93962c6c3728b490fe02d265a34b4d968f⟩,
⟨476,0x3b00f806d8364190098,3,0x4444a321458⟩,
⟨384,0x1a6e07c03ac1900c004c02400b0005,7,0x5880c101802d7a28cca6a14d5⟩,
⟨552,0x4cc0fc07c03ac1900c004c02400b0005,16,0x148e36d45178af3162a364cae216d72dc65b4456f16ce2d9e5b340c01396⟩,
⟨552,0x4cc21d0fe07803b019a0c804001f00f107583201800a904c021c0b0005,18,0x8088e53191641e40d691651d0408a078d805428764da4a680cbb260800d48b21396⟩,
⟨755,0x1f108003ac1b40d806802a4136091,17,0x10111ca6322c83c91651d044da465d9304006a57d4b030dca2d243f80b3c9691⟩,
⟨344,0xf8075832018009002c00dc032005,9,0xa300d061a800ac01801fc0534c2ad9396⟩,
⟨384,0x1f108003ac1b40d0054826c122005,12,0x35a459417993692c0c3a08afa8dca2d243f8001a9304⟩,
⟨84,0xf884001e20eb06402a4032005,25,0x54030042a40ac08dc0450073c0cd96792d4c59986e516062bea5a44b47168f2d1a5a487f000350ab645909cb004f⟩,
⟨79,0x4001e20eb06402a4032005,14,0xac08dc02f642a4a1d929e25e44bd402a1396009e53409820035⟩,
⟨84,0x69bc2020f807581a00b0019,14,0x4b80528181e364cae216d72dc65b44b6716cf2d9a34c401a8dbf⟩,
⟨344,0x1a6e08083ac1900c0,4,0x150e28cca6a14d5⟩,
⟨79,0x1e20eb06402a4032005,14,0x6c996d7161c5b4402a0ade2d9a05600bd949b2734013c6988035⟩,
⟨411,0x2020f10758320152018,34,0x1e90e442254372c22304fb2d74421058396bd145e28c02cc0b151b265b5c46e0db52da224fc56f16ce2d9e5b342b80158272c5274a4e149b273436fc7f00035⟩,
⟨552,0x1a9d0a404001f00f107583001520680248100030005,28,0x1b80f645a410a928304bc8b490e02224a4530722112a1b962bf827d96ba18845210b5e8a2f14604da47f01304006a45909cb16d1⟩,
⟨755,0x6b2449610007e83c41d60da0548280132087,16,0x263650ec75f12f22d54447c701114c26d25334a681304006a45908950e44⟩,
⟨975,0x6eaf6a5ac908003c41d60c0054828013208703c81a00b0041,28,0x26fc46dc6dc8ec02c6c29bcb5296aa12c846288ed8c4028b00bcc6da8a471a624b809b494cd260800d48b213962dae5710b718983⟩,
⟨978,0x69bc1d607d03c812408201b,2,0x5370598⟩,
⟨755,0xdd5ed4b59210007e83c41d60c0054828013208703c81a0092041,5,0xc4015f60bcc1e79396⟩,
⟨1015,0x1a9d12585202000fd07c03c41d60a104c81a0092005,17,0xdc16902bf81ec9418187a4634979111e2232445c83794d3260800d48b216d1⟩,
⟨1070,0x8e04001fa0f10758218082005,21,0x3d8015c42a462b85c425e452208da96912d525ae86e48dcb1fc05334a6816bc2d7c534c9820035⟩,
⟨755,0x6eaf6a5a9d08003f41f00f107583001520990340124082005,10,0x17983f7272c55b86c996d72da210b8a9416e3⟩,
⟨1015,0x353b9760a403c41c20d10340160092005,5,0xdc07b22d208549418⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨384,0xd3783e01e20eb0640300152005,37,0x9807b25a980c0168e25e40fdc57f04f909f013b41798db507a408a058a8d932adc54a0b6b8d652dc65b4456f16ce1ade5b3cb6696be29a64c1001a819b009e15c08b21396⟩,
⟨552,0x359210007c03c41d60c0054828013208703c8168092041,9,0xb15079e358c6b296dd15fc35ccb6b94cf⟩,
⟨755,0x1f107583681700a004d8264110087,7,0x4528701168d2d244da4a678035⟩,
⟨552,0xdd565d82000f807883ac1980c0054828013209003c81a00b404902080c0040005,14,0xab500dc2a142bf43268b4704505b40b6594d61b965ae87f003d9⟩,
⟨552,0x7c03c41d60c806002a40f2005,49,0x16d115ba5b5c11416dd0c9853586210d1425ea50601fe042707b242a451994d529a24ddc70394cd2d543b00704931b28764bc8179912a290845900cd94d0224a00d49820e4409f65af4a6a004f1b965ae89530180258e4e589700fe0⟩,
⟨384,0x3e01e20eb0640300152005,44,0xc9a2b74a870b472da25b8cb6b8d921b2608a021383fc07b242a4a0c12f205e63910892912a1b9613ecb5d14842d7a28cca6892a629a806008b21396258e4b807f014d52da65b40b6594d6260800d40cd804f⟩,
⟨552,0x37579d008003c41d60c1054826410e041,33,0x6380d0a29c44e590a91b7236d497911c9265227c89bb96aa2d243ae87038ec01c12239043f931b11b8326c54414cd29a032ec9821122006a5570b718e44⟩,
⟨552,0x8003e01e20eb06082a4132078,32,0x263650ec70392f2143a0bcc76094841b10459051b02281c883784b5d96bd29a85b34b6896d71b24364ca6814d52da65b40b6594d6260849e08910035⟩,
⟨975,0x364410007883ac1700a9050026410e040,20,0x25e450ec179931b2908381ca6a0a1d2d9a3b04b6891522dae5340a6a9304006a459051b0e44⟩,
⟨755,0x10007883ac1b40c1054826410e040,17,0x163914063afc77d131b28764bc8179936929a04c1093c1122006a459051b0e44⟩,
⟨552,0x32ec14807c03c41d60c80548264080005,39,0x59e4b488c8d25e40fdc57f16d1162a2b78b668d63254430a88c3918829085190620145805e60f3c6e596ba258e4b809b48fe0299e32ec9821278224400d411401800336013c8b20a36⟩,
⟨1074,0x12584001e20eb06082e0140086,10,0xa1d92f226365a446ed0dc91fc053409820035⟩,
⟨552,0x7c03c41d60c80548264080005,16,0x2adc08a0b7194832dba0bcc1e78432146c534c0cd804f24f0448801a8180⟩,
⟨755,0xc605b82c01520a004c823810e006,8,0x1c0257f886a01d41bca391077d0eaa⟩,
⟨975,0x24a07883ac1900c1054826410e005,44,0x23263790647117127a84520a321454278a0bcc81e100321525060a1492f2273c4724b0195ec2bcc5aa8b49167a2cde591c7038e091d743afc7600e44258e4b80a5e9304002c066c0279122006a4c6c64d8cbb⟩,
⟨552,0x3e01e20eb06402a4132005,45,0x1a31b6a333c21702392adc54a00c596e316902e281548ade2d9e5b341ec12a221525060a148d142d7a4bc897a96bb2d225ae86e48dcb079e2a2011412c725c04da47f016bc2d7c534c982003500e2066c0278180⟩,
⟨975,0x19a3cbb09281f00f107583441300900278124082005,43,0x88830205fd1de436d45ab8330163801f80c58afb16900fdca0c16be29a600d46e596ba1fc05438ab7157b2dc65b3c58a8d932dae5b44b6696ce25445af49b492c725c00aa4038843607b24c6c64d8cbb⟩,
⟨975,0x8003e01e20eb060826012004f0248104030005,37,0xa6e11c436d404c16a62d565a38b4692f2079e4c6c46e0c9b13062a2065d9304006a54a0b7196cf162a364cb6b96d12d9a5b3895116bd09f64da496392e007b213e4b5f14d3⟩,
⟨975,0x4001f00f107583041300900278124030005,30,0xc5019405442bf82768a36079e10d8698956e2dc65b3c58a8d932dae5b44b6696ce25445af427d9369258e4b8015483d909f25af8a698071⟩,
⟨1070,0x8c42000f807583041700980480124080018,23,0x2bcc98d8afe020e13e02769164146c13e4b5f14d3162a364cb6b96d12d9a5b3895116bd09f64da496392e0⟩,
⟨152,0x4001f00f107583041700980480124030005,41,0x8e214dc4c6c46e0db5193602604c18a88085c5a98b55968e2d1a5a48979142917140f3c1ec8cbb260800d427c96be29a654a0b7196cf162a364cb6b96d12d9a5b3895116bd09f64da496392e0⟩,
⟨152,0x1f00f10758320152005,58,0x471131b11b829b84c18c9b143847a49170db51eba406cb5316ab2c7857a4b120e631ca65a38b4696921e6a38909790e3f210242a404c0b151b265b5cb688ade2d9c5b3cb668dcb25445ae8b5e84f909f608a093c0180258e4b809b48fe0299e32ecb5f14d3260800d40cd804f⟩,
⟨79,0xf10758320152005,63,0x17f4111007c170a543890011c40d440f6471e8e4a05b05b8c0cc8e8c1ed02b78b6796cd12ac2540951131b11b84d50b5e8c9b246a139027c84fb09f05a6cb2d0fac1b9458900d6915028dc073cb47968d2d24054497b129e24f202600cd804f258e4b809b48fe0299e5334a670cbb2d7c534c9820035⟩,
⟨152,0x1e20eb0640304152019,33,0x21017140a98a148bc41a284bc897a816b27344c1001a96911b92004cb6680002adc5b8cb6782ac15bc4a889b492c725c00c04b5e96bb2d7400500278fe0⟩,
⟨152,0xf10758320152098,23,0x209c5179396013013e4b5f14d315bc5b44b66951b2dc65b3c95116bd2d765ae800a004f1fc04da496392e0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨79,0x7883ac1900a9,58,0x14905fd1b7218705cb0374272c2c706208afb054c0aa40f8821007b02d205c50d9321525060a148bc4253c345097912f50336156c04c15822adc5b5cb7196d100002b78b6796cd06024a88b5e96bb2d5e5a44b5d0dc90028004c02792c725c04da47f016bc2d7c534c9820035⟩,
⟨152,0x6d4b64612807582400d00410148028010004,12,0x81c07881ec000000283f80a5994bd2d785af8a698771⟩,
⟨337,0xda969bc4940f10758344182099034012405200a,33,0x1150017a36440d1815c10c6333c0a8015701302d208549418299e5b40b6594d6224400d4b6702ae2a845b8cb6796dc2dae5b44b668a3611b84c6c64d8cbb⟩,
⟨337,0x19d112503c41d60c104c81a0092029,40,0x1b6e36143ad815c1336218c667828702a0055c09d80132d4c3728b47169225e4054446e0c9b146c3f8065d9304273400d4b6296ce055c0c04b6b96d12d9a5508b7196cf25444da496392e0⟩,
⟨363,0x92c4621000758360182099,9,0x10d723d23e98b1e0fe0260844bc8910035⟩,
⟨384,0x65dc1e20eb0640304132049,43,0x33280ab81a311b82d206d8943b2830497897912f52d245a000b58013229810c8a4181512a845b8cb6887992d9e5b3439c92a22d7a5aec69892c725c04da4a5994bd29a0534c982004f273444bc8910035⟩,
⟨409,0x33a224b0f803c41d60c806082640d0049,37,0xdb124bc068cb400ccf02d6055c61388dc16900fdca1d941825e44bd4a5994bd29a04c109cd1122006a0050b5d01801fc01ce402796cd2a8455b8b7196cf25444da496392e0⟩,
⟨409,0x19d112583c41d60c806082640d0049,32,0x191a46201fb918622904528613967902d65a44b469692033255b8b7196d12d9e5b3495112c725c04da4a678cbb2734448801a80142d7406007f01164⟩,
⟨411,0x92c3e21000758368182099,6,0x8a5016b2d1a5a48a678035⟩,
⟨463,0x8743f010007c83ac1b40c105b826410e040,14,0x8968ed621b657f48571639143058049b494cf260844bc8910035⟩,
⟨552,0x12583c41d60da0640304132087,27,0x435c8f48e9a2c6e57ec0e7915024bc5a78b400107263650ec97912f5033652cca5e94d02608013c9cd112f224400d48b20a88⟩,
⟨409,0x92c1e20eb0640304132049,15,0x1e640cc8739254452101140d31258e4b809b4804f1b965ae80c00fe0⟩,
⟨337,0x67441e20eb0640304132049,10,0xa887990e724a8869892c725c04da40278199⟩,
⟨975,0x1a6f08003e01d60c105b82641000740340124070037,27,0x435c8f08fa62c7824d0994893d184e25f846f0fe0299e5b40b6594d6260844bc89100352b885b8cb6796dc1b265b5cb6896cd⟩,
⟨1070,0x6eac4940f807883ac1900c105c0280102079,21,0x167d24bc58e48f291e626524de46dc8db514de29b8a5994bd2608013c9cd0035146c4c6c64d8cbb⟩,
⟨975,0x1a6f07c03c41d60c806082640d0049,35,0x59f492f16a725ea4e7888f8db51af8360461383cf11bc10b86c994b3297a4c10027939a225e448801a931b11c8237064d8cbb146c0664b6b96d12d9a5710b7196cf⟩,
⟨1074,0x668823810007883ac1b00cd0500104022005,9,0x16792d22322c97900d9283032ec9820035⟩,
⟨189,0xd3783c41d60c806082640d0049,48,0x25e45a48a148fa61714433455705c619940a7805681a3031610d45a4043205520f6405e8e7022a036681e7956e2a505b8cb6796cd1a624c109cd112f224400d418180141b965ae80c00fe0146c237098d8c9b033232ecb5e8151⟩,
⟨975,0x668b2ec0f907883ac1820990340124082029,40,0x9d603b855d8019053c01f806e018b086a2d1cb6b84322dba5630ab615232dc65500a9e954201900f6473811501b3432ecb6594d62608156c9cd1122006a372c157030302760050b5d0fe0⟩,
⟨1295,0x35919d0cbb03c41d60d806082dc1320900340124082029,32,0x23cc3e9c8d191c90b8c1a1401800bc03162d1c219150c2a465500a9e840e01900f64b6594d626084e688979122006a5af4157030302760050b5d0fe0⟩,
⟨1306,0x1e20eb06c0304132091,10,0xb490fa225e442a47f01304273444bc8910035⟩,
⟨1295,0xce865d81e20eb06c030416e0990340124082029,12,0x1ac605406b996d7081c143c1ec851a299e0050b5d0fe0⟩,
⟨1310,0x4940f807581a009202900e8044014005,31,0x2cac6db8aa203160c600570a750060548cac780702a7a55081f6007c081c032069896d32daa5b40b6594d611c8237064d8cbb146c0ab809d80ec⟩,
⟨189,0x3c41d60c806082640d0049,48,0x274c507080993ac1ca65954b1f914a2bd257d4b47168f2d1a5a4897910a907b214782e301ad228c143c1e7873b017a4b1ca5994cf299a5034982004f2734448801a83030028372cb5d01801fc028d898d8c9b033232ecb5e8151⟩,
⟨189,0x1e20eb0640304132049,20,0x269e5a6c7d411502d1e5a4868792f61628345005e8fe0299a5338982004f273444bc8910035⟩,
⟨337,0x1e20eb0640304132069,34,0x76b969b2c005a3cb490ad01a1e4bd83d08d14296652f4a6694ce26084e6889100350e76013cb6b8d651ae65b4456e94d61b965ae8b5d96bd29a82b7805e8fe0⟩,
⟨384,0x4960f10758320182099,10,0xa4202281b965ae8b5d96bd29a82b7805e8fe0⟩,
⟨189,0xf10758320182099,44,0x120810b86138d910a3439c01ec88dc0190326c51b018002a25710aa10dcb00285b8cb5d0d652dba5b70b5d8d732dae5af4b68873b29a82b7456f00bd224444bc6988fe0299e32ecb6816cb29ac4c1001a804f⟩,
⟨337,0x8003c41d60d80500264122087,6,0xb490e7225e442a49820035⟩,
⟨384,0xce803c41d60c804c821c090041,31,0x3b2c6878d14019203201ec81512a845b8c6b296dd1ae65b5cb68873b150e2b2c56e8ade29ac4c100278013224a00d4a420c42272c02f4b5d96bd⟩,
⟨409,0x2000f107583681900a004c821c0d2049,6,0x6878ecb16283450982004f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨552,0x34dd9d007883ac1b00c804c824010e041,34,0x5a396d70c9a10c8b6e950c2a465b8caa0153d2a8403000cc877102761d5439d8a871fc05b2ca6b004f0026449401a9484137606001fe03d92d765af49cb00bd⟩,
⟨409,0x33a010007883ac1b00c804c824010e041,33,0x7ed0e04106020a80bc169003202190199258e4b800278013224a00d4a42099b13764da40c003fc07b25aecb5e9396017a5b34a8715282a845b8cb678228⟩,
⟨384,0x19d007883ac1b00c804c824010e041,26,0x5238b0e1b6a2bf86c8949c29360664b6e15c42dae5b8cb6896cf2d9a08a069894cf2da05b2ca6b003518844e5805e8180⟩,
⟨384,0xce803c41d60d8064026410e041,17,0x12ee24bc5a48b40149b1ce405448548180296652f4a6694ce2608013c8928035⟩,
⟨384,0x67401e20eb064026410e041,22,0x97b0a8724bc5b34b46967b2da245288a6115003005210a5994bd299e5334a671304006a013c9cb00bd⟩,
⟨366,0x1e20eb064026410e041,43,0x4bb892f16922d00526c739015121520f648a603c8137426e44cd82872da2103809d82ae0f322b78b66816e0e724a880c00d31258e4b809b494b3297a5334a6714d3260800d402782f90ae04e5805e8013⟩,
⟨384,0x1babdbf6b242020f10758168092029,6,0x3c30d9315fc526c01a96d7⟩,
⟨337,0xf10758320132087,56,0x18f659e4b0316912d2450989790b2d28762d2046e00940ed21214147841007b205440c0013b055c1e64aa1114c0e745b8cb68898f15bc5b38b6796cd13763108a421125145e28cc518016e002634c496392e026d25340a6a8cbb260800d4027916405f215c09cb00bd⟩,
⟨189,0x7883ac190099,43,0x260854813b25e40a1caa116d703000ab83cc96e32da21ce44cd8ade2d9e5b34b5e96e0188226e851792a62d765a44a6916ba1b92372c0a882f90ae04e5805e8d31258e4b809b48fe029a64c1001a804f⟩,
⟨16,0xce8892c2000f1075832010c05a,42,0x46e0010009450ec5e2125e0a6a146c97912f509f25a44b3f96ba1b92372c7f014b3297a5340b5f14d3260800d405e87991a620ab839c804f15bc0c04b6896cd2a3655b8b7196cf25444da496392e0⟩,
⟨74,0xdebea741e20eb06882600d005a0248090010005,20,0x680f645e704f9157614d414f02a003162d205c510a9283050a45e216be29a600d4b68956e⟩,
⟨337,0x67444961e00e006682000eb06802600d005a02c8124052024,30,0x27b11a322ec28888f49357230645e45180287133613746400afe0a6a309ca698cbb260800d415703012da25b349511369258e4b802b81164⟩,
⟨366,0x92c46221d0f004001f20eb06d0340182040,18,0x8dc1176033a041c8c1935728dc4b80a679636144445e401a936922c85818b1e1304⟩,
⟨384,0x19d112587c42000eb06802a013006802c0124030005,46,0x3e60189031a1ed066786e10dba09cc6be077205c8364c0b70db5144645e451802871336137427c14d3260800d415703012dae5b44b6695422b885b8cb6792a226d24b1c970057022c804ec39c968d2c0c5a48b3c9691⟩,
⟨409,0x1bd7d4e878039819a08003ac1a00a004d81680920450120050010005,14,0x8bb91861814506801b8b43179c2d200c6018b1554533401a96d1⟩,
⟨16,0x674449610007883ac19005a,51,0xd6c596941117180078150019909901a88024827301d603c801e051b03000544b3c96552c785818b48968e2d244bc8025013b00260040a680cbb260802f4b6687991a620ab839c804f15bc0c04a8d95422adc5b8cb6792a226d24b1c9701164⟩,
⟨74,0x11884001d60da06082dc140040,2,0x99000b4⟩,
⟨16,0x33a224b08003c41d60c8,53,0x4a11a8055cb490cca25e40634854801e07660f641a984090f681b841398a3001d604ec035001413360b8428d96ba0b22179c2768c41188000408b205701fc05af8a699304006a02f43cc8d31055c1ce40278ade06025508b7196cf25444da496392e0⟩,
⟨163,0x33a223108003c41d60c105b8280130068024810406e029,40,0x3c03bc1af00a31ca642a43ad03d9031a266c27c8ccf050e02fc0ab8150019004ec0098dca2bea3f80b5f14d3260800d4b6702ae06025b5cb6896cd2a365508b7196cf25444da496392e0⟩,
⟨152,0x33a223008003c41d60c8,43,0x333c0d181571b0a02605a40d9a2152506092f12f225ea5aa8b491680296652f498200352d8a1e6469882ae0e72013c56f03012dae5b44b6695422dc65b3c9511369258e4b8051b139611b8326c0080cbb⟩,
⟨16,0x19d108003c41d60c8,35,0x13e41ec80bf0190420400980a31b94026098d88dc19364e5851b00101fc032ecb5f14d3006a02f41808ade0f321ce40278d312a365508b7196cf25444da496392e0⟩,
⟨16,0xce883c41d60c8,20,0x7a415c06da8d9314604e58a4e149b27340040b6b96d115bc5b3cb6692a2258e4b809b48035⟩,
⟨84,0x8083c41d60c8,18,0x6878b1400a82b780bd815829364e6801a804f09f602f400a16ba2d765af40080fe0⟩,
⟨152,0x34de0f10758320180049,55,0xf305a4165a2c0c57d40c5968d2d24132000f12f204e60350079035607ee04ec28d87990e74263c0bf156e2a84546c29a96e32da25b3cb668d3126d25338a68140d19764c1001a804f1b9603ac00a0fe000a831084dd9396055813ec05e83032d745aecb5e8010⟩,
⟨163,0x1a6e07583201800980340124052005,10,0xb7195422dba053c0d5876029a24e5851994d5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨152,0xf10758320180049,52,0x1b6a272c78d863928765a98b0301ba02005a38b4696922dc64bd83bd8d14014605983b0013b0a285344295073b146602606989369299a5338a6814d52da05b2ca6b1304006a013c6e5801601d60050b5d16bb1fc013ecb5e80bd00a852109cb0010⟩,
⟨152,0x7883ac1900c0,49,0xf1b2d4c58186da968e2d1a5a484e592f20c7250ec0dd01002dc65b740b316d70ec004ec28a16d129a214a839d8a3315ba2b7804c1484272c4da4a6814d629aa4c1001a804f1b96005807580142d745aec7f004fb2d7a004005e8054⟩,
⟨163,0xf10758320090041,45,0x1000d0e1d7c8d1937923ca345005f91c902e417fc98d88dc04a6034064d8a8819764c1001a80eb00283f8002a009805540c0cb5d16bb0a361cec56f004f09f65af400800bd2a365508b7196dd2dae5b4456e94d6⟩,
⟨180,0xf10758320090030,52,0x26360128a1d9692190c4d5c97b054b184e3450237027a299a5338a680cbb2da05b2c98200eb00a80aa8181851b09f602f409d873b15bc013c00a16ba2d765af47f00d651ae65508b7196dd2dae5b4456e94d6290831088ff8a360146004004c0035⟩,
⟨163,0x7883ac190048,60,0xde36e42ff892a08b4364c2a583d102dc235498d8db52cf20128afa8a232d225a34b4912f221520f6420800b429a247fc6211484146c028cae2151b2dc65b74b6b96d10e762b7456f12c725c05340b6816cb29ac4c1001a804f1b9603ac00a16ba2d763f8027d96bd002002f402a0098⟩,
⟨180,0x1b23ce804001f80f807583201820a804c0124080038,27,0x36e40378d980bfe25c012915c41af8058858a05371b6a5b8c6c996dd01d600507f002ac09f60c0cb5d16bb2d7a47fc51b0035⟩,
⟨336,0x4cc0f10758320080029,62,0x5b303cc191a404c8bb11991ca617fc350025201a804043c38534016805b851116792cb458f0af496062bea288cb48968d2d244bc8a1d92c726d25338a68140d19765b40b6594d62608013c6e580eb00283f8002a02ac01460c0cb5d16bb22c8521062111ff146c026001a851b09f65af400800bd⟩,
⟨216,0xf10758320080029,38,0xb7180942dba0f645a385350a6842a4a0c00d825e45a48025131b11b8054009d96d02d96535898200eb00285ae8b5d8fe009f65af405e80540146521062111ff146c004004c0035⟩,
⟨336,0x1f007883ac190040,27,0xfdc68a12f225ea4c1001a80142d745aec7f000540a6a5b44b668c42146c028c27d96bd002002f4ab716e32d9e1cec06c004f⟩,
⟨180,0x7883ac190040,35,0x2d00b7052328761c2098d96790094288cb48968d2d240540b6b96d12d9a1cec06c099b23fe26eca420a3626d253409820035009e13ecb5e8010017a015004c00a3⟩,
⟨216,0x35939d011887f82000eb0608260092041,43,0x26422c04cb07b21d9412c05f70d0e17188d188f723cc36e48e482920bfe094c0b9151b2dc65b746b996d7260800d46e580eb00283f8015603032d745aec29384fb2d7a034046e131b19362a2065d963c⟩,
⟨336,0x37af9a20fc07002000eb06403041500a00248104052019,24,0xb8c09700d68c271298343c58a0d14017e5508a8d930400283f8015603032d745aec06808dc2636326c5440cbb⟩,
⟨337,0x11888742300f10758320140068,53,0x4320052309c1ec83a004b817dc7d006870b8c468c8f3152323923ab0a9e85ff049c094c9b494d62608372c07582ac0606149c27d80d011b84c6c64d8a88197658f009d873b2d9a5b4406c16ab0168028c04c0054017a013c00a16ba2d765af40080fe0⟩,
⟨336,0x4620f107583401900a0,52,0x1900f64a9f82562a300544b6f877b29ca5b8c0a80d31296652f4a6796d32da05b2ca6b0dcb01d600507f002ac09f60c0cb5d16bb2d7a237064d8a88197657d4b1e169b2d1e1cecb6696d101b05aacb4692f2260802d0051809800a8004005e804f⟩,
⟨216,0x23107883ac1a00c8,50,0x141077b004601f042516e30b8c17fc1ec817902e446788e210810d44054009d873b2d9a5b4406c16ab2d1a4bc869896d02d9653589820035009e00507f000540558028c18196ba2d76149c27d96bd002002f446e0c9b151002d004c0cbb⟩,
⟨336,0x67401d60c1054028412005002080e0040008,23,0x2128117150b2d9e01f0a8c16e30b8c03480bc8172233c00d400a16ba1fc0237064d8a8819760f64b5d96bd⟩,
⟨337,0x37540eb06883301500490208080022005,14,0xa8600bc2a802d1c20700c82dae1cec68916dd2d9e5b2ca6b0035⟩,
⟨216,0x11883c41d60c8,51,0x1d9418b8b4700f802b42e30db523464de48f311c902ee54a0a8d96e302a205401ec86a0215250605e200d82c785b2ca6b1304006a013c07580141fc0015015600a306065ae8b5d852709f65af400800bd01a0237098d8c9b151002d004c0cbb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨16,0x3c41d60c8,72,0x13aa1d945cd0b8a2da23328b6680e80e76132c0640039139629c4aec15422a3636d46dc96e302a202841ec86a026b84cb085494182852497868a12f225ea5ac0b5516a42d245a0006c131b11b8326c2938a8801680ab0051809800a803ac00a03032d7413ecb5d96bd002002f40278d3126d23f80a5994bd299a32ecb6a96d02d9653589820035⟩,
⟨79,0x33a014008083c41d60a802c8104040019,13,0x16d12d9a152c32f0c42272c526c9cd0dbf2da05b2ca6b0035⟩,
⟨84,0x6eaf3a021d0fe06682000eb068021c0820290100064022005,18,0x4e58db50c723c6c0dd0a882908326c080040e027632ec01a80162ab85b8c29380eb⟩,
⟨152,0x35939d012584702000f1075821c0b20560208064022005,32,0x1b232449db14661e222fcc9f993fd17f82f382a58c3118845210a598cbb2da05b2ca6b13e4006a5af4613963f2c945a6cb4796792d224ba00081304⟩,
⟨79,0x37579d007883ac1500980438104022005,43,0x2b82e30c571902322c0b905ff11b8094c64d80982da25b3439d80542cf25a98b0316912d1c5a34b4912e8009e092002d00eb0a4e309c27d86a0030432ec98213e4002000d4a8d95282ab85b8c22316bd⟩,
⟨84,0x668823810007883ac1400990438104022005,21,0xc9b1c604c6c6458ed02cf25928b1f96002d225a3cb49043225d032ec98213e4228200d47228010⟩,
⟨152,0xdd5e7401f80f807583001500800208080022005,25,0x7020fda1054317864c0192260c6c996d71aca5b446b796cd0cbc4b1c97015422ab85b8c4e58db5133626ec9cb1369⟩,
⟨79,0x1babce803c41d60a80438104022005,14,0x1fe0098272c5270a4d939a1b7e0150892804f2d7a00d4a9416e3⟩,
⟨84,0x6eaf3a224b10e87f03f01e00cd04001f20eb07403601a0098048021c08203001600a4048008,29,0x5900c72266c4e587b41b6a09d078d88d426364ccc6400683151045902b814d3197600d4aa1155c2dc61dc4b6896cd25444da496392e0⟩,
⟨79,0xdd583c41d60a80438104022005,59,0x3bc8cf00e8139647c03750d8501a0326c9cb00541dd24fc0a4d96792d4c5a6cb030d932d225a38b47968d2d24030806492ee199e5b5c68a027905ba5b4402d80c8081c1dc409d96cd0e724a88b62804f258e4b809b494cd299c32ecb5f14d326084f90008003500e25508b718446⟩,
⟨79,0x6eac1e20eb0438104022005,26,0x27c00a222824fb06138c9b1e104c6cb47168f1df44bb891e1287009e533ca6694ce29a632ec98213e4002000d4a8d96e3⟩,
⟨84,0x1e20eb0548244110087,35,0x5098596903816c848149db0f271cae4ef8784163f2cb457d498d8fb32d1e5a34b490efa1cc63c00977123c250e3f80a5994cd299c5340a068cbb26084f900080035⟩,
⟨152,0x4cc1f108c03ac1b20c90540104020005,21,0x1010d0c1ce48ed84f807ba326c7f014d31976309c8a081ad2bea5a48a22168d27d04fa801a94cf⟩,
⟨162,0x496118075836c15009c04c0160082005,8,0x2021a1839c91db290813e07f014d3⟩,
⟨152,0xdd5e5d83e20f10758364082005,63,0xd9c5e70610024a17f427216d116ea36d409501012d9a39981d0101b0e724a8879a8e520d0c05d0840939a1cf24e5805108e42636237004c0c402d4c5110af495f52d1c5a34b4912c725c04da4a67940d2d7c534c982151b2a5e5b8c02a03d907ac013c6e596ba1fc0309c8a081ad27d04fa80080035⟩,
⟨152,0x6eaf2ec0f10758364082005,37,0x144a1b2602885238db5272c3450a4e139a25dc4ba004c13ea27d006b48a093f0184e5334a6716d02d96535898213e4006a546cae216e300a80f641eb004f0020372cb5d0fe0⟩,
⟨163,0x375624b0f803c41d60a804e02600b0041,25,0x6872d7a1978a6a16cd2da25b5c6c98a471b6a3450a4e149b1b7e4bb897414cd299c4c109f20010006a5570ae216e3⟩,
⟨163,0xdd5892c1e20eb06d0270130091044021c0b0041,13,0xf351cb841f08b296062bea5a480519369260800d402a1164⟩,
⟨180,0xf883c41d60d804f0274122087,18,0x8d60e7a1cf859e4b25163f2ce057d4b48968f2d1a5a48a59930427c8004083c8035⟩,
⟨163,0xdd5892c1e20eb06d0360130091044021c0b0041,28,0xd101978a6a16cd2da25b5c6c98a471b6a3450a4e149b1b7e4bb897400b42332028ca6694ce26084f9000800352ab85710b718054⟩,
⟨189,0x1a6e12585001d60a804f0260100041,3,0x1a2032f14d4⟩,
⟨180,0x375797612583c41d609d04c0164082005,64,0x5da1d1c3a28739111e1828b5e8170199e136826e84fb179c33f42a5895b12fe16644c18d932dae5b4449b16cd017a272c6dc8db51a285274a4e149b1b7e4bb897400b4233217ac69894cd299c534cb6816cb29ac4c109f2003500e25570ae896e300a80f641eb004f0020372cb5d0fe0013015c08b20a88⟩,
⟨189,0x92c2800f1075836815009e04e02600b2041,21,0x16d12d9a152c05e949b1b7e4ba0b481604187a459427b136929a65b40b6594d6260800d40081164⟩,
⟨201,0xdd5eb244600fc07c03c41d20e106d036019209f043820008201b,15,0x3c507798bfc1b0630c44ad897f0b32260c6c996d72ba25b8c68a0db5⟩,
⟨163,0x1babcbb092c1e20eb06d0260082005,38,0x34396bd0cbc5350b6696d101925270a4d8dbf25dc4ba0b4895f52be8395c72e107c017a02d005194cd299c4c109f200352ab85b8c02a03d907ac013c0080dcb2d743f8004c0570⟩,
⟨162,0xdd5e5d84960f10758260082005,46,0xb3c8c802d22526c977054b1a285b4403516cd13361ce495100a21372521027c11b21880028c96392e026d25334a6714d319765b40b6594d626084f9001a80712a365b8c02a03d907ac013c0080dcb2d743f8004c1164⟩,
⟨163,0xcd83ac1b009c04c8244110087,10,0x7300f491e5a57f4b009603258e4c108378035⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨180,0x1d60c904f8264122087,8,0x2be6395caff0e5c1d6e4c108378035⟩,
⟨163,0x1d60da06c027813809b04c8244110087,3,0x45940519369⟩,
⟨189,0x69b849610107883ac16c0a80340104070005,11,0x52c3b008d029a21cec96392e026d22a20a4d8035⟩,
⟨201,0x12586441e20eb06c026412208804381f4082005,47,0x2f384ad8c422dae2350b6889362d9a02f45f98e962636419489613561318582070715f1299e534002a0dbf29365270a4e8e712c84593468a12ee2d245338a6690cd014602d063f167a1ce44c109f2001020de00d465d9164⟩,
⟨162,0x6eaf2ec24b07883ac082005,31,0x46b073d0e7c0192028c05a0c7e1b6a59e8b3a164d2c8452707390e7120de02888b214b319764c109f2003507ac00401ec804f1b965ae87f00098⟩,
⟨152,0x375797607883ac082005,32,0x276e40787ba0e6619163cd472916792c9458fcafa96912d1e5a48974108127344e58051009807b20f580278dcb2d743f80a598cbb26084f900080035⟩,
⟨162,0xdd589281e20eb0500104052005,43,0x47c09f80d930f42345005f94b3297a4f90038951b2a845b8cb6296d72da25b3495116bd2d764da496392e001a0237027c8ed01b943f80b00169225d04e689cb130400204c6c64d8cbb006a0260b5f14d3⟩,
⟨163,0x6a01e20c906082dc152087,2,0x7138e47⟩,
⟨162,0x375624a07883ac082005,30,0x9602aa09f24488051073901463728b12169211c84ba098d88dc2734326c9cb0fe019765af8a699304006a0040038951b2dc65af4b5d8098⟩,
⟨180,0x375619807883ac16e0a00438104052005,33,0x132123e0526c6c987a11a2801a827c8ed0296652f4b5f13e400e25b14b6b93ed290600d400816d12d9a4a88b5e96bb258e4b804cd89ba0144534c04c1369⟩,
⟨79,0x1bab11883c41d60b70438104052005,46,0xb48169c25dc4ccca4d8d140a9601a808083ad222c1a8805a16062c003f80a6694ce2da05b2ca6b130427c801c4a8d96e322c831049f69483006a0040b6896cd25445af4b5d92c725c0266c4dd00a229a602609b4804f⟩,
⟨106,0x34859d10758104062029,3,0x1ed03a38745⟩,
⟨180,0x6eac2020f10758104052005,35,0x1740dd82870f4236e46da81461b265274a4e149b1b7e52cca5e8035002c5b14b6b96d12d9a4a8896392e0151004ec3b8806a133626e805114d326d25af4b5d8098⟩,
⟨201,0xdd5ed4b6460fc07c03ac18004101b80c0052005,14,0x40706eb12fe1e8453701461b2652cca5e955c2dc61dc44e58db5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x82010001f803e025800f401e003b007400e401c0037006c00d00190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b00150028004c0090011001e0038006800c001600280048008000e00180028004000600080008000 else 0x110021c04300850108020c0410081010001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001b003580bf00d201a0033806600ca0190031806200c2018002f805d00b8016c02d005900b0015c02b005500a601480288050009c0134026004b009201200238046008a01100218042) else (if page<3 then 0x19e033806680cc0196032806400c7018c031406200c30184030406000be017802ec05d00b9017002dc05b00b5016602c805880b0015e02b805680ac015602a805480a8014e029805280a40142028004f809e013a027004d809a0132025c04b00950128024c04900910120023c047008d0118022c0450089 else (if page<4 then 0x2240444088010f021c0434086010b021404240840106020a1d9408201030204040408000ff01fa03f807e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039007180e201c2038006f80de01ba037006d80da01b2035c06b00d501a8034c06900d1 else 0x2ae05580aa815402a605480a7814e0192052c0a501490290051c0a28144028605080a08140027e04f809e813c027604e809c8138026e04d809a8134026604c80988130025e04b8096812b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a0113))) else (if page<8 then (if page<6 then 0x7ee06600cb8196032a06500c98192032206400c7818e031a06300c5818a0312062004c00a2030e06180c28184030606080c0817f02fc05f40be017a02f205e005e817702ec05d4301017402e605c80b8817002de05b00b5016902d0059c0b2816402c605840b0015f02bc057405a004f02b8056c0ad0159 else (if page<7 then 0x3bc07741ee01db05e607680ec81d803ae07580ea81d403a607480e881d0039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d481a8034e06980d281a4034606880d081a0033e06780ce019a else 0x43c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df)) else (if page<9 then 0x4c0097c12f025d04b8096c12d025904b0095c12a825404a609481288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148227044c0894112022304440884110021f else (if page<10 then 0x5440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305220a40147828e051a0a30145828a05120a20143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c1310261 else 0x5c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a3)))) else (if page<16 then (if page<13 then (if page<12 then 0x64a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e3 else 0x6ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326) else (if page<14 then 0x74a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b38366 else (if page<15 then 0x7d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f6c1ed03d907b00f5c1eb03d507a80f4c1e883d0079c0f341e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6 else 0x85610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea))) else (if page<19 then (if page<17 then 0x8de11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198431086010bc216842c else (if page<18 then 0x95e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c82388470 else 0x9de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0)) else (if page<20 then 0xa6614c829885300a5c14b4296052b0a5414a429405270a4c149429205230a441484290014c0a3a147028d85190a30145c28b05150a28144c28905110a201438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f0 else (if page<21 then 0xaea15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05380a6e14d829a8534 else 0xb7016dc2db05b50b6816cc2d905b10b6016bc2d685ac0b5616a82d485a80b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e0afa15f02bd857a0af215e02bb8576))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xbf617e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b9 else 0xc7c18f431e063b0c7418e431c06370c6c18d431a06320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30086000bfe17f82fe85fc) else (if page<25 then 0xd041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a433406670ccc199433206630cc41984330065f0cbc197432e065a0cb2196032b86560caa195032986510ca0193c327064d0c98192832486480c8e191832286430c841904320063f else (if page<26 then 0xd821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a103418bb6 else 0xe041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8436f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c2))) else (if page<30 then (if page<28 then 0xe881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487070e0c1c143820703 else (if page<29 then 0xf181e2c3c507890f101e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b207630ec41d843b0006a0ebc1d743ae07590eb01d5c3ab07550ea81d443a7074d0e981d2c3a507490e901d1c3a30745 else 0xf9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d)) else (if page<31 then 0x101e2038406880b1014202402f0808100e201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf else (if page<32 then 0x10ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844107e20f841e883c107620e841b0835106820cc4190831106020bc417082d105820ac4150829105020984128824104620884108820103e207840e881c1036206840c8818102e205840a8814102620484088810 else 0x113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21e843c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c2218042f885e10b8216842c8858)))) else (if page<38 then (if page<35 then (if page<34 then 0x11be237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e else 0x12442484490091f123c247448e091b1234246448c0917122c245448a09131224243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47088e0) else (if page<36 then 0x12c625884b0896012be25784ae895c12b603944ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024f849e893c127624e049b8936126a24d04998932126224c00b6892f125c24b4496092b125424a44940927124c24944920923 else (if page<37 then 0x1348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c1098112fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b28964 else 0x13c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a5))) else (if page<41 then (if page<39 then 0x144c01285128a221440287c50f0a1d1438286c50d0a191430285c50b006f020e284c509014d142228405070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc0e7806e13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e5 else (if page<40 then 0x14d0299c5328a6414c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a3602dc28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27 else 0x15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15165b945450a8915102a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee2d0453a8a7414e629c85388a6f14dc29b05358a69)) else (if page<42 then 0x15da2bb05758ae915d02b9c5730ae515c82b8c5710ae115c006a856f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac else (if page<43 then 0x16642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458b8b1616262c485888b10161e2c385868b0c16162c285848b08160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af215e22bc05778aee else 0x16e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b33)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x17682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b74 else 0x17ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb5) else (if page<47 then 0x187230e061b8c36186a30d06198c32186230c06178c2d185830ac6148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf7 else (if page<48 then 0x18f431e463c0c7718ec31d463a0c7318e431c46380c6f18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a else 0x197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632446480c8f01a032386468c8c191632286448c88190e32146420c83190432046400c7f18fc31f463e0c7b))) else (if page<52 then (if page<50 then 0x19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a033386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc else (if page<51 then 0x1a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2034386868d0c1a1634286838d061a0a34106818d021a02340067f8cfe else 0x1b1e36386c68d8c1b1636286c38d861b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5a006620dc3ce8d541aa435406a78d4c1a9635286a48d481a8e35186a28d44)) else (if page<53 then 0x1ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d90 else (if page<54 then 0x1c2c385470a0e131c2438407078e0e1c1a38307058e0a1c1238207038e061c0a38107010e011c00201802a0dff1bfc37f46fe0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de31bc437846f00ddf1bbc37746ee0dd91bb0375c6eb0dd51ba8374c6e90dd1 else 0x1cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c5e38b87168e2c1c5638a87148e281c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e17)))) else (if page<60 then (if page<57 then (if page<56 then 0x1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d18196c7458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e791cf039dc73b0e751ce839c87378e6e1cda39b07358e6a1cd2399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e59 else 0x1dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed4080c3b4c7690ed11da03b3c7670ecd1d983b287648ec81d8e3b187628ec41d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d) else (if page<58 then 0x1e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c3078580a31e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba07738ee61dca3b907718ee0 else (if page<59 then 0x1ec63d887b08f5f1ebc3d747ae0a761eb63d687ac8f581eae3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f22 else 0x1f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b70f6d1ed83dac7b50f691ece3d987b28f64))) else (if page<63 then (if page<61 then 0x1fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea07d38fa6 else (if page<62 then 0x204e40988129024204640888109020203e407880e901c2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe7 else 0x20ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028)) else (if page<64 then 0x215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c849109121204238846908c211642288449087210c421084190822102420083f907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a88349068 else (if page<65 then 0x21da43b087590ea21d243a087390e621ca439087190e22dc8438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810ad else 0x225e44b8896912c225644a88941127224c4494892112322444484890111e223a447088d911a2232446088b11152228444c88901dc22224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d0899819b02d644c88989130 else 0x236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922ec45d48b9917222e245c08b7916e) else (if page<69 then 0x23f447e48fc11f723ec47d403691f423e647c48f791ee23da47b08f591ea23d2479c8f311e423c647888f091df23bc47748ee11db23b447648ec11d723ac47508e991d223a247408e791ce239a47308e511c92390471c8e311c52388470c8e091c0237e46f88de91bb237446e48dc11b7236a46d08d991b2 else (if page<70 then 0x247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb else 0x24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e123b))) else (if page<74 then (if page<72 then 0x25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127c else (if page<73 then 0x25fc4bf497e12fb25f44be497c12f725ec4bd097992f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd else 0x26804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff)) else (if page<75 then 0x27084e0c9c1138127004df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8936f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134a26924d209a3134526884d0c9a11341 else (if page<76 then 0x27884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e589ca939427264e489c8815827204e3c9c7138d27184e2c9c5138927104e1c9c31385 else 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd00204f709ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c5)))) else (if page<83 then (if page<80 then (if page<78 then 0x288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a1194222842507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405 else (if page<79 then 0x290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289a5130a25944a28925120a239446 else 0x298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b2932526001a9497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487)) else (if page<81 then 0x2a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b05358a6a94d429a65344a6814cf299c5334a6614cb29945324a6414c7 else (if page<82 then 0x2a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca851509 else 0x2b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa51549))) else (if page<86 then (if page<84 then 0x2b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac51589 else (if page<85 then 0x2c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c9 else 0x2c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb051609)) else (if page<87 then 0x2d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb251649 else (if page<88 then 0x2d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb451689 else 0xb7196e22dc25b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c9))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 26, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5658) : wantedMask i=outRhs i := by
  by_cases hh44 : i<2816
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
      · by_cases hh38 : i<2432
        · by_cases hh35 : i<2240
          · by_cases hh34 : i<2176
            · have h := outPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := outPg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
          · by_cases hh36 : i<2304
            · have h := outPg2240 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · by_cases hh37 : i<2368
              · have h := outPg2304 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := outPg2368 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
        · by_cases hh41 : i<2624
          · by_cases hh39 : i<2496
            · have h := outPg2432 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · by_cases hh40 : i<2560
              · have h := outPg2496 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := outPg2560 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
          · by_cases hh42 : i<2688
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · by_cases hh43 : i<2752
              · have h := outPg2688 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := outPg2752 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
  · by_cases hh66 : i<4224
    · by_cases hh55 : i<3520
      · by_cases hh49 : i<3136
        · by_cases hh46 : i<2944
          · by_cases hh45 : i<2880
            · have h := outPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
          · by_cases hh47 : i<3008
            · have h := outPg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · by_cases hh48 : i<3072
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
        · by_cases hh52 : i<3328
          · by_cases hh50 : i<3200
            · have h := outPg3136 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · by_cases hh51 : i<3264
              · have h := outPg3200 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := outPg3264 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
          · by_cases hh53 : i<3392
            · have h := outPg3328 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · by_cases hh54 : i<3456
              · have h := outPg3392 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := outPg3456 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
      · by_cases hh60 : i<3840
        · by_cases hh57 : i<3648
          · by_cases hh56 : i<3584
            · have h := outPg3520 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
        · by_cases hh63 : i<4032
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
    · by_cases hh77 : i<4928
      · by_cases hh71 : i<4544
        · by_cases hh68 : i<4352
          · by_cases hh67 : i<4288
            · have h := outPg4224 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · have h := outPg4288 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
          · by_cases hh69 : i<4416
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · by_cases hh70 : i<4480
              · have h := outPg4416 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg4480 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
        · by_cases hh74 : i<4736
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
      · by_cases hh83 : i<5312
        · by_cases hh80 : i<5120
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
        · by_cases hh86 : i<5504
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5860, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank31189) j)) : ∀ i<5658, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
