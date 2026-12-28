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
    let pair : Nat × Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x70802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070231bc029e5d01830e0a0730080317318b37202069011e080301b501cb2fda01b0300e020827222d19210d0401c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190403348b01e10f0c03018128100c090230e002cb20510f072907033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020100804050201af2902050307100f0702030b010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef03aa080f7a05021001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,559) else (0x1e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090201b718082804032f33fb42025a193018080410570a4f270a0e070401c038020501c0300807100f050701061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040220581e020608020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c102505023484671040392f06033485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719070a033383224f13291004210802318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a4020101803050b00,494)) else (if page<3 then (0x3192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040301c027020431c61b213807180818080334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060202e933b40c022c030c300a170a0301c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a11060301af11200110050301c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032d01f72f8502af0401d70a1e08032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080231881f1c0445572907080271018007071206060201872d02a52d32a8045c350803378a04251004032eef02b33d0183201f05030c0901071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c808050600,573) else (if page<4 then (0x1c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f85049301120507090201c021170106050204872f8503ea0c38050336fb0417030436f60c142404032d3488713e2e020208070c04140c012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f8502b32008051142285f090233fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c1406030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070232983706022050491f0c050a00,585) else (0x1c11e020401ef010801bd2001b608120807120e090201da071f030403050202021b060401d603050210080719080301c01f0811040303860d01020712060711080a03592f34a7040d2b7f0a08040907060a215827090107070b0231a93001873a0701062408012d33f901df120e050301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d080705080201c01f190703021f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a02318a018040200f05035c02fd31d9780f0910170a0707090c02328a0e1808060c17110705041b0c01318a0180370a1621011a080133d1611638040236da250335040301bb140c21040332a55940241b091803180901039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345071014050800,604)))) else (if page<8 then (if page<6 then (0x2a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060104b53185020432e102d90601aa04022ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f17060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a11100304593b09012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080130a302ca1006350e402709330a0131b87a060859050201f92f8503b3372a050201f92f8503b337092106025a3195202009180f30080331b87a0640170a060201e133842a061c06085009090204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f1805032d33a402840838410e010207180b04030c090315050407080a0f080719070204872ee903a728084f060333c6280f06220811070204b52ebb03cf08103f050c2b090132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050235aa100601aa040332fa02c006343046060332f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f24050900,609) else (if page<7 then (0x387010702ff40201008060107080002ca150a191f09010e0a090233e10e020f110107071009040f070709070b07070202d21920070413060302de0623100509060302e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b10240202061200123c0198030102cb0f06111108182201820901018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c080102ba33bd14532450060133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807030c1217780e0234b97107010502041d080233a34c030c101844050800,563) else (0x1c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e3217220404018e32201801060f07022d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020132a701de0207070a074108022f33fb42027c30080721090236d1010703930107038b402010080601070800,369))) else (if page<9 then (0x32f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106070201c0172404110501338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d0601318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090335bf115a0711020c3a080434a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060501e32d31cf01f8071a0701971107050b0543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b6231820071806022d31d301b81f09100f3a08670a03019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b0101e019040205050707010a290609060516070201c020100f0306060130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a040205030504080c00,621) else (if page<10 then (0x1e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af14350303019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a8040201972006022d33a95001a80711100f20090333ae2901882718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b52c030534a83501aa110405180703020c0807070301e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f20090117070131e628180f11030409030902328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a07071011080900,549) else (0x33ef0f071208071917080230a403e102380710060201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f00807030213060236ef180f1107090f0702379903041701020c070236fb1b0a170304080708012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201036201032018020230010310100202018d333f03033001031008080301400103200206030120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238070109040061480c0305073507420f0f0b022d33d901d9020510080741090101e0100807040301bd01d60107120906033e090132d20180610f080c060233fe07120807053c080800,394))))) else (if page<16 then (if page<13 then (if page<12 then (0x3a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080101b7091f080a0e060236ef1008070811060336ef1008071108060336ef1008071207071f08013192740c052a11071911150a0b00,446) else (0x1c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b00f15036410080102040517210d0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b0305038c0c41030436da113c030436e60c2411040436eb010603ad300c0309180c0700,425)) else (if page<14 then (0x1c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a080435ad4737120d23060501c7081107170111070101c0201e01050c0e0700,386) else (if page<15 then (0x1e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d3320180705031108002eea1b01bb01a50a1801b9070132af01032eef038a20080189050131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012f8501bb01af141d100603318a1c03110c0309041809022eea02fb0a291f117807012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c060101e01f020501f00f0302043806012eef03aa085e2b0501500a262604022f8602f01b0f0869062a080104872f8603a9096127060132ae01801f0819480820080103aa31e80a154005060201c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f0408100a00,551) else (0x33980104329118370303019d2f8603ad022b400602202002023392026b0303339867020333b54a02033010020233b2126e030333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee0307040318070132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030331d9023b03032eef03b337400402103002022f85048a02032020020220010310101003016e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f3003061b0602348f69671d040336eb300c030907060240010320040c03012f8603a9043c1236060201d11006183008110700,432)))) else (if page<19 then (if page<17 then (0x3585064d2d3c0424070132d93303d7280b0617070236e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b012ed802b201803f102a0b0701038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a1830040213038c0502160204122b09022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b4020110600,503) else (if page<18 then (0x3920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e3130903080930140800,465) else (0x2f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c442030012c1a290a0132a7383128040130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a010603971806011130160700,416))) else (if page<20 then (0x34c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a217092001801018070102bd2f6f2f8502ca081801b108023298710b052057060202e930a402cb02120a500a064011170c015001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f26030705130702081801c00303400103200206030133ac30343e04020a08781f230506010180403f1113050240010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012f8501b301c01709220e700801308a01c0201803166f180800,507) else (if page<21 then (0x31df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a08000180010133ac30077004012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d450303180802020233cf019e030335b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032f33d4019a030320010308010334ef01045b34ed011030190600,396) else (0x39801060394010603900106038d010603883c03030e10060131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc7d02011b0600,406)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x338201be054a73050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f1e0500018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a080130da0c0180052a11031d08022f85028b01c7182009081308011010020101cf102003060f0c0701202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040334c2550b1f09080f030608110b02400103200202020180601f060b300603338f601f070a0729070330e201ef5a02019c0711072302041801021d0f003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b7018024040131b60401830303039d3c03030e101c0700,503) else (0x35b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fa8018a01c32004170a781e0900,505)) else (if page<25 then (0x32b80908460402404002022f850104432eac03ea0303019d2f86039a084805032eef03bb020432880c2f030320200202432ead01b201f8073808182009010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c020208081021040002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801019e2f85028b5543283f070232ac01804708302106010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080132ac018047083505030180403f03020418070134881b023c5f200a07022b28085009050202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f0404018040033c040432ee1031601f09060334b8757c3f03060810200900,532) else (if page<26 then (0x400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b060132b801037131b1086f04016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d06022f8602ea054a0a264007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a01042eef03b3084f040231d0150a090f2908114620210b00,408) else (0x32d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf020240010210010230080202020802013b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c090101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c09250500,337)))) else (if page<30 then (if page<28 then (0x35b10f012001a10501018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c050330d002c42107171106033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c2007013291186818040131fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040132cf3010018304022e319601c01f19290603339701046f32aa20590605012f31e03010018504280700,458) else (if page<29 then (0x1b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030310010308010301e334dd02043485010433d7018601200402021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010333ae4f0203019d2f8603bb1f4005020838020233fd010332d501047131e601aa030333eb4002033010020233ae30500f0402019d32e002043291183737040302fa21300303019d3390020433de4f07090402300808030130a402a301af0f2119060236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b024001031002060301400103100404290400,449) else (0x32c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b0602038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b20d018203025b34b37703032f34bd026b1005022d35b0020331d90187020334dd018202032f34bd027304030808020208057b07040233a75e020333d70671030401b63383224f0f050333fe010433df010535b20e79030434b9010634a90e7801070140070110010308023e030131d9018708033d050110010308043c290400,440))) else (if page<31 then (0x1c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a080235ad010634881b023c040435aa0808317f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c7087804023397022051040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e2d0200,385) else (if page<32 then (0x34ac0c2905051748070335aa1030030534a217294821171007010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b070133c43737030235b208061032301e20080201f831ce184f040332ca010433c6010532911837300709060101800103400808030134a217092048380a0631090001f00f03020438060101ff0603073105015b33b301866a0708060433b301866a0906031e070201f00f03021c050201f00f061b04022d33b101f001020c06040192020b0109050301f00f020501f106080306050301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040434b96a010d01070218080301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01866a0f031e060333b301866a0e01051c07080201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090101811e213f04022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e061c4e220e1208022f85028b0180401f20030e0801019e30b208565f0625160911063f050c0e012f86028a019f08191f29070235ad023c7f040430e201a404183f0504048931e1045c20030608300900,558) else (0x4001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a0605012d33eb01800d02200e3b080401804f20090601053208000180010133be02047704012fa002ba3505050e096f080131da350a0e04052ee902e73f1107090712560901019c32904f030230a103a3020333ae18370302019d2f8602f04b0403019d2f8603902b1f0502019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603b2030402bd019d2f8702e24f2810300801019d2f8603bb1f162a060102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002023392023b030333983702032f8a02c930080c330603019d2f8603bb1f0403019d32b81018040332a9180a1504031030020231f201d429020c0c2410310900,431))))) else (if page<38 then (if page<35 then (if page<34 then (0x34a2100729571220070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010331e6350202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f51506010f60070131b601c03828015f06010e0a11190e0907110802101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060231d702e00310080720070431b601f803030f050401a33f070710050331b601f80303120d060302b803152a040501cb380717040432f9093a03061e21070704053f070304090712070201b718290601210f070201c0380728080502182006010512010908070a0201c038072e020502101a06010e050531a501b13708101106032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219080332ee08080511191107090f0a470a0d01712fb203957c043606000180010142330200,545) else (0x5b33cf0e01202029161009035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f12060135ad01850e2a04022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070201fe010e0a0c1a06022d33a901ff0819050334a20f31480f05040199070701071206035c2d33a901807818060434a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a2906025c32c901800606730e0310090301fe010e0a0920060235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d0205080101ff020c0a2c050235aa40481e2005025c33c6211f51171e07020401022f33a3020196026401020c090435901b027c0e050534b96b020b0135060336d701061e1f050336d703041e1d0201040801400102080102780602030101b533a9771030050434a20f010729692001370900,543)) else (if page<36 then (0x34c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d060101990707080120060201f807140d0f11060134a20f0e032069060301fb04031e17050234b208204c261606025a30d80512414f08090801039a02060105080404080414080c01010605060709061a06380a00018733c82020018a050103af0102380802020602020201e107110707021a060101800a0140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c00711101709010710690b013801c70513200505071007620b0101e302a42f8502b32d233061080140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a62020210806015008012e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840050434b306111030191633080132f102047818050235ad027c030432fb02b0150a20033e0711310a010801030210020201f807050c013006012d34b96b060807042f080132f102041e01710829080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a4060819050234ab086521040334ab08066a16050334b3066a030533a73d0b070f12060201f801061110050201f80711010f21370700,507) else (if page<37 then (0x3e0204030101fe0102071820060204872d31b6043d25060301fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c230c035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060135af027a0212060a0219070a0133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d07012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05022c5b32cf01f804065b32cf7a027c071107042f5a34c9070f020e0220380a00,515) else (0x1fe01050408050201fe010c0530050101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe0109051012060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c043b0300,476)))) else (if page<41 then (if page<39 then (0x31ae2601a10e0a0723070302b11511190a0503030306082b030717080201c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a26190702010710090202ce040f0f1a18060301fd16290502110960080101140a2021015f070102b115111909011c5b080102d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a4161019070a15070302a515101905020a10080409050a070210070a0f080502590d0101f72eac018b0284040f090405570a012e338f0818040230f301f9261907050501991629050202180f5109011001b0102f0501031018500a0132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070231d20201be02201f060332ec490e10040301b40101f62ecf019001cf290711480a012501f8070e11190a1e12090231d001140a09080708093001470c01019d2fd502023801c003041f021e020711263a100132a7010431e641102831050101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd901803e0400,564) else (if page<40 then (0x40c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af7c070e04022ff602cf7c0c0905022fd9029010203710062a0801021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a060134c9070f020707190701019c2ee902fd09202048070235af7d0c1208180601318a0180080632050234a70c066a0721060233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb041103032d33a901f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060135af01891214040201fc030903150f0c070134a2110f20411f060333d8510193041805022c5b32cf01f8071107071109022f8502b301800e32050335820408057b1806035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a01011a143d01e0070e110a0f01810a01338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f07290502021860400a00,518) else (0x18060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133856b06020d1011070210100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021504050f040b0818101207022ee902cf2d121818090811460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e30410400,364))) else (if page<42 then (0x8040c03011b02d10189030330891b5101f94050200702081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040032f41807010191050133d2010233a701022f33a502025b34e5220180040133a106122a6f050101b530bd02c601406106013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e40080131f0018801b608330e21013f090132f91b213f040232f91b322e0402338c080204339301402130050101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400,385) else (if page<43 then (0x3201ae0b070a03031009160a02083b0e0101ad100f04433a0601181b03d12e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e5721003022d35b002032f34bd0273040335c0423703030808020201e333d7060180040333f60f0203038c070803033385010533cf010632f50e79030434b9010634a906087801070120080110010308021e030110010308041c030101f708060a1805011010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030334e801045b34e60204348e010435b2010533cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120040c490400,383) else (0x1e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d129087d06012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f4c0700,416))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x20020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001031001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060334b70a2a1707080a070201f00e0105410206020f050119040633bc06110416100f0901390a0101f00e0109184e0600,398) else (0x1f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f10202349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f410116070310101003010180020e510400,364)) else (if page<47 then (0x20220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e0501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b277103905012d5b34a22068040b12080101f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14560600,361) else (if page<48 then (0x1e01f03060833023b080133ef01045b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080131e920281001971009201803040e2b0d01070309080429182808011f0908010e0a17011809025b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6805023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f08294908060a080106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eef01042eac03ad024104012f33ce20403e05017c04205b0400,458) else (0x18a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f0302040870070133ef01045b33ed0110690501039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f0603083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f06030835060201e01f060338050301ff0603083005030196019a0e110403020b08050196019a0e1107020803080546019a1f07020902131a053b600c00,422)))) else (if page<52 then (if page<50 then (0x6021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e050234b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d02022f34bd02042f34bb027e04022f34b0084043050231d901801203023485010333df010433d409018003035b34bf7a030333ce0f1001402f060334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800,376) else (if page<51 then (0x1b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04002d35b602013481010133d30101019d32e6020132d00101018801010180010135aa200472040133d010205e04017132a30241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030131d101f80e081002200f310e0a0134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c0301018b33cf050182040201e532fa2b5704022d35aa02030808080301100206030110040202020204030101e333cf0e7907016907006f2ee50202592ee3018068040001b733d4018c03010180670200,389) else (0x33b2010632ab010631cf01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a60a03181705040c34090134a30e08120f12070721100a0134ff0d12291807050d0f780a00018001010206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc010101800101018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020035e1010101e134d50201358d01022d358b02022d3589018003012f3583018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a00018001017a010135ad01042d35ab027b10050102020c030132ad181b02ff4b080602020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050132eb0e12204905020220203108700600,399))) else (if page<53 then (0x1e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d808120f110807090f090201860c00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6120f1b2808100180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad0180030133af01fc0d261140060133af01fc0d0244310601338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f09010d7a0c00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a0203073240780a00,456) else (if page<54 then (0x2c9010802bd01081001b01020010e060402d9200107071006035b32af019f1f3a05042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804061001b0300804063e010701af290a03070607070907050312170906010606030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e01906053305032eea1b02d20e0a2030070306421803030f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d050501c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d060502ba100a160a0709050a090316121703070710070809031001d010080a0706032e070a0301a708120906330604029f380705041808050909020f05050f08071b08080806080c02319601f00807180207070212200601060b060302b61e122104045602eb0e01091008060101870a00359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f0b01860900,516) else (0x1e19071308050201af181910040401c02007090f0503200b05070305030708013801a81b04050330070301c020020501af18191004041c140c0309040f070302890830070805050701040101019f08211108071f070202c9100f110807100f080207090f1907090f0703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030802100f07032f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de02100803060401e010090305328101e702050208010204410a0231a701de02100b04033e08025f010b019907070802100f1130090231f3018801b60812080707050804030d0b04110704018801b608021f020f0f080301c0032e03045001af110709170a07045001a807210f11010e08030106120f28050401910e0121160a06040f01a007083205052d32fb01c0030632a101be023004050199070f12200505319601e70405040531c401c02e020807060301f10703042105020804030d09020425080301c0310e051c05020a3505040107070901170a021b6b180401d90a03060f090502b0150a09080729031509022202af11010f3f110101870900,510))))) else (if page<60 then (if page<57 then (if page<56 then (0x7050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09050301b7093f0315050203931c0629040302bc010838019f09100f05053801ab0d0b04191007030f052303051901060e0a090f200504190f02061009061907090f070201c31a0a18040301af1120070a050301bd0a160a17050401c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082010040402e120070305308a01c0200804030907080302ca3f070307100106080301d70a1a04040302ca460307110303070301ae112a070904010208031a1f050108050202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b0701870700,507) else (0x32a101be2119040401cd01db070305070f211104060e10019f3b06010707080301f107030410050201f10707050b050201c807180139050301c901076001980711103806030185019f071804360603019f2435030330fe5a028006030e06061b02cb070e0a07020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a201370717060301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060401e92008030502fa010602ee010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a0707050704060202b81f020f08071f07036901d008050a070a07290502120c0130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509130602029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f223703040711133507050d01870800,444)) else (if page<58 then (0x1c0300f03035b59338d07020f29070806030b0101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d302011b2e2162019a03120a070a490b0110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060201b728080a040302b1070831040402b8081021090e060202bd1008071905032001c01807051406032d32fb01df030501c31c1108040331c401b60a1f12050433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060202cd050d0a2a05030c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e0105130701366801dd03070711070302a71806010e050301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c1428050213029c0807110403020b04121e0c022d32fb01c03807101201870800,508) else (if page<59 then (0x3110d280404061b0f190404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f090107010609080202d10e0a090f20060402b13f0306080703060802182703020c07050418090101d9080106050913070132d801e00e0b06052b07025001af120620110710080201e3028d432ec70830025e019f0f21290c032f850107028f432eac01b301c00505432eac23019001a61a060531f102c61102200504019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f05040107070504090f0c01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e100706031f1a030201091504080302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b033507022f856b0216042b0901a50a18290b03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e0301880700,580) else (0x1e9010601c52018030402fa0e0907050a060102d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f031d050231f002d6020807110f070202a5071110040407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080101b7280818040301c0010507060b380404060b102807031e01880800,418)))) else (if page<63 then (if page<61 then (0x1cf18020601e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a012101fd020903070e200e240a0102c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac0730030402ba29070908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b1182711070916080102bc1d3807040201e9201803040f060102d9201807050a018a0700,451) else (if page<62 then (0x1e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c140c0321090132fa0105300f04031a080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f0302018c0700,399) else (0x4872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a010306070201c0201f030401c03e01050408018e0700,423))) else (if page<64 then (0x1b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080120200202018731fa020301f72eac038a03033010020233ab070920040101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef400202103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090102d22eea019e01d008050a1830090201c00f300302041f070202fb0a090f121e060201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c0201906020801910700,393) else (if page<65 then (0x2a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b080101050418060111082809014201b607031e1a07070302c3040216060111070201c0380601050c10070102b30428070e03010f080102ca0106051c01110a04060c060a0d01241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c0201807030201940700,427) else (0x820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a011010020101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd04182024060201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa180601113001960700,370)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x2d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e41070131d702e0120302349101031808020233d001045b33ce1f030302b70718030333e801045b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805020708060a1805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c06022f85018201d108050a1107080202af010602a81d07030402ab2503080430060132d801e00e0a07052b070101fb0403152005025a01f115111905021a02b1151317050201ff0305280828060130fe02cb0304110c21220801402001990300,391) else (0x20010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020103901e020101f90309020c0c0429080201fc03181028050210100201202004030160019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050146019a150a0306080f26090101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101fc03041e1f210601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02019b0400,399)) else (if page<69 then (0x2021c030140100202020e0202040c020208081001a104001b1b0196019a04061b01ba0191150a09060301e01f030204083007011b1b1302a40e0a070a0f210a010309080b03060b040d1c0a01018b01c31c20030618070104111017030e06020703021c1703020c0802018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff0603080502060e13170a050301c11e2005040107100801018b01c31c20110503040708012805052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc03120a4405011c0440030101fc030c0c093f060102f03e019d0300,458) else (if page<70 then (0x2b30802022e0807070201b70930030401b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e030140041c01a10400,354) else (0x2e30c1028a02280f11070133b301024001020810020101fd070f040e050331d101f8070f020e02200f090102b0010732ab01f8070708122107020201020199070f1220010e0701291001ec030d170409100406090c016f31e04003020838020230100202019d329007090805012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f03020736060240010310020603014001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a704040402041e070202a609050a1e0320070102ba0e0118061a09070102a3030e10280503061b071904030711101b0d070301a60800,415)))) else (if page<74 then (if page<72 then (0x41002010e01014e0201fc0104142b0d08013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a171010050202a40a030f2005100701339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34a81003022d34b00203080802025b34aa0f030334aa010502a4070803035b34b2020402be010502ab01070140050110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f8070f12012e070134e301032d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c2005010c030507150c031801a90900,409) else (if page<73 then (0x41c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110010302083803011001030220020208182003013001023e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102301001ad0300,391) else (0x1f80714041805020b02a50703040810070302b70302020a0e1111080101fb04111004035b31cf01f906110e0217080201ff0819030c080901b80800060240030101f80304030e310601080103021030030102a4020d062d05012d32ab01f80711050332ab01f80707080210070231d101f80711040402b007070a0e02210701080103022002021010200301020d060a04021d070101ff140e0e120501083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020101f906051309050302b007070a07070220080201f80705130a1f060202b7070a07070217090101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03013a01011008020202060202040438030110200202021e2001b10400,418))) else (if page<75 then (0x1fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a0801029d01140a0d1601be070004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff0405080b0520070101fc030319040301ff0301180c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08006d01fc03030301fc020121040201f903031e032006014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f107050c070722070101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d05025b31cf01f801061106042d32fa01a907070a0e070301990707080207070220090102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405181101b80900,478) else (if page<76 then (0x3201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e1701c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff0504081020060132ed16230801c0050002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe010504083001be0700,348) else (0x1f00e020201fc020101cb040034d301032d34aa02032d34a81003022d34b202032d34b002030808020201e333ce0f030334aa010502b70708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c904000623020101f0080703021c060101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c70600,311))))) else (if page<83 then (if page<80 then (if page<78 then (0x2af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c010302020201cb0400,327) else (if page<79 then (0x1e133ec020131a901022f850102432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b11805060401349c01022d33f3020233ef01035b33ed020302be010402bb010402b6010402b318040201d40500,324) else (0x1004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d029132fa0c04025b34b902033385010334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081006010b01e0020002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc0900,331))) else (if page<81 then (0x1f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04003381010132d30101019d31e6020131d001012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020601e90400,312) else (if page<82 then (0x1e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f702910200,276) else (0x1ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b70200,278)))) else (if page<86 then (if page<84 then (0x195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af02d90200,278) else (if page<85 then (0x18401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019902fb0200,279) else (0x5303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b01010187039d0200,236))) else (if page<87 then (0x3101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015703c90200,216) else (if page<88 then (0x41348102004133ff02004133fd020003820101019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013503ef0200,244) else (0x2b37ab02002b36ff02002b36fd02002b36d102002b36cf0200018701015901012b36a302002b36a102002b35f702002b35f502005901012b35c9020001e101012d01b602015901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c10200,118)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5658 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5658, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨311,0x37560f10758104052005,59,0x8a03208b8501b0369c15a93a4099236749971096267004dc3dd8e7910ea4970aee95d22b02051069c953d2b8a5718ae215c92456051438a07251e7257d4922931f28a45864afe160e14364ca09e893172c1058108f295f42be44828911893612aa4a985db8bc7277805b0a05816d⟩,
⟨311,0x1bab07883ac082005,28,0x1cca34e4ae315c92462472837a013726504ef00b616082c084794afa15f202da482891192a61e725018a03940b248a4c7c98b93d1⟩,
⟨324,0xdd503c41d60a9,25,0x13bd264e307c732925c2b8a571872b923123024728a041406280e30fc922931f262e4f446a715f22be85030b031614⟩,
⟨325,0x1baa12583f01f00eb02080a4022005,23,0x1808a478a091a4651d4a3c80b71a045828b06161628385020b039602281c1c9450d871528140f44a061606⟩,
⟨150,0x35e9ac7ce8092c28204101b8064022005,5,0x96289c5168a47948e⟩,
⟨22,0x6bd33a024b075811008203f01c00dc06002400c8044010005,13,0x2e0af208ac2e98016195a581cb01140e00d025581e880d8⟩,
⟨22,0x12584001e20eb07402d8082005,66,0x5ff82250b1a348c2d109660bf4005804b00d8099642580a28e792c18049c39290b614361c54a050bb617905710a9e95d22bba5714ad815c8147c39bcac095c618284ef4b039602281c30fc6a715f22be8585043892a62414488c02b06f602880f441d9925c2a585724918931f280e501892293d1262e5030b030137⟩,
⟨22,0x92c1e20eb07402d8082005,17,0x755026c4f5000b08712414488c95313d10e4a286c38a940a0dec0510b030137⟩,
⟨150,0x92c2020f1075810406e005,12,0xeaa04d89ea13d10e4a286c38a940a0dec0510b030137⟩,
⟨310,0x1b50cd104a01e20eb074036010e07903400c0052005,16,0x1f8e37b426583b000c602dc03415f22b9048c498f931727a2501ca031245⟩,
⟨364,0x37540f107583a01b0091,16,0x1fb437b46a715f22be85030b0316142b9048c498f931727a2501ca031245⟩,
⟨310,0x12584001f00f107583a0082005,46,0x2c69103005e0514a3a01360eaa3408b05161628385020093871528145774ae28a3e1cde5604ae31231280e50189228d4e263e4f4402b03b002d830509de96142c0e5808a070c3f262e57c8afa140c0dec0510b030137⟩,
⟨22,0x92c2000f107583a0082005,21,0x138024de4a109971262026c50209de940c2c0c04dcae915c624624c7c98b93d1280e50189228016⟩,
⟨22,0x4960f107583a0082005,22,0xa293d527a800581d8016c27a257c8afa06f6028830509de940c2c0c585009b96072c04503861f9317⟩,
⟨150,0x49610107883ac082005,47,0x45462e051c045a0a1c27180d809963f281d8087d028a02580ae93d51a5c32b479c93d100d03398af915f4024e1c9438a940a0dec051060a0c3f176c4ef45e4140c2c0c58506480d022670005898b81372c14581cb01140e⟩,
⟨310,0x1baa125878032018c08003ac192010,24,0x1ed836e45fa0d631fb40ec01d6920a1e7249149e88d4e2be457d085b0c14277a5030b0316142c0e5808a070c3f⟩,
⟨22,0x24b07883ac082005,44,0x7c1634a4794432872440ca3a947728e6051406003d100ac106009b15b02bba5480a9615c82b8a572491580961a044ce000b071528145828b039602281c49149e893172be457d0a0607250dec0510b030137⟩,
⟨150,0x1e20eb0208074022005,43,0x3e48738837a162807f4103144100d201cc1e100d9195a501c9a4131f19cc581cb01140e2c1c3538af915f42818585009387252bd85644ae2122b25aa4b4800b13d1262e49141f100560dec0510b030137⟩,
⟨56,0xf10758104022005,49,0x38140a25986918d2701da0ee889484c021e643c4876018f0b1a025802b03e22c185858a0e14082c0e5808a070d4e2be457d0a0616140dec0510b0301371826497060f8c3f2a6e55ccae495dd2b8a48ac96a92d2002c4f4498b9245⟩,
⟨22,0x7883ac082005,62,0x95d126a16f8349c5a885e00bbc0d0419f9460289851482e982330b860a1c06c063f1b860de858a04cb1d2635a07178fd707600eb401c152c2a6e5710ae4922b24b821f496a8c1f25a4005839286f602883538af915f42c1c503067316142c0c04dc0340f39187e5830b039602281c49149e89317⟩,
⟨22,0x3c41d6041,57,0x9f313122dbc678091b16b01ef84f08d030e2823dc4b3150829f6524cb0709361a503490b0c96080e4a2f1c4aa96062c081bd096911e5239432409eb13d527a84b5469715f4246248acaf915c82be234e00098012002c482891192a61e725018a03940b248a4c7c98b93d1⟩,
⟨56,0x3c41d6004,13,0x12d524562720ae415f11a70004c0090f39248a4f4498b8016⟩,
⟨150,0x3c41d6086,12,0x25aa48ac4e415c82be234e069d0f39248a4f4498b8016⟩,
⟨310,0xcbb83c41d60c1,54,0x11085c10a2c0a1c27480d828a4431c37a04c92c3258204de0c10031c42104e793272c0c5810afa1143178e4ef08f495f22414488ca040c3f2bea502cb039602281c4c7c85b02d40a74274000b0038012c5710ae295732b9256c0ae4122b25aa4f4498b9245⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨311,0x2300f10758304142029,27,0x2ebc0770c05098c4320876110f20e619809530f39281630fc98f90b613a0005801c153d2b9256c0ae4122b25aa4f4498b9245⟩,
⟨324,0x10007883ac1b60a0,14,0x60890d621ae30fc98f93d1216c274000b15b02b9048ac98b9245⟩,
⟨311,0x1a6f07883ac182029,37,0x139e21fa441485b90c7181e43484df1327028826f009b94522c325820b03160424464a98a040c3f263e42d84e800162b8a54f4ab695732b9256c0ae4122b25aa4f4498b9245⟩,
⟨324,0xce803c41d60c1,34,0x9c0139e21f4441485b90c7181e43484de09be264e45109de9223254c502061f931f216c274000b15c62b8a54f4ab695732b9256c0ae4122b25aa4f4498b9245⟩,
⟨310,0x3c41d60c1,54,0x56600940d123d681d812f1147c12f886b110027223af06b48f0c1cd206388de0dae23941bd0b0c81372c0c47940a201362b1855d8a90155b2b8a5718ae4922b25aa482891192a61e724fb0a0314092690502c61f9245263e4c5c9e890b613a0005801c0096⟩,
⟨311,0x1ac9d63e74049611807c0260022005,8,0x18613d428b0d031790583826595f4⟩,
⟨324,0x8003c41d60a1,38,0x9391338026e21c830883b01fb441d8330120a2446581cb01140e007027204950956254c4ca0b04160427a24ef44e489d028a45864b0309cc026c503400b15d22b8c48ac98b9245⟩,
⟨325,0x10007883ac130011,35,0x49c843913380c22197809b920a2446581cb01140e007024a84ab12a626505820b0213d1277a27244e814522c3258184e60136281a0058ae915c624564c5c9228418⟩,
⟨349,0x8003c41d6099,34,0x87d0bfc216e3a9870c8dac254c502085b00962b8e54dca9e95c9181e051061f931f26505820b0209cc281a4f449de89c9026c274000b15b02b9048ac98b9245⟩,
⟨324,0x4001e20eb,34,0x7b60db917e80eb01d803ad028a05740a215b02a4054b0ae415c92456482879c8c3f248a42d804b09c826505820b0209cc281a4f4498b93bd139204d84e80016⟩,
⟨325,0x3c41d6010,50,0x7e504cb10e421f428b08d40e741d4c37a8d6907600eb490512231e724fb09fb16072c04503804b09c82be82f20b031605125425589530cd919c64ca098b93bd1392274069713d527ac340c9ea014427a25838b041604139804d8a068016⟩,
⟨192,0x3c41d60e9,28,0x7c81bd406011ca2414488c98b8038125425584e489d0254c51e4b0c96061a064f500a213d12c1c5820b0209cc026c503400b0145⟩,
⟨22,0x1e20eb,32,0x1c6848c40601076026e05149ea014428a44ca0b0c96082c0c58109de89cc139204d804b003813a0005898f9317280c501ca0696072c04503892293d1⟩,
⟨56,0x13303ac1a20c9,5,0x1320183e502461f93d1⟩,
⟨150,0x198075832416e099,13,0xe2f20ec4f446a715f22be85030b0216082c1c331400b0ccf⟩,
⟨192,0x4620eb064830417c0b805b82a4140037,27,0x234c96c12d71a5c33006480eb71d84395c6d7124527a2330cb039602281c3538af915f428185810b04160e198a0058667955b⟩,
⟨310,0x4ce0eb04c0104052011,22,0x1f100ed2c32330cb039602281c004caf895f21e72132cafa065e28185810b04160e198a00586678418⟩,
⟨310,0x99c4940eb06482dc130011,58,0x1fd893502962214501896616ae34902850e4f1a023ae072b8dae0dec04d80ab09d02414488c953140827a23310b050d4e02b808a05d781f905be128410d04f010fa036002a80132be257c879c865e0830132cafa140c2c085820b070cc528a4586466180162c0e5808a070ccf⟩,
⟨310,0x4ce0eb06482dc130011,36,0x1d601bc0398bb616ae15e45e413bd026c08a0278009200aa036032f04cb28a4586466196072c04503800995f12be457d0a0616042c1058386628016199e3ce420c087d⟩,
⟨324,0x1a807582dc132025,18,0x37b0e3a024e1a249228d4e002657c4af915f428185810b04160e198a00586678f39⟩,
⟨52,0x24b075832416e09902b00e0022008,60,0x11fa33dc6808e471c824f08697003418024c645698032254c502061f8cc42c1453ecb0c8cc320ec54dca9c15322b1854cc0a21559216c036c5ab80132be23ce46480da217082ed85e413bd2c0e5808a0715822a6a4fb084993d11b583538af915f428185810b04160e198a00586678096⟩,
⟨324,0x8c04420fc07583681ae0c904c82581000790340154070037,25,0x102f273c33dc46988fd28104f44a7d96191986581cb01140e16f839c86a715f22be85030b0216082c1c331400b0ccf⟩,
⟨52,0x133892c1d60c905b8158070011,53,0x9b8140634b80a20d24198035c471006f6053200d06480da217082d5c9f61406281250349228cc32c0e5808a07087d212636b083b13d11c1a3538af915f420f854dcaee95332b0454d4ab91536012c04d85db0bc8277a5030b0216082c1c331400b0ccf⟩,
⟨324,0x1fc0e003ac16e0a904c8220102079,27,0x280c4dc0d241ae23880a031409281a491466196072c0450386a715f22be841d8a0616042c1058386628016199e4f4483e0d2e⟩,
⟨325,0x1a4007581e4052011,26,0x5b83e42414488ca3c96191986332066b8ce52c0e5808a071408002657c4af915f428185810b04160e198a00586678f39⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨349,0x12587f03800eb05b826411007902b80e006e011,32,0x123605106478e200dec051445e1406281249146618cc819ae3394b039602281c50206a715f22be841d89e8940a277a5030b0216082c1c331400b0ccf⟩,
⟨52,0x99c4960eb06482dc070011,54,0x9428c900c0e02e41fd83d10dec26fc70f8d0102ba2e4c01a120a244650209228cc42c1451e4b0c8cc32c0e5808a0700132be23ce443e8dac1a9c57c8afa107627a241f0a9b95382a645774a9995722a6c025809b140a277a5030b0216082c1c331400b0ccf⟩,
⟨52,0x4ce24b075832416e011,28,0x1a0226fc442088300684ef4a040cc42c14581cb01140e10fa41d8a0616042c1058386628016199e4f44a9c15322ae454d804b0136⟩,
⟨349,0x4ce0f9075832416e011,39,0x324005c88e70dec4b5870f924528f2586466196072c0450386a700132be257c8afa0f3910fa424c83b140c2c085820b070cc5002c333c9e8907c2ba855c8a9b0096026c27409690034⟩,
⟨183,0xeb03c8104052011,24,0x16e0f88a3c96191986332066b8ce52c0e5808a071408002657c4af915f428185810b04160e198a00586678f39⟩,
⟨52,0x267075832416e011,46,0x4699129192005106b88e201c3c1bd805b8d0102ba4b484e800342ae45774a9b1533012c41f083b0dac212604d843e9408280c502492293d119863310b0516072c0450386a715f22be85030b0216082c1c331400b0ccf⟩,
⟨183,0xeb06482dc0f2011,60,0x216e44506c112d1279444e8710126b2a7457acaf095cf2b6255e471f0e2110ac385004b10761b581bd884500cd028a342895313f6280c502492293d128a458646618d4e002657c4af915f41e7223c801c10b6281430509de8c1f00685030b0216082c1c331400b0ccf2c0e5808a070c3f⟩,
⟨310,0xeb06482dc152011,50,0x1d005513981978265958425ac21747840e602396395ca06924527a25148b0c8cc31a9c004caf895f22be83ce420c08f2007030505db0bc8277a307c01a0c3f28185810b04160e198a498868080b72810331000b160a2c0e5808a070ccf⟩,
⟨50,0xeb06482dc130011,64,0x26ca4d8081e8aba24de39c80190b7c17082d5c648022800c613a427700d80cbc132ca04940d27a251e416f841818282ed85e413bd1a0202dca040cc42c14049c02b00132be23ce41f40d4e2be457d0a0614522c32330cb039602281c0f9037b01362814307c01a0c3f2c085820b070cc5002c333c9051223⟩,
⟨50,0x75832416e011,53,0x2611920273072411372b0854c8757009620ec36b001903e400ac049c37b013624c4340405b8c14277a502801c0c1f006848289119408281a30fc9e88cc42c1451e4b0c8cc32c0e5808a070d4e002657c4af915f428185810b04160e198a00586678f39⟩,
⟨52,0xf90758324132011,41,0x3fb0f7627309ec13d7226e54c87198eae1af6420083b0dac281a4f446618d4e2be457d043892a62414488c01c140a18284ef460f925c00645030b0216082c1c331400b0ccf2c0e5808a070c3f⟩,
⟨183,0x24b075826006e011,34,0x378b5700e608a02bc80eb09e0024802a80d80cbc132ca2916191986581cb01140e002657c4af915f41e7210605db0bc8277a5030b0216082c1c331400b0ccf⟩,
⟨310,0x7583240e8011,58,0x9cf0e471708236467b88fe123453ecb0c8cc3176c2f204420c901c9034b889d15382a64389c37b01451a025020662160a2814385084500341a9c57c8afa10b618284ef4b039602281c41d805b8871254c4828911940c2c085820b070cc5002c333c01c13d1183e49700190c3f⟩,
⟨50,0x3ac192011,67,0x225869409cc08ec4f6496b84a31a482d5c5d60cf016f4210009b08be1a5c44e8a9c15321920389c37b0e481c280514442108a1a0200d083b00b718282f209de940a216c00e060f887124b800c89051223254c5020a068c3f27a23310b05148629f6586466196072c0450386a715f22be85030b0216082c1c331400b0ccf⟩,
⟨52,0x7c03ac192099,50,0x64808d31d364b5c96c0d2e1b9a4b485fa8e921d3254a8a9a8e2f24b821f47e615b12b565610abc8dd6212630fc9228cc31a9c0eb479c8ff21fb40ec001915f22be84f44a0616042c1058386628d012810331000b160a2c0e5808a070ccf⟩,
⟨56,0x7c03ac192069,34,0x5050c1f25a427409de8c141b661bd83a68c901e7230fc92294522c32330cb039602281c35387ed03b0006457c8afa13d128185810b04160e198a00586678034⟩,
⟨183,0xf80758364192037,48,0x1abc497069705c3183e22f826793bd178c163460a018f175e4a9861f924528a453ecb0c8cc31a9c004caf883ad1e723f681d800322be44f44680940819885828b039602281c132c01a15f428185810b04160e198a00586678038⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨310,0x4940eb04882040f2019,24,0x9d834a069208081408280c9e896191986581cb01140e1a9c57c8afa140c2c085820b070cc5002c333c4e812d2⟩,
⟨349,0x3ac100079034016806e019,13,0xb570a1a142845f0cc529f6586466180162c0e5808a070ccf⟩,
⟨192,0x4940ff07c03ac192037,44,0x11a4030093512d81fb44f4460986f600c8497060f8c3f002657c479c947913a04b4801c14522c32330c16f8136099600d0680940819885828b039602281c0ec001915f22be85030b0216082c1c331400b0ccf⟩,
⟨192,0x24a07c03ac192037,49,0xc40164a319c4bd091a1642225846c8d280180057409b0b141bdc2740af60cad27d8335c67294fb2a1e58646618d4e1fb40ec001915f227a213d426580342be85030b0216082c1c3314680940819880058b0516072c0450386678038⟩,
⟨310,0xfe07c03ac192037,53,0x15b02bc0303c96c939219ea2dac4e60d241216142c5020d0811b234a0a068c3f29f658646618ff21fb40ec001915f227a213d405b851c176c4ef4697015d1790030001c04cb006857d0a0616042c1058386628d012810331000b160a2c0e5808a070ccf⟩,
⟨364,0xf80758324080037,52,0x5461bd811911bc0b8626604d809cc281a5148b0c8cc31a9c0eb47f90fda076000c89e880d8002657c4af90f3909ea02dc28e0bb6277a34b80ae8bc8018000e026580342be85030b0216082c1c3314680940819880058b0516072c0450386678136⟩,
⟨183,0x7c03ac192037,50,0xad7952a182036f88928dc302b005b009b0d2e0a3805745db0bc8277a030005b8c3f248a5148b0c8cc31a9c004caf88f391fe43f681d800322be44f44680940819885828b039602281c132c01a15f428185810b04160e198a00586678038⟩,
⟨52,0x3e01d60c9,48,0x1880319c291890c1a5c147089c8bb618282f209de83b3183e21f405b803809ea132c01a0d01195a4fb061f8cc42c14335c672940829f6586466196072c0450387f90fda076000c8af915f427a25030b0216082c1c331400b0ccf⟩,
⟨56,0x3ac192036,39,0x1c5427704cb139844e4a050fca1ad40ecc60f887610fa503461f8cc32c0e5808a0703ad1e723fc837b0de8265600d07ed03b000644f446a715f22be85030b0216082c1c331400b0ccf⟩,
⟨183,0x8083ac192019,30,0x271861b13984b4896b0d2e281a524cb0c8cc32c0e5808a070de8265600d07ed03b000644f446a715f22be85030b0216082c1c331400b0ccf⟩,
⟨192,0x26612584001d60c9,18,0x89c83b31fe43f681d800322be457d0a0616042c1058386628016199e4cac01a13d1⟩,
⟨310,0x24b0758324040019,53,0xe500b8649bc73909be139812185c2071504340108076940d28a4586466196072c04503838e80380a4a036000995f11e720a1c37b0de8265600d07ed03b000644f446a715f22be80b7ca050bb617904ef4a0616042c1058386628016199e497006000b7⟩,
⟨192,0x12583ac192019,34,0x4df95722a7054aca938bf5137c2730320013624b803009de940d187e49146a70fda076000c8af915f428185810b04160e198a0058667932b00684f4429280b7⟩,
⟨56,0x3ac192019,49,0x152c1b7c36046e18d5e0b8649701198c1f018002dc14380d80a4a4a9861f924528a4586466196072c04503816f80132be20eb479c8ff20e3a00e037b0de8265600d07ed03b000644f446a715f22be85030b0216082c1c331400b0ccf⟩,
⟨50,0x1d60c9,38,0x96b12d217ea3a64a951535012c49701d515b12b565610abc90801bac132c01c132b00683f687f903b0075a00c879c8c3f248a4f446a715f22be85030b0216082c1c331400b0ccf⟩,
⟨52,0x4041d6099,47,0x215867b86f6172c1cdc54590a41790307c43b087d11a62a9068092d725b04b589660d2e187e4914662160a29f658646618cc819ae3394b03960228103538af915f414de00c8a07107628185810b04160e198a005866793d1⟩,
⟨56,0x4960eb06082dc132079,35,0xec06d281451af21bd84de0e1c2228170c2cc858d02c2286ca0412451a9c004caf895f22be83ce483b13d1006850289de940c2c085820b0710a4198a0058667907c⟩,
⟨150,0x1a4007581a0082029,22,0x38a813928f2586466196072c04004caf895f22be85030b020f3914de00c8a0716082c1c331400b0ccf⟩,
⟨150,0x4cc24b07582dc132079,49,0x126b1c7c35d842b0e281b561bd804b0d281408274c4e6003815162a909f613f6281a4914a7d96191986332066b8ce52c0e5808a040d4e2be457d05378032281c41d89e8940a21482ed85e413bd28185810b04160e198a005866788f2⟩,
⟨183,0x9984960eb05b82a4132041,44,0x800fec1e882861ffa2d381d508621b5648289119409288a586466182df1a9c004caf895f22be83ce4537803220ec50309e8940a2c085820b070cc520f823c868080962810331000b160a2c0e5808a070ccf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨183,0x4cc24b07582dc132041,27,0x1c5409c872d0dec02dc65694792c32330cb039602002657c4af915f428183ce45378032281c5028b0216082c1c331400b0ccf⟩,
⟨150,0x26612583ac16e099,36,0x133c395c7118dab1350273005b8d01012c41f09531408281a4914662160a2c0e5808a070d4e2be457d0019107627a200d085b13bd28185810b04160e2148331400b0ccf⟩,
⟨183,0x4960eb06082d8152099,55,0x4e3492c10e2214e4d4498b0c12182039448639173257026f04db91281c50388c9f613f6281030fc6a70032216c4ef483f95a62b6256dcae795d5210642904d805c30b3216340b080132be257c879c92452be841d8a0616042c1058386628016199e4f4401a0a1b⟩,
⟨150,0x26612583ac182099,42,0x6d283aa07600f9012c871d024e0a2c39686f6016e41fc65693d128f2586466196072c040b7c6a700132be257c8afa140c1e7229bc019140e281421c404b16042c1058386628016199e4a989051223⟩,
⟨183,0xd2003ac082029,24,0xe2a04e43968cad28f2586466196072c04004caf895f22be85030b020f3914de00c8a0716082c1c331400b0ccf⟩,
⟨150,0x133092c1d6099,55,0x2d3889d00402a700fec1e88286083054c86b683aa1aec38a083d0dab0dec02dc4e600962414488c95314082812503492294452c32330cb03960205be353800995f12be457d079c8a6f0064503883b13d1006842d8a0513bd28185810b04160e2148331400b0ccf⟩,
⟨192,0x12583ac180099,67,0x403487d12e61ba00eb01d803fb0f764e0c930107d262c409476112b32a665784aea95b72af235e071d0e571ae235cc6bb0d7c1c5036ac37b00b71398482891193ec27ec5020a031409281a491466196072c0450386a715f22be800c883b13d1006842d8a0513bd28185810b04160e2148331400b0ccf10fa41f092e0096⟩,
⟨56,0x92c1d6099,38,0x6bb0dab2aac54c84d409991a02575401c10831436030092e009621484ef485b1408248a3310b0516072c0450386a715f22be800c883b140c2c085820b070cc5002c333c9e88034⟩,
⟨150,0x3ac152099,48,0x11a605105520d0122522398ab812d92bc257546b88e211ae638886d5924519863310b050cc819ae3394b03960228103538af915f414de00c8a07107628185810b04160e198a005866793d100684b48609887d24b8307c01c0c3f⟩,
⟨52,0x1d6099,82,0x2af897c0a4e17805ab8d2808cc44a85d785c31a0209f40aa0dd31608050c0b989350d64125835303b00ff01ff0404062f188002dc12900b9027204fc093828b0e5a1bd804b088324b821f460f92d213a000e001a1076195a4a989f60c3f248a4f44662160a19ae3394a04146628f25294a8796191986581cb0102df1a9c004caf895f22be85030b020f3914de00c8a0716082c1c331400b0ccf⟩,
⟨56,0xeb06082dc06e029,37,0x5001790037c4e80496045c514806c025209d251e4b0c8cc3024e004caf895f21e721cb4b039602195a0a2426580342be850305378032281c0b7cb0216082c1c331400b0ccf⟩,
⟨150,0x11804001f20eb07403681820b7,16,0x2736334892e8d0a28104f44662160a19ca331400b0ccf2c0e5808a071261⟩,
⟨183,0x100075830416e029,57,0x135516d62b4c568817202e228f800e8b4e0660564001e0500176c26bc50d8bc8277a42d860f887d00704984a031348187e4f44a2914a52c32330c06c028905be1cb453780322c0e5808a070cad024e004caf895f21e7213a426580342be85030b0216082c1c331400b0ccf⟩,
⟨192,0x1d60b6,26,0x5db08e517904ef460f887124b8482891192a6187e5148b0c8cc32c0e5808a07140c2c085820b070cc5002c333c0190034⟩,
⟨183,0x24b08003ac182091,33,0xd6a108636989228d4e2be457d08a213d1143621f44728bb6277a2f2001914522c32330cb039602281c503001a06f6016e0300b0216082c1c331400b0ccf⟩,
⟨60,0x12583ac0d0011,38,0x58b8aba0810032801e1409187e529400995f12be43ce414482df0a0029bc26595f410fa23945db13bd179000c8a2916191986581cb01140e28185810b04160e198a00586678034⟩,
⟨60,0x12584001d60c1,31,0x324001e0096019a0ec005b89af28a4586466196072c04503800995f12be457d079c803424c2030085b13bd28185810b04160e198a00586678a1b⟩,
⟨60,0x92c1d60c1,36,0x9ea24045520d0125ae4b6096b0d2e007814005e413d119885828a7d96191986332066b8ce52c0e5808a040a6f0064503826580342be85030b0216082c1c331400b0ccf⟩,
⟨150,0x8083ac182068,20,0x11a6340496b92d825ac34b8a0413d11986331000b160a2c0e5808a070ccf10fa307c01e0c3f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨183,0x4940eb04802000fe07d,50,0x49a882a07f625f00a58bbf12cc482891192a62a1e0ec028009e9093c126c24e821a0c84036000995f12be43ce41448a6f00640b7c27a09d0099600d0afa140c2c085820b070cc528a4586466180162c0e5808a070ccf10fa307c61f80c0⟩,
⟨205,0x8003f41d60c1,56,0x2ae6578489692d9256a50ac92292612228340428189e9037a170c11980d805120b7c37b00380180055827a087d183e30fc6a713d1002a004caf895f213a000f0a29161919863ce426580342be85030b020a6f00645820b070cc52810331000b160a2c0e5808a070ccf⟩,
⟨56,0x4001d60c1,55,0x2dc5028d24019a34a08950d010a0627a40de9408248a3310b050d4e002a23d80ab13d10b8608cc27a09d001b0004caf895f21e720a242658a6f00640b7cafa14522c32330cb039602281c00d0a0606f6007021f460f803c187e0300b0216082c1c331400b0ccf⟩,
⟨56,0x1d60c1,25,0xa9213a8340404b12d725ac00e04e8003c27a23310b050cd719ca581cb01140814de00c8a0716082c1c331400b0ccf⟩,
⟨22,0xeb,29,0x50002c42f204e612d20070132c01a0a6f0064004caf895f22be85030b0214522c105864b070cc3198a005866796072c045034a070f39⟩,
⟨50,0x1b53,2,0xa028016⟩,
⟨52,0x6df3643a6e05402180d2049,5,0x735193e1b786538016⟩,
⟨56,0x65201e40e806d03601740b0054828013208a,13,0x13da1e0c39608c795321ca23b086ba8e281b5641e869d0016⟩,
⟨60,0x35210007903c41d00e106682e816008a,5,0xf1b26a65558aad8016⟩,
⟨150,0x34dd9d107c02a00d2049,2,0x37c8733⟩,
⟨183,0x4001fe0f107403841a00cf06302c011c04e,6,0xac895c4161e48cc9b4936c⟩,
⟨192,0x8c41d00b00548280132087,5,0xd742ab654dc83d0dab⟩,
⟨205,0x34dd9d107882e81620a9,3,0x47948d511a8⟩,
⟨310,0x34dc24b07882c4152010,5,0x3b023d23f848d511a8⟩,
⟨324,0x1b5007981c40d2049,3,0x314c54a0a96⟩,
⟨325,0x68f83520f107083681600a004d8244110087,2,0x6ae0ffc⟩,
⟨349,0x1a6cce8092c2200500208080022008,10,0x2083f10830255800995f12be457d079690b6⟩,
⟨353,0xd1f03c4162091,3,0x47ac7f20fe8⟩,
⟨364,0x34800f1058824405c02c,4,0xeea1e747f20fe8⟩,
⟨365,0xd6383cc0cc064,3,0x31306570016⟩,
⟨398,0x1bab07e01e40d6041,3,0x280c69209fa⟩,
⟨399,0x34de0fc03c81a4092041,3,0x63854f1606⟩,
⟨445,0x46410007903501a4092038,5,0x91129f223eca280a92⟩,
⟨549,0x1babd3767441f80c004c01e4082011,13,0x3f00aae182c32084180a7442d896915f8292658645018d24⟩,
⟨557,0x337424b0708284020004,15,0x42dc7ea0fd127784aa0a9d83af2be234dc00980121e5a42d8af995f5⟩,
⟨938,0x6c8c3e010007f83c81e20e806803241600ad,3,0x4f9c91991f7⟩,
⟨947,0xf883a01b00d006482c015208a,4,0x1cca34e4ae315c9⟩,
⟨977,0x3900f207403681b00d006482c0152087,5,0xe5d1da839486d70016⟩,
⟨996,0x6690138098048010404201c,4,0x7600ee82c584b4⟩,
⟨1008,0x92c176098048010404201e,10,0x1d804c5078413441f205c20ada43c029d10b6⟩,
⟨1009,0x337424b05d8260082021,5,0x6440ada43c029d10b6⟩,
⟨1260,0x35920f207801e40d4069,7,0x32806448cd7198a339cb070016⟩,
⟨1538,0x337424b06d8260082021,3,0x19108921100⟩,
⟨1553,0x34dd9d10540104074031,2,0x38686f9⟩,
⟨1563,0x1a6f03c81a80d2029,3,0x31383a20741⟩,
⟨1600,0x32ee24b06d8260082021,7,0x17082c584d609a213148921100⟩,
⟨1780,0xd3782000f206a02d00e0052019,10,0x48005160c363428b0396032c1c5820b020032⟩,
⟨1781,0x6b274de0da064831c18a087,6,0x97693e1270a39d47390016⟩,
⟨608,0x4a00e206702080a4048008,2,0x3890260⟩,
⟨1782,0x4a00d006701b80a4048008,3,0x94834c871d⟩,
⟨1805,0x46210006082f816e0b00530258080036,6,0x92989c510d055ccab39261⟩,
⟨1812,0xdb03fc1f20b7057822410e036,3,0x214490c1279⟩,
⟨1813,0xe004001820bb05c02c0136040,3,0x2714865929e⟩,
⟨1847,0xf907a03c41d80e806c03401820b0,6,0xae395d324644a3094a12da⟩,
⟨1850,0x8c41f20e805802a414808a,2,0x8de8f05⟩,
⟨1869,0x6eac1f808003d01d00d803c,4,0x12c254206921619⟩,
⟨1877,0x16007002000c2058026808003a011,3,0x188820705a6⟩,
⟨2115,0x8e82000f20760350160092038,6,0x54e8b9612225164a7b945b⟩,
⟨2141,0x40a07203881a80d2049,3,0x310c54a0a96⟩,
⟨2146,0x1baa07c02180d2029,15,0x1ca43a2074119082a946810c9f2c16581cb010d4f194e58186a80016⟩,
⟨2165,0x1a6e064822c06e010,5,0x15f2076057d046f0f3c⟩,
⟨2166,0x24a10281f80f805a01f00ec06401a,4,0x176814a8a7e093b⟩,
⟨2258,0x1b4ed9086a01d00b805b82c0152088,5,0x13e4232445a47610ebc⟩,
⟨2277,0x2000ff07e83c41d00de067833410c04e,11,0x2c4879c0f1e2b2234e4ae215c926da4db09a7935d⟩,
⟨2294,0xc8044014009,3,0xe30055⟩,
⟨2295,0x1e40d006483041520a00488238114087,5,0xdb51b7a3f7c8de0016⟩,
⟨2456,0xff03fc1f40f6070837818209f,3,0x4afc88b92d8⟩,
⟨2457,0x337424b05d8084032011,3,0x15e01db83b8⟩,
⟨2472,0xd3602a00e2031,4,0x13a0207c38906fb⟩,
⟨2479,0x22507c83c81b40d80500264110087,5,0xe35270038387531534⟩,
⟨2480,0x89043a10007c83681820ba0500244114040,5,0xf121fce3f8c4dd8016⟩,
⟨2494,0x21d0fc04001fe0f907903a01b00b8,5,0x13da27f44a249d30016⟩,
⟨2495,0x44221d0fc04001f20f207403681b00b8,8,0x27424dfc9ed139625124e989460016⟩,
⟨2504,0xff04001fe0f906e836c17c0b7,3,0x49a49da93b7⟩,
⟨2505,0x11804001fe0f9079036017c0b805b8280132087,13,0x15621c1454c89ef900027e040b092b128f2baa383493c8016⟩,
⟨2511,0x1b2003081680b2049,3,0x2d645410a7f⟩,
⟨2516,0x23007c83c81d20a9,4,0x27be47608ed0016⟩,
⟨2529,0x43a1900c6030417a0b00500264122087,3,0x35806d28016⟩,
⟨2554,0xbf02000fe076033818409e03e,3,0x25e85910b25⟩,
⟨2569,0xb0038010006102f01540a0020,3,0x2dbc3128623⟩,
⟨2570,0x69b81800ba05400e8062011,2,0x2018935⟩,
⟨2724,0x37adba907f03f01f607b,3,0x34506918d27⟩,
⟨2820,0x64015a0a5050024411c088,3,0x3a0c8b60f6f⟩,
⟨3077,0x69b01c00d806002e8130060,7,0x132c27d15f4138c353cafd8016⟩,
⟨3135,0x6c8c25007203881a80700300148064014005,3,0x1d180310016⟩,
⟨3209,0x1a40cfee7401800b604c0184080005,7,0x5820b02015b139821e0afe92d2⟩,
⟨3215,0x1a6f0c883e41d00da0680324110087,10,0x76886f52b023b54a94942326545820b020016⟩,
⟨99,0x4a00d002f0148064014005,6,0x34f025200c6049c14384e9⟩,
⟨3245,0x4a00de03801780a4048008,3,0x93c35087a4⟩,
⟨3264,0x1a807403601980b805800a,2,0x41882c9⟩,
⟨3279,0x1f20f707203681a80b7,3,0x49bc9368016⟩,
⟨3289,0x1b607b039c1ae0b805b82c810e036,3,0x21a472d8e12⟩,
⟨3406,0xff04001fe0fa07c83781820b7,2,0x9351269⟩,
⟨3420,0x7f02000fd07d03e41b80c1,2,0x95892b5⟩,
⟨3432,0x5f00fa07a03a01840b8041,2,0x4f989f6⟩,
⟨3433,0x8003e81c40d00650308124060005,2,0xa78a7a⟩,
⟨3434,0x4ce17c0bd02000fc07d03a01b008203a,6,0x4988bba1a3427c84b08966⟩,
⟨2296,0x2f007d03c81d80b0041,2,0x48f08f8⟩,
⟨3457,0x8741ee0f207083681b2099,3,0x42609bf139c⟩,
⟨3458,0x6f81800bf05d02d813608f,3,0x44107cf0fa3⟩,
⟨3485,0x21d05f82c415809b,5,0xf122428432c7968016⟩,
⟨3536,0x66ec15006801c00c0048008,6,0xa3c961904b2581837b95f8⟩,
⟨3560,0x11808741f20f707a03c81d80e806d032416e0a4,6,0x8ae92ed26fc49d49378016⟩,
⟨3566,0x3376099044821c082030,12,0x2721cb837b8a701b5636b065794792c325818afc0012⟩,
⟨3604,0x1a6f07c8364132071,3,0x306461410a2⟩,
⟨3635,0x2000ff07d03e41e80e807383781700af,6,0xaf115d027904a4491113fa⟩,
⟨3636,0x4480c105f82e81620a9,6,0x85b09d01e5a28507870016⟩,
⟨3649,0x13309281be0a1,3,0x30c89e98c1f⟩,
⟨185,0x9401a00820370148044014008,6,0xf5800004d202e444183e2⟩,
⟨3656,0xfc03e41e80e806c035c16e0a9,2,0x93791d2⟩,
⟨3663,0x34dc267125028411603f00f0074032011,15,0xc703ba82e204842264445066010fa3cd079e05a213a0112c47b02df⟩,
⟨738,0x34dc24a08c822c0e006101f00e806e02000f0074032011,30,0x5800a54082007001a4020f03da07780e880000eba1ed4039831c07f20b8849a8db61e6c16884e8044b11ec0b7ca71144c2884513ca489450⟩,
⟨1017,0x1b4ed90e9b42000ff078832816009f04701840a2011,13,0xb0a267244789b60a6f162810242080b4e2c105838b091602⟩,
⟨3680,0x4001fe0f1074034019e0ca058027c11c04e,3,0x2c2888f136c⟩,
⟨3705,0x6eab6420ff07e83b81bc0be05b81840b2019,4,0x1a0449a028b8baf⟩,
⟨1877,0xd916a6c23210007f83f41e20e006f02180f206a030816009c04101b808003a011,12,0x11ca2b4c6480755114227d4672960716285838a68944e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1877,0xdd56c8b4dc0ff07e83c414209f045818409c011,55,0x35309fa0b0d250449e082e15952ba455f07c095e62bc8552495e8d0024d049e4a158d020eaa0aec73c866005b63c7879c0d501b6c581c5070a101422274043e925c27a6443c654844b0b1a439826595f41e7841bc96910b61e5a4db088f0b142c043cf4b070016⟩,
⟨3705,0x6c8b4dc119070022c0fa070030814007c02000f0074032011,23,0x2d5c284854a0c3e188821194d128b40b88a27144d2c0e580879e887d27a6168822589f613a042d879685ae⟩,
⟨1877,0xdeb6c8b4dc0f1050827c11607e030814009c011,56,0x2a9246e43750f811a0402802540517175e000010d023503b039e42d709f61a461d5488f0d272c32198078f0d501b6c2840508960c24b8220c43e89d011ec0b6c2258e4f0b1a439826595f41e7841bc9e9910f25a442d879685ea19a05084b038b142c043cf4b070016⟩,
⟨3737,0xdebec8b58f9d004c0184082037010007402200a,11,0x2d5c2d5822804ee0adca29088311ec112c26595f4⟩,
⟨3758,0xd916b1f3a01180700304130061028013c082037010007402200a,22,0x4040625040c5340a21145a28b80bc059005ab00e62d5c000022804ee076044188f60b44112c26595f4⟩,
⟨3768,0x3645ac70b004702200e006081840b8050027810407602000e806402200a,14,0x5ab85090c3e1888404020f03a415280000423014423d82d1044b⟩,
⟨1877,0x3645a6e078828413e08b03f01840a0011,46,0x4040623040c2c78286032616ae21d82d405ab1d7020d4a68944228b439e4171144e289e5134a260eae0eaa3a6433009d02c0e580879e887d11ec0b6c727858d21cc132cafa0f3c20de4f4c88792d2216c3cb42f50cd0⟩,
⟨3705,0x6c8f4db9a207883041600980480184082037010007402200a,27,0x1cdca15935d26344ce06818ad302ce34902878517175e00002d305ab0b5c08d40ec02b728a45864b0a1602110623d822584cb⟩,
⟨1019,0x1b4ed90e9bb4da2050a004001e20ca05d02c015c0ac04f82380e406102c81580a805102080f80700320100074028011,10,0x1fd89350bf210a459c83f92c18581cb0105a2⟩,
⟨753,0xd4e04601e20a104f822c0c2011,77,0x9f70c4a1d541fd8be51f025340aa4945a28b249c417782f1267216ac5e30d0200e629bc24d84a816ae145c5d78000084408681140277046a076079a8f361e683c7879c0d501b6c2840508925c110623d82d1044b1c9e132c2f5142119ca327cb0596191d3239e47e98a0d0b1a57d08730f3c10fa4f4c887906f25a4274085b0f2d05b61980b0396021e7a32a4b020016⟩,
⟨1019,0x1ba910283f80e406102c80f807803b019008003a019,4,0x8521424286044b⟩,
⟨1019,0xd3708142c0140078828413e08b0308140076011,38,0x5ab8b8b0b502028311862207f61ed44fb8d290eaa58302d10e4f099617a86728e790b1a4398afa0f3c1fa641bc50689d005b61980b0396021e7a20d443e93d3221e4b4885b0f2d⟩,
⟨738,0x6a701e20a104f822c0c2011,65,0x8bd12f810a42af8b3b0b500ba017a83210f6a27dc69383f907f620d4a68949128b45424171144e28a05134a2602f1193e582cb0c8e9919ca39e433002db1e3c3ce06a80db6141a28447e9960c2c0e580879e887d195216884e8044b1c9e163487304cb2be83cf083793d3221e4b4885b0f2d0bd458106680016⟩,
⟨753,0x33a024a0700284130086030007802800a,11,0x514815d9619175e585026a0bf313a0132cafa0016⟩,
⟨1017,0x1ac708c83c00c204101f00e003a011,7,0x27d01e30cc329225864a281452⟩,
⟨1019,0xdd56b1f34426708c03c013809804801840ac0540208080018005,9,0x9f402d60bbc6618ce60b44112c2c684cb⟩,
⟨738,0x1a9c050827c116011,44,0x2c033145cf8e99056e524cb0c83fb00e600001140277046a07601fc82e205e2393c22585a211ec163426595f41e7858102f5066021cc36d816d96072c043cf48378fd3110621f49e9910f25a4274085b0f2d⟩,
⟨753,0x37ae06102d810406e02000e806402200a,2,0x2d582b7⟩,
⟨1019,0x14209f0458174032011,81,0x1026202440dc88f904f232449a03748cbe07981f9c1fc13e1198a49e49ae135d19724a709578d5c28562b506920ae216fa2e7c59b8bdd1e6c28385080a0f29dc1430aea156724e22f18aeb15d02bba5744939933c194032a066b8ce714e03cf0afa058d05e2144016d866021cc140892e0a111a06145c60d8baf077a21f49e9910f25a4274085b0f2d28a45864b0a160e284658201710016⟩,
⟨1877,0x353b9d10ff06a033c100074038017c0b8058027c11607102e016c040011,34,0x9f0936b22d24af48a808e420ae34a058a8f8117762c805f286e90c4a0f3020909f41e3c274043e925c27a642d87968c1b29aa5864b0a160e2c1032a079e0016⟩,
⟨3408,0x353a1fe08003fc1ec0f105f01840be05b,5,0x136c162a4af45900be5⟩,
⟨3408,0x6a743fc10007f83e41e20e8070032817c0b7058027c11c08002e016c040011,13,0xb151cc010405a706251aa049e460d94d52c325850b071608⟩,
⟨3663,0x353ba6f0f804001e20e805801840a2011,11,0x4f849b5135b15a82c549199232081c10405a70016⟩,
⟨3408,0x6a743fc10007c83c41d00e006502f816e0b004f823810005c02d8140040011,10,0x5dd8d280c4a354060d94d52c325850b071608⟩,
⟨1877,0x32ec0a104f822c032011,75,0xe90075162a2b5098e131a246034a02ff020e041e27dc40409821aa0393c662875507f6571caf115492ba657409389273250e4cf05380ca01e7832a0afa058d05e22f1868185100a04145c5d783bd11ec198087302db1e3c3ce05070a0d142028447e9925c110621f49e989d01836443c96910b61e5a335c6739423288a5148b0c96142c1c58201710016⟩,
⟨1439,0x1a9dd37e5d82000f105b82c012008b04081a80c20370100074022007,39,0x83c14e01d214e02c5498d134f15a8167c72792302b8e574c2f9142b1922340c69405fe13ea27dc404098225a4220ca118ce7288a517cb0c96142c1c58202d109d0216c3cb46680016⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2544,0xda86a774de10007c83c41c00ca05f02dc16009f04702000b8050020808003a011,38,0x69209f026ba32e462d1232244e4c6856a031d05e0115c5380b5815143540ae395e22ba6574093993fd19ae339ca11945f2a10168830f8baf0c445354b0c96142c1c306cb040016⟩,
⟨2544,0x6d4353ba6f08003c41c00ca05f02dc16009f04702000b8050020808003a011,23,0x398098e0d28162a4ce85dd8b2014e02e705480cd313e01894311142319ce306cb0994d52c325850b071608⟩,
⟨2544,0x6a773a397608003c41c00be058027c12008b02e008003a011,57,0x97c171622f45ac054a0abe24d8228079e05f00bc03ba032107d20fb03da88961a50398099d0a70162a10242080b4e13e0167c79a8f361e683c7879c087d24b84f4c60d94932a1e168879e0ca01950335c673942300000288a2f96192c285838b0409d0216c3cb416d8016⟩,
⟨162,0x353b9d1cbb04001c00be058027c12008b02e008003a011,34,0x3ba079e06381e9449b01cf0bf217cc20909f407f033144f8000001443cd479b0f3405b6220c43e93d318365114a2f94932c325850b0716080b44274085b0f2d⟩,
⟨826,0x37afa6fce8e5d84ce0ba05702b013409003e01c40d406102d015c0a802000f007402200a,43,0x292c3470b2418ee51545b38c4e0332153c21b878828780bac17401280176026806c8000039e0ce818e07740f3c20dc35487a5131424d82fc85f3082427d01fc125c110621f4a22945f292616884e810b6⟩,
⟨2544,0x28011005b826810007c03801a80a004c01b80c004001e00e8044014005,20,0x18c82aec21a82ff0594537c02d88370f4a0bac04d02070bf217cc44185a213a042d806c8073⟩,
⟨3408,0x1b50d91e9bc2000fd07883a01b80cd05e02e01600a904c024011606a03201840b4011,19,0x34c475e151a050a2a2014e15e114e04abc8d793f122d231686270db6294a5864b0a135d⟩,
⟨2544,0x36fdb23ce884001b80cd05e02e016e0b004c024011608003e01c00c205a028013006e02000f0074022005,46,0x761155b056a578400e92af147633d48c9043727c204b46358d50106a24d8661079e0dd21dd01f103e907d827c003980d91e6a3cd879a02db11065114a4996190b44274085b0f2d1e783280654135d198a3490b0a0016⟩,
⟨3705,0xda86c8c2000f1076037019a0ca06482c011804c,6,0xae4158f24642b3098d133a⟩,
⟨452,0x36fdb23ce884001b80cd05e02e016e0b004c024011608003e01c00c205a02b8140098037010007803a011,27,0x35403748c9014721d3013d01c403e400004f802db294a586414e0a8814e039e49ae8d242c2833146500ca81e703c7479e0016⟩,
⟨162,0x1976050827c116011,66,0x398000040e167c40401c408120a705380e7926ba331419d0ad416b034902d305a80b5616b85ee80a219403cf065415f40968132c3aa85ea0cc0439879a8f361e680b6c78e8f382bea3cec5070a0d1420284450789d020de3f4c43e925c27a6306c88792d2216c3cb466b8ce728465114b0c96142c1c58201710016⟩,
⟨162,0x50827c116011,23,0xfec15b84c90b160288b0c96142c1c5820171066021cc0b6cafa8f3b13a041bc43e93d3221e4b4885b0f2d⟩,
⟨452,0x1ac908c01840ba03801b808003a019,7,0x122820d0b580a2016a02d5844b⟩,
⟨232,0x1bd702e0160082038010007403200a,5,0x1d007682259452⟩,
⟨668,0x364611808003c81b00c905b82c012008603c010406e02000e8064020007,11,0x33e415a8398046e07640ef044b2be857c81d80016⟩,
⟨826,0x3757b230f804001e40f107403341920b003d01d80bc03e,9,0xd2812f04f9c65f122724664c68a879619⟩,
⟨162,0x28413e08b,76,0xbf21e884fa0cc50674129c24e879e046e1dd056a005300f401ec000029c2b8e574c49b1273266c15a42a505671a06144028b8baf01d0108c17801c414e01088a49945f28a4508cb0716192c103064b0316041e7857d022585a2099257c81c603b00144220c92e087d27a63f4c887906f1422283496909d02bea42d879d82db1e683cd879a8db61e5a19808730016⟩,
⟨567,0xd3783c41d20c9,4,0x27c24cc49978016⟩,
⟨668,0x1820a100f007000c004,5,0x5772be20b780010000⟩,
⟨668,0x8e030414202000f006400c004,3,0xb4c14e0000⟩,
⟨1019,0x7f02000fd07883941b80bc,3,0x4abc9f893ed⟩,
⟨1439,0x10e87e02000fd07c83a01c80b7,3,0x49d493c0016⟩,
⟨1877,0xf084001fe0f907903a01b00b8,4,0x2ba426f8ad715ac⟩,
⟨2034,0x34dc0a80480104074031,4,0x2be857c830887f2⟩,
⟨2544,0xd63e74049609803380e006e030014808002200c,24,0x16ae28d402100c32c285140b0c806a28ee51e434c80b417900a1c16a053a01b0004caf895f21e5a42d826595f4⟩,
⟨3408,0x6b1f4dc06a02000e006002e01680a404001e00a0044010005,9,0x19128765104034843c0b6400540938074⟩,
⟨343,0x1a6e0940300130090033010006e029,34,0x675815700d817a86a800740ece03f0658865e0e2213a414382d40a740ec0b0396021256255c4e612a9024e036000995f12be43cb485b09d0099657d04e58016⟩,
⟨512,0x6b1f4dda3e033010006c03001700a404e02000c8044018005,15,0x800a21945028e235400d40767196213a414382d40a74274000a80d8⟩,
⟨512,0x358fa6ed1f019808003601800a404e02000c8044018005,12,0x19cc01a4b0c9441288a0b801b40200196213a409380d8⟩,
⟨3408,0x358f9d008882dc13006e03501a40cc04001f00e806c02c0148080038011,67,0x4e78693903d12f24f502bf0cc3086a49bc73c13e40e8031ac6810b7216f82e10423848e175e327c622851116ae2ed860d022200840fa001b00c318e8582c6731614289c20bca7795092c325108a219441287e51149de8bc809d20a1c16a053a1a745828b06012701b0004caf895f21e5a42d826595f4192015e44e80016⟩,
⟨3737,0x1baad6383a01c80da06c03501800ba05b82b813c09604381e00e006a033018004e017,22,0x883139e092e40f4ab695671cf0497c9f20ccf24c44f5064f9384183434086618c742c165850b050016⟩,
⟨3758,0x4001f20f607903a01c20da06c035c1a80c606002e816e0ae04f025804e017,8,0x220c125c9cf156d2ace40f492f9262⟩,
⟨3768,0x6eac1f20f607903a01c20da06c035c1a80c606002e816e0ae04f02580ec06e02f00f804e017,7,0x34a04bd13d81a5c3ab8a879619⟩,
⟨2447,0x2fc07f03c01d80e006e030017808003e01e80e805801c,5,0x15100af8263c4bc897a⟩,
⟨3897,0x3757b4ed6383fc1d00e406d03601a80c005d02dc15c09e04b021c0f007603801b80d406002f00f804e017,15,0x39b482113f7273c325075c126e1cf04e1060d13e4284e5848b050016⟩,
⟨3901,0x1b7dd6383e00f0072,3,0x50846698d03⟩,
⟨4042,0x6b1c1fe0f907b03cc1b00b705302580c0036,8,0x2ace57544349260182e4954a0e9262⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2447,0x19d0106830016e0ae04c01c80dc06a034819808003e01d00d80580290138080038011,66,0x75c10321cf04df89ed15d0274c506864c0cd71f94333c79e8c9f1e7234a04c7950f2c323a642848b7c08662d4c423848e175e317c3a0874018d601081f400360186311441894f1289c4ef45e404e9050e0b5029d16072c0424ac9548d3a024e036000995f12be43cb485b04cb0d6632402bc90e80b1a57d04e80016⟩,
⟨3737,0x1fe0f907b03c81d00e106d03601a80d005c0274136060,7,0x4e789bf0bff2ba01d549d313d8⟩,
⟨3768,0x34da24b09403fc1f20f206d03601a80d005b829813a08703901a80c004801800a4032005,29,0xe5428344fdc6358a6f198a30fc6390c422c10306860d8e9924f242d8b03960201fe324012c84e9024e0a1c16a053a24c4328066b8016⟩,
⟨4044,0x6a6c2500f907903801b40d805e02dc15a0a604f025811808703901a80c005a02b013006c0300148064014005,33,0x1189249055947a58cd922f4495894592732ba040c873c126e2406331461f8c7217082b4c60d0bb11836581c07f8c9004b213a4093828724c4328066b8016⟩,
⟨4175,0x4580fe07b03001740b7057027804e017,4,0x220c125cab61566⟩,
⟨3758,0x6eac4cc24b11685f81f20f607903a01c20da06c035018c0c005d02dc15c09e04b01fc0dc05e02600f804e017,11,0x2b5868a13601a4825ec9b293d71a5c410c7571382⟩,
⟨3758,0x6eaf4da26612585f829c0fe07c83d81e40e807083681b00d406002e816e0ae04f025810e06e02f013009404801f009c02e00e,10,0x58a8a6f06a039c873b0a561d5c4e088278d28⟩,
⟨3758,0x3757a6d12585f829c12807c83c81b40d006002e816e0ad04e825811808703901b80d405e02d01640ac055026012809003e01b00c005202700c805c01c005,28,0x18e44e1093b126f1d5c3f3075c050916f8581cb0100ff0d66324012c84e9024e0a1c16a053a10fa43a087691f51940335c5d78016⟩,
⟨3668,0x6eaf4db9d012585f829c12807c83c81800b7056827413008c03c01c80dc06a028813009403e01b00c0052027010007c02200e,55,0x50686940e5412f44da84238b14198a31aca780b390820143c61f8c7218842d4852e0b5716b03ab82470a79175e01081f4003601865148b0c93bd17904aa4b0396021a7409642748127050e0b5029d00ff002657c4af90f2d216c132cafa06b3169c328066b8016⟩,
⟨75,0x6c8b5379d008803e41e20ec074039c19a0c905b829813009003a01840a204001d00e006c0300160090038008,49,0x13d0161e4a6c9a802161a4c564caec95c42afe15fc219082f231046247371450289a51309b500c316281484208004b187a197895483b001b0004c265887d169c583893b132d2c0e2ed89de8bc81cea34e8af895f22be83cb485b09d0⟩,
⟨75,0x6eab4db9d008803e416e0ad053026012008c03501a40cc051026010007403601800b005201c,49,0x134315984da8ac60e6e2b0a5744ae8132e21f030680259203198649d862f8a6f0ea431c462a0ad32c10327cb07072f2c1658509de84e9050e0b5029d04cb1a745828b039602024e004caf895f21e5a42d84e80c900b1a57d05a70016⟩,
⟨75,0x19d009403e41800b7056826012008c03c01c80dc06a028813008003e01d00d806002c014809c03800e,65,0x15d02ac44cb853784880e562ec464c96080e9e146801b00c302da5080a11142128464954a0f13f927de4e8c9ca94521ca858640259262176e4ef4359858d0af23540b03960212564aa4a8594b5155052a04c791f501fe09642748127002657c479690b6050e0b5029d04cb076057c8afa065e1790274000b0032⟩,
⟨534,0x3d81e20e807383841b00d7067831814c096,4,0x208646289b2936a⟩,
⟨75,0xce804a01800b7056826012008c03c01c80dc06a028813008003e01d00d806002c014809c03800e,89,0xd281e723450423857f29e610d841a149d293c06b855e8ad606a04d8010b0a5724dc2df061e8b8416ae12382908baf1cea317c635804207d000d80618a6f0e6a31c462a14522c10327cb0c8bb62c1c3cf464a07451a08340c02593bd1a74005406c0ca12c14581cb01092b25521acc648087d0af243a02c694b529782aa0a54098f23ea03fc12c84e9024e004caf88f2d216c0a1c16a053a09960ec0af915f40cbc2f204e80016⟩,
⟨75,0x67402500c005b82b413009004601c80dc06a028813008003e01d00d806002c014809c03800e,29,0xc30a38513c5db0c46188409bc02593bd179013a414382d40a740ec0b03960212564aa407f80132be257c879690b613a0132cafa0016⟩,
⟨75,0x69b82500c00540260120040,78,0xae395af240a30589eb136c26d243e06940baf17dc172406184102a1e51486629360162e58645698414157a33986728ce719b8012c5a703cd1aa00da035086a00ece1dd42bc858d00ea01d00398338040021ec43e8c9002ae03fc12c81312bea57e0658865e0e2213a414382d40a74132c1d816072c0424ac4ab92a9024e004caf895f22be8272c79690b613a01be8afe89cc⟩,
⟨343,0xbf05d80fe07d03c01780ac03e01b00bc052027,4,0x12f2211c3508697⟩,
⟨75,0x34dc0c00540260120040,92,0x14ae1ebc3d9834502ae349c74c857c24c449bc21c087b091c087824307670af2163418d007500e84cec017801b14de28d45b90b7c1a0458205a70b8416ae14442800baf193e2ed8a10960e079a010801b00c32c163398b0a0c3d297c510ca2814ef2a125864115147728e851cca3c804b01b0049cb06160a0026581c1d815f12c040a1c2748711099657c849586fa25522f209de865e2be8255cafe8cb11396273016a053a1e5a42d84e80016⟩,
⟨512,0x92c43a1fc0df04001fa0f607a037c18c0c005e02e016e0ae056829813c096048822010e036,2,0xab1084e⟩,
⟨1328,0x37ae07a01f00ec06401a,2,0x49d8530⟩,
⟨1324,0x41807a01f00ec06401a,2,0x49d852c⟩,
⟨1325,0x42007a01f00ec06401a,2,0x49d852d⟩,
⟨1326,0x42807a01f00ec06401a,2,0x49d852e⟩,
⟨1403,0x40807c02000f405801c,2,0x49d857b⟩,
⟨1405,0x41807c02000f405801c,2,0x49d857d⟩,
⟨1406,0x42007c02000f405801c,2,0x49d857e⟩,
⟨1407,0x42807c02000f405801c,2,0x49d857f⟩,
⟨1404,0x41207c02000f405801c,2,0x49d857c⟩,
⟨1408,0x43207c02000f405801c,2,0x49d8580⟩,
⟨1322,0x40a07a01f00ec06401a,2,0x49d852a⟩,
⟨1323,0x41207a01f00ec06401a,2,0x49d852b⟩,
⟨1327,0x43207a01f00ec06401a,2,0x49d852f⟩,
⟨273,0x238061026810403a005,2,0x2cd8111⟩,
⟨1378,0x2f807d03c816c08201b,2,0x5018562⟩,
⟨1871,0x34dc24b06d82400e2031,2,0x9de881d⟩,
⟨1807,0x33a20c003880e8062029,2,0x3ab070f⟩,
⟨2076,0x34dc24b05d82400e2031,2,0x954881c⟩,
⟨2077,0x3f00fd07c83a01b00c1,2,0x94a127c⟩,
⟨2126,0x3f80fd07d03e41b80c1,2,0x96e8d5c⟩,
⟨2447,0x43a0f707083681b2099,2,0xa0f0d81⟩,
⟨251,0x4640ce04401680a4032005,2,0x3ab00fb⟩,
⟨3408,0x3c41b00c90548280122087,2,0x7f08de7⟩,
⟨2182,0x6f5c10007f03c816c076037,2,0x49d8886⟩,
⟨3275,0x6eac4fc26606602040f2071,2,0x6848ccb⟩,
⟨3420,0x7201d00cf0648310122087,2,0x6d38d6b⟩,
⟨2090,0x6f5c0fa05f02d80f8076032,2,0x49d882a⟩,
⟨2089,0x6f5c0fe05d02d80f8076032,2,0x49d8829⟩,
⟨1320,0x4780c205702080dc03e01a,2,0x2e30528⟩,
⟨2266,0x6dfb6a1b230808384182037,2,0x69708da⟩,
⟨3435,0x6a01d00b705802bc1520a4,2,0x8db9152⟩,
⟨3457,0x7e02000f907a03841ae0b7,2,0x931125e⟩,
⟨3559,0x7f01fa0f907603841b80bc,2,0xa1592ad⟩,
⟨1436,0x5000e206102080f805201d,2,0x392859c⟩,
⟨3668,0x6c8c4940fd07c838413a099,2,0x969106e⟩,
⟨3758,0x6a01d00e705b82c015a0a9,2,0x8db91a6⟩,
⟨177,0x4a00d003801800a4022005,2,0x9380b1⟩,
⟨3768,0x7e01f20f106c03541920c1,2,0x94a127a⟩,
⟨831,0x4780bc04101b807c03200e,2,0x26b033f⟩,
⟨3897,0x6a01e20e806082a414c0a4,2,0x8de1151⟩,
⟨3428,0x64019e0c90580280122087,2,0x6d38d64⟩,
⟨357,0x66882300a9044821c0b0041,2,0x90165⟩,
⟨1064,0x4700c205b01e007c03a014,2,0x2c90428⟩,
⟨1595,0x69b84960b10548184082021,2,0x31e863b⟩,
⟨270,0x6f5f3a02661250284032005,2,0x9e9810e⟩,
⟨1487,0x6f5c0fa05b01f00ec06401f,2,0x49d85cf⟩,
⟨2361,0x5f010007d03c81700b603b,2,0x49d8939⟩,
⟨2540,0x6b240f206a03401840b4041,2,0x4fa89ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨289,0x4a00d004901800a404c005,2,0x938121⟩,
⟨1623,0x67401c00db048821c0c2021,2,0x9de8657⟩,
⟨4044,0x8841fa0f307803841820ac,2,0x95a91ec⟩,
⟨98,0x4a00d00300148064014005,2,0x2748062⟩,
⟨4175,0x7e01fe0f907a03841b00b7,2,0x9311260⟩,
⟨1977,0x6eac2020f9078810406e030,2,0x96d07b9⟩,
⟨1780,0x69bc1000790350168052019,2,0x27a86f4⟩,
⟨2456,0x7f81fe0fa07b038418209f,2,0x8928998⟩,
⟨3406,0x7f81fe0fa07c83781820b7,2,0x96f0d4e⟩,
⟨668,0x4701820a100f006400c004,2,0x330029c⟩,
⟨4206,0x12507f03f40fe07e83e41d80ba,2,0x9691299⟩,
⟨1124,0x3f816c07c03b019008003e016,2,0x49d8464⟩,
⟨1126,0xdeb816c07c03b019008003e016,2,0x49d8466⟩,
⟨1125,0x8c816c07c03b019008003e016,2,0x49d8465⟩,
⟨1486,0x4001fc0ec05b01f00ec06401f,2,0x49d85ce⟩,
⟨1127,0x7001fc0b603e01d808003e016,2,0x49d8467⟩,
⟨197,0x8c81e40d40610248104022005,2,0x4fa80c5⟩,
⟨2093,0xdeb82000fa07902d80f8076032,2,0x49d882d⟩,
⟨2091,0x10602000fa07402d80f8076032,2,0x49d882b⟩,
⟨572,0xd79092c230049014808003e019,2,0x151823c⟩,
⟨1230,0x8f018409e04101b807c034019,2,0x2e304ce⟩,
⟨1232,0xd90024411e06102080dc03a019,2,0x26884d0⟩,
⟨2267,0x10e83dc1ae0b7047022010e037,2,0x47208db⟩,
⟨320,0xce8046013c09802c0104052005,2,0x3928140⟩,
⟨276,0xcd1046013006102b810403e005,2,0x2e30114⟩,
⟨321,0xd3789281b2079034019c052005,2,0x3930141⟩,
⟨2053,0xcdd88c41d00b805201c4082031,2,0x4128805⟩,
⟨569,0x8c819c076037014809002c008,2,0x38e8239⟩,
⟨3872,0xd91038416e0b004f827412208b,2,0x7ea0f20⟩,
⟨3464,0xd1f06a01820bd05802a4110087,2,0x9498d88⟩,
⟨3412,0xd1f06a01700b0054824411e087,2,0x6d30d54⟩,
⟨4227,0x7f83e41e20e807383601a00b0,2,0xa0d122d⟩,
⟨285,0xcd104601520890438160070020,2,0x9011d⟩,
⟨1215,0xce8092c3220d8060822010e018,2,0x95484bf⟩,
⟨1438,0xce8092c280079030810406001d,2,0x48f059e⟩,
⟨2220,0xce8092c28007d0308174082037,2,0x4fb08ac⟩,
⟨695,0xdeb817008203700e806402200a,2,0x26882b7⟩,
⟨2092,0xdeb82000fa07402d80f8076032,2,0x49d882c⟩,
⟨696,0xdeb80ec06e02000f807402200a,2,0x44502b8⟩,
⟨2520,0xd9184041e00e10608184092041,2,0x69709d8⟩,
⟨3455,0x11883a01b00b70548264110087,2,0x8db8d7f⟩,
⟨3454,0x11283a01b00b70548264110087,2,0x8db8d7e⟩,
⟨1241,0x9b02d80ce04101b80c803e019,2,0x2e984d9⟩,
⟨2181,0xdeb82000fa07902d80f0076037,2,0x4450885⟩,
⟨2066,0xdd5e9bb3a20e804c81c40c2031,2,0x4098812⟩,
⟨1989,0xce8092c280080030810407c030,2,0x50d87c5⟩,
⟨1424,0xb0038010006102d814003e01d,2,0x2c90590⟩,
⟨2067,0x118836016e0b00548264110087,2,0x8db8d7c⟩,
⟨441,0x116833c1920a604b024410e006,2,0x6d381b9⟩,
⟨928,0x125836c1800b10548100074010,2,0x9de83a0⟩,
⟨3452,0x12507f03f40fe07e83e41ca0ad,2,0x8ff11fd⟩,
⟨3555,0xcf03841ae0c105b827c122087,2,0x7e98de3⟩,
⟨4228,0xe003fc1c20c105e02dc1600a0,2,0x9309129⟩,
⟨2258,0xda76c843500e805b82c0152088,2,0x8db88d2⟩,
⟨2494,0x10e87e02000ff07c83a01b00b8,2,0x94709be⟩,
⟨452,0xd6484600c205d01b808003a019,2,0x27801c4⟩,
⟨232,0xdeb81700b004101c007403200a,2,0x26880e8⟩,
⟨3547,0x24a06082e816e0a904f8270122087,2,0x7e98ddb⟩,
⟨2319,0x1ac712504642020f203c81a80b0038,2,0x697090f⟩,
⟨2184,0x1ba908c83f81f808003901c4076037,2,0x49d8888⟩,
⟨4234,0x24a0ff07e81fe0fc078839c1740b7,2,0x9691263⟩,
⟨4246,0x23008003e41e40e807083681b00b7,2,0x931125f⟩,
⟨3743,0xf605f02dc1600a9053025812a088,2,0x8db8e9f⟩,
⟨1131,0x1bd703380f806e03201800a4048016,2,0x38e846b⟩,
⟨543,0x111060010407803000f8064028008,2,0x26b021f⟩,
⟨1675,0x1ac909b01d40b405901f00dc064026,2,0x492868b⟩,
⟨4260,0x1f107c83a01ce0e106c03041600a9,2,0x96b11ae⟩,
⟨4306,0x1f80d404001f20ef074039c1600a9,2,0x8de91ad⟩,
⟨2081,0x19d013384001820a9050026410e031,2,0x4128821⟩,
⟨3427,0x19d0125864019a0c90580280122087,2,0x6d38d63⟩,
⟨914,0x19ba12583041620a901d00b8058010,2,0x3ab0392⟩,
⟨290,0x17903a01b00d006501c00c0052005,2,0x938122⟩,
⟨3453,0x1a80cc03a01b00b70548264110087,2,0x8db8d7d⟩,
⟨699,0x19d0cd109282300a104c016002800a,2,0x4e802bb⟩,
⟨1518,0x1a6c08c02601000790340160052020,2,0x39305ee⟩,
⟨3322,0x1b2307e83cc1e00d806082e0158078,2,0x95a8cfa⟩,
⟨2818,0xde06783281920b0050024410e04e,2,0x6d38b02⟩,
⟨2128,0xe806c02f816e0a904c822010e036,2,0x8db8850⟩,
⟨1591,0x19bacbb89283300a004c81840b2021,2,0x4e80637⟩,
⟨4339,0x1b22d6387e01fe0f907403681b00c1,2,0x94a127b⟩,
⟨3769,0x22c080030416e0b005782a4140088,2,0x8db8eb9⟩,
⟨3922,0x10007e83c41d00dc06802c015a08c,2,0x9008f52⟩,
⟨1423,0x1a6f07002000c205a028012403e01d,2,0x2c9058f⟩,
⟨84,0xb105682a414e087017804401e009,2,0x90054⟩,
⟨138,0x19ba12584601b605801c0064022005,2,0x6c008a⟩,
⟨4355,0x23007c83c81d00e106d03601820b7,2,0x931125d⟩,
⟨3767,0x231080030417c0b00548298140088,2,0x8de0eb7⟩,
⟨2277,0xff07e83c41d00de067833410c04e,2,0xa0d88e5⟩,
⟨2495,0x22110e87e02000f907403681b00b8,2,0x94709bf⟩,
⟨753,0x1bd7030816c08203700e806402200a,2,0x26882f1⟩,
⟨3423,0x1c20cd05e02e01600a90530274122087,2,0x6d30d5f⟩,
⟨109,0x34d8110060010407401f00c8044018005,2,0x26b006d⟩,
⟨1550,0x37ae0e003e81c40c205b01f00ec062020,2,0x49d860e⟩,
⟨1559,0x37ae0e004001f40c205b02800f8076020,2,0x49d8617⟩,
⟨1122,0x40a07702a00f8076032010007c03a016,2,0x49d8462⟩,
⟨4219,0x3f01f607f03f41f20e106b030416c099,2,0x9eb907b⟩,
⟨3539,0x49410006082e816e0b004f8264122087,2,0x7e98dd3⟩,
⟨3844,0x1fa0e807283341880b805802a414808a,2,0x9f88f04⟩,
⟨8,0x23810c01d80b004001f00e8050020004,2,0x49d8008⟩,
⟨551,0x4ce12803280f00600290100064028008,2,0x2748227⟩,
⟨2483,0x38019a08003681820ba05b82c0140040,2,0x93089b3⟩,
⟨45,0xca03b01c00c804001f00e8044010005,2,0x49d802d⟩,
⟨105,0x41a07203500e006002900a0044018005,2,0x938069⟩,
⟨3471,0x3f01a808003e41b00c905b82a4110087,2,0x8de8d8f⟩,
⟨2371,0x36fdb2307201fc0fa07103501a408203b,2,0x5028943⟩,
⟨3426,0x390190074036019a0c90580280122087,2,0x6d38d62⟩,
⟨3745,0x1f40db06082f81760b204e826412c088,2,0x94f0ea1⟩,
⟨3644,0x36c1a80cc03e417c0b705802a4132087,2,0x8de8e3c⟩,
⟨2518,0x369db22d6385e00f20680308168092041,2,0x4fa89d6⟩,
⟨3475,0x1e80ec07403941b00cd06482e0152087,2,0x6d70d93⟩,
⟨2467,0x3801b008003c01820bb05c02a0120040,2,0x94f09a3⟩,
⟨2471,0x34dd9770e002f01700a9050027012e040,2,0x4e809a7⟩,
⟨2287,0x3c210007c83a01c20da06c02f816e037,2,0x93108ef⟩,
⟨3063,0x2000e106c034019e0c105b827c10e060,2,0x8878bf7⟩,
⟨59,0x33759a308c03841820a101b8064010005,2,0x278003b⟩,
⟨235,0x37afaf4d63e7404960370128080032005,2,0x34100eb⟩,
⟨183,0x1fe0f107403841a00cf06302c011c04e,2,0x9eb00b7⟩,
⟨325,0x347c1a907883841b40a004d8244110087,2,0xb08145⟩,
⟨3135,0x364612803901c40d40300148064014005,2,0x2748c3f⟩,
⟨4042,0x358e0ff07c83cc1b00b705302580c0036,2,0xa0f0fca⟩,
⟨1551,0x6eac3f00f906c02dc10207102080f006e020,2,0x441860f⟩,
⟨1558,0x6f5f645ac707002000fa05902480f8076020,2,0x49d8616⟩,
⟨1393,0x9284180db04f82740fc07c01f00ec06401c,2,0x2f50571⟩,
⟨130,0x1c80d406602080c005202000e804401c005,2,0x938082⟩,
⟨3725,0x6403180e106f83741aa0ac04e024411c088,2,0x8a68e8d⟩,
⟨34,0x66882520e104c00a404001f00e8030010005,2,0x2cc8022⟩,
⟨1267,0x6eac2f01010798368182079034016806e019,2,0x69704f3⟩,
⟨3459,0x4001ec0c105e02dc1600a9050027c110087,2,0x8db8d83⟩,
⟨380,0x6f5f645ac707002000fe07d02c0134092005,2,0x60d017c⟩,
⟨166,0x38018008003081600a0041018007c022005,2,0x2e300a6⟩,
⟨3339,0x99849619906d03241740b0050024410e07a,2,0x6d38d0b⟩,
⟨2130,0x3d81bc0be05c02dc1640a004f823810e036,2,0x7078852⟩,
⟨2195,0x6c8f58e17e07c03c80fe071037017807c037,2,0x6948893⟩,
⟨2087,0x6d3b64213605b02a414e08703c80f806e032,2,0x4420827⟩,
⟨3710,0x6c8b58fa6e07083681920a004c8244116088,2,0x84e8e7e⟩,
⟨835,0x58023c0e004001840b605002080dc03e00e,2,0x2e30343⟩,
⟨3480,0x6b243900e106f83681b00cf0668324110087,2,0x98c8d98⟩,
⟨2279,0x7e038010007c83a01b00c105b82c0140037,2,0x93108e7⟩,
⟨3560,0x8c043a0f907b83d01d80e806d032416e0a4,2,0xa0f0de8⟩,
⟨2544,0x6b1f3a024b04c019c06e030014808002200c,2,0x38e89f0⟩,
⟨2293,0x10c01f80f807603a81c00d006403001600a8040,2,0x49288f5⟩,
⟨230,0xda76c842320a803500f00740300148074032005,2,0x27480e6⟩,
⟨3416,0xec07201f00e8070035819e0c90630260122087,2,0x6d38d58⟩,
⟨208,0x10a0814100079035016007803701900a4028005,2,0x39300d0⟩,
⟨277,0xcd1026011407203501900b004101800a4040005,2,0x938115⟩,
⟨3425,0xce809984961fa0c804041e20c10580244110087,2,0x7ec0d61⟩,
⟨1065,0xdd488141fc07202b015007c03b019008003a014,2,0x49d8429⟩,
⟨444,0xd6483a01b40d806482dc1600a904c823810e006,2,0x8db81bc⟩,
⟨2185,0xda86c842fc17c073039010007f03e81c4076037,2,0x49d8889⟩,
⟨3754,0xe006a02000c105e02dc1600a9052028012e088,2,0x8db8eaa⟩,
⟨3074,0x11806682000f207083741b00cd05d0280136060,2,0x9ab8c02⟩,
⟨488,0x1b22d63838010007f02c00ec06e029010007c03a007,2,0x38e81e8⟩,
⟨108,0x19a209401c80d406601800a404001f00c8044018005,2,0x93806c⟩,
⟨776,0x1b23079833c19806802c014009e04d024811005a00c,2,0x9f78308⟩,
⟨286,0x19d00c804701c20cd05802a412208804380ec040005,2,0x7ed011e⟩,
⟨2360,0x369da9b0f805f82f8100078838416007f03e818407c03b,2,0x49d8938⟩,
⟨2751,0x39819a07603841b40cd06502e816209b048823c10e04c,2,0x7fb0abf⟩,
⟨1422,0x35922670bc047823808003c81a00c203e01e00e003e01d,2,0x2c9058e⟩,
⟨336,0x37adba910284041f20c103901c40de0680280124060005,2,0x6970150⟩,
⟨2362,0x6eac49410007003601780b0050026411008704001e40b603b,2,0x49d893a⟩,
⟨588,0xdd483f81f80e005b82000d006102d81400760370148090040008,2,0x49d824c⟩,
⟨58,0xd9169b73441c808c03a01b40d806802a410e05a0208080032008,2,0x9003a⟩,
⟨512,0x49621d0fe04001fa0f607a037c18c0c005e02e016e0ae056829813c096048822010e036,2,0xab40200⟩,
⟨4393,0x4fc26612583300fe07d,3,0x3450688934c⟩,
⟨4394,0xdeb6b1c2800f407083601820be05e02dc1600a003f01e00d405602080e0060020,7,0x44cc93c86061a4e2e00b061619⟩,
⟨1060,0x347c12908c010407e0360148080032005,77,0x353197c2c587c48e7114ac549c0d80dbe1fe40eb4538960722543f9c6e210f107600e382c6820f19ea39642120b3a0a2e2e8c21c0d3a174210b060f93d325a41e0479a853a0ece1e801b005db043c17280d1148f28865168a2314b328ea51dca3a147328f232c44ab887d10f600544c68716024e08a006c0baf022e14942540036050e0b74af895f22be857e8afe84f4⟩,
⟨609,0x1a3e08c010407e0360148080032005,27,0x311062f8cda08701e04a37019403501a8007f824f04c2109009382870e2c32c44ab82dd2be257c8afa15fa2bfa13d000a80d8⟩,
⟨1060,0x1e00ea06a0348120050027,4,0xd9c317c3568cda⟩,
⟨1814,0x44a0be05c02dc1600a90530258110036,5,0x11701d7421a0aac1564⟩,
⟨4394,0x5f82ec08003f81e80f005e02b00f806c02f,4,0x108e1ec44be097b⟩,
⟨4407,0x1a6c08f017808202c010007c02c00e,5,0x7600b94156819f033c⟩,
⟨4409,0x1a6f06401e40d4069,2,0x5380a9e⟩,
⟨4410,0x19d107801e40d2049,19,0x32605528cd719ca582862996071932580865815fb152a2a5cb0216082c1c33145500016⟩,
⟨4433,0xd3601c80d204902200a402800c,8,0x188e006c396072b00b8049c6590014⟩,
⟨4434,0x1a6c03901600a004902200a402800c,7,0x528013f801822a201700938014⟩,
⟨4481,0x7002fc13e08f,3,0x42d888c0f9e⟩,
⟨4495,0xdd485241f804d00f807402800c,10,0x17805a728b4348ca5014a50b4416444e80599⟩,
⟨4518,0x8c41b00b8050027413208a,2,0x780101e⟩,
⟨4525,0xef03e41ee0df06d033816e09e,3,0x442893c926f⟩,
⟨4526,0x364424b06c82640c003b,10,0xb03960217fa57b44aa09572bf05810b04160e⟩,
⟨4588,0xd37027803c004,7,0x4caf88f3c2be4170c2e095f8⟩,
⟨4605,0x5200ca058028012408c008,3,0x28e413d0283⟩,
⟨4618,0x38c0ef06b033818e086,2,0x9890d4d⟩,
⟨4643,0x38c0ef06b031c10c04f,2,0x9050b2d⟩,
⟨4651,0x9401a00ce04902380e005200a,6,0x93800004a407cc356028b⟩,
⟨4653,0x7c02000f107703941a00b0,3,0x4fa491a9233⟩,
⟨4677,0x34dd9d107883041740b1,3,0x479490a91f9⟩,
⟨4701,0x12584001f20f207403841b40c105e02e81600a0,10,0x4df93a72ba455bcab709bb225e286c94a0016⟩,
⟨3444,0x1a80cc03a01700b00548280132087,2,0x6d58d74⟩,
⟨4702,0x2000f607883b01d00e7067833418c0a6,4,0x2b8c46209a8136a⟩,
⟨4703,0x8100d804101800b404800c,2,0x17d8781⟩,
⟨4704,0x37af9d01330928142005,6,0x265810e20e657d096913d3⟩,
⟨4020,0x3600f006002c4150090,3,0x47d47da0fb5⟩,
⟨4021,0x1af6d6383cc0ac054,3,0x2d749d19395⟩,
⟨4707,0x23007903a01b40d80680324110087,9,0x12ed27be4e0c73a8e721da839bcac20016⟩,
⟨4717,0x10007e83e81e20ee07603a01a00b9,6,0xae395df26da4acc9499298⟩,
⟨4730,0x1f107903a01b40d00648318132088,5,0xed4211c5604ae295c6⟩,
⟨4731,0x4001f20f207403601920b704c8250110087,5,0xe9d1b2a38349310016⟩,
⟨4732,0x20902e01600aa04400a0030010005,3,0x1a202210018⟩,
⟨4740,0x20d02e01600aa04400a0030010005,3,0x1a202218019⟩,
⟨4761,0xd37030013c09001d00b8058021,4,0xc8627303af8767⟩,
⟨4774,0x39810107e83ec1b80d0066832811807b,3,0x2b305771412⟩,
⟨4781,0x17b03601a809a03c01d00c005c005,7,0xbec03e8128059453f0a7f8068⟩,
⟨4794,0x369fac707903c00e006a,5,0xcd719ca32606628016⟩,
⟨4812,0x3645ac702e81640ac01b,3,0x2d5c2b30b6f⟩,
⟨4825,0x34dd9d106082e8162091,3,0x47947f18fe7⟩,
⟨4887,0x4a00f206701b80c0052024,2,0x3310744⟩,
⟨4936,0x6601820b704e8264110087,3,0x35b080f106a⟩,
⟨5073,0xce802600c2021,3,0x132c27295f4⟩,
⟨5100,0xfe06a030816808203f01d00b004201b,4,0xa76166c3d48550⟩,
⟨5110,0x1e80ec07403941880c105c02a412208a,2,0x7ef8f0a⟩,
⟨5125,0xd21e6e84960db,3,0x24d84aa12a5⟩,
⟨5126,0x34de07d03881a80d0061028013c09a005,12,0x16482cd46270aec030e3090a7716192c285838b041604⟩,
⟨5127,0x27e13303800f404c,2,0x55e93d3⟩,
⟨710,0xba05702b011406a01d00b805800a,2,0x1630016⟩,
⟨3860,0x22405d02b815808a,2,0x78a0016⟩,
⟨3862,0x22c05d02b815808a,2,0x78b0016⟩,
⟨5086,0x11603c81cc0e4,2,0x9ef0016⟩,
⟨5087,0x11803c81cc0e4,2,0x9ef8016⟩,
⟨3154,0x1b2307303900cc064,2,0x6290032⟩,
⟨3137,0x3c81cc0e403901a80cc064,2,0x6208016⟩,
⟨2491,0x22408003e41b40c105d02c0140040,2,0x4dd8016⟩,
⟨2485,0x22408003681820ba05c02c0140040,2,0x4da8016⟩,
⟨3797,0xc883e41e40d8068032418c088,2,0x76a8016⟩,
⟨3780,0xcc83c81b00d0064831814e088,2,0x7620016⟩,
⟨3583,0x8003e41e80c90500264128087,2,0x6ff8016⟩,
⟨3232,0x6dfb6a206a,2,0x6500016⟩,
⟨3225,0xda883c00e006a,2,0x64c8016⟩,
⟨3231,0x6df369e06a,2,0x64f8016⟩,
⟨3863,0x23105d02b815808a,2,0x78b8016⟩,
⟨3858,0x21d05d02b815808a,2,0x7890016⟩,
⟨3859,0x22105d02b815808a,2,0x7898016⟩,
⟨3861,0x22905d02b815808a,2,0x78a8016⟩,
⟨2150,0x1c107c82f816e0b0054829812c036,2,0x4330016⟩,
⟨4583,0x12583c81cc0e406b035015c0ac,2,0x8f38016⟩,
⟨3226,0xdbd03c00e006a,2,0x64d0016⟩,
⟨3223,0x1b7cda683c00e006a,2,0x64b8016⟩,
⟨3224,0x1b7eda783c00e006a,2,0x64c0016⟩,
⟨5082,0x10e83c81cc0e4,2,0x9ed0016⟩,
⟨5083,0x11083c81cc0e4,2,0x9ed8016⟩,
⟨5085,0x11483c81cc0e4,2,0x9ee8016⟩,
⟨3230,0x6deb69a06a,2,0x64f0016⟩,
⟨2722,0x36460e607201c40d2049,2,0x5510032⟩,
⟨5084,0x11283c81cc0e4,2,0x9ee0016⟩,
⟨3868,0x4580f106082e816208a,2,0x78e0016⟩,
⟨3057,0x358e24b07c03800f0060,2,0x5f88016⟩,
⟨1636,0x1b2107c03c00f006701b80c0052024,2,0x3320016⟩,
⟨3220,0x36420f807801e00e006a,2,0x64a0016⟩,
⟨3196,0x36420f807801e00e0067,2,0x63e0016⟩,
⟨3181,0x36fb9d107c01e00d4066,2,0x6368016⟩,
⟨1867,0x358e0f003c81a80d2029,2,0x3a58016⟩,
⟨1875,0x36460e607201e40d2029,2,0x3a98032⟩,
⟨4150,0x10e839817c0b7054829814a096,2,0x81b0016⟩,
⟨4391,0xfd07c83c81d20c105f02c01520a0,2,0x8938016⟩,
⟨3227,0xdd56c841e40e905481e00e406a,2,0x64d8016⟩,
⟨3590,0x10e83fc17c0b7054829412c087,2,0x7030016⟩,
⟨4571,0x21d07903c41d20a9,2,0x8ed8016⟩,
⟨3855,0x43a0f105d02c415208a,2,0x7878016⟩,
⟨3048,0xdd504041e40c103c01c00d4060,2,0x5f40016⟩,
⟨3424,0x43a1900c6030417a0b00500244110087,2,0x6b00016⟩,
⟨1274,0x1c00d80438180082019,2,0x27d0016⟩,
⟨942,0x674049623105882a4114010,2,0x1d70016⟩,
⟨3549,0x43a19005d02dc1600a70500274122087,2,0x6ee8016⟩,
⟨3666,0x1e40e806d03601a00c905802a414c087,2,0x7290016⟩,
⟨3221,0x6dfb6420e906482a40e006a,2,0x64a8016⟩,
⟨2474,0x22408003681820ba058026c132040,2,0x4d50016⟩,
⟨1236,0x1c00d8030010403c019,2,0x26a0016⟩,
⟨4915,0x21d07903c41d20c9,2,0x9998016⟩,
⟨265,0x4001c00d80300104032005,2,0x848016⟩,
⟨3856,0x4580f105d02c415208a,2,0x7880016⟩,
⟨2591,0x2000f907903601920b0054829010e044,2,0x50f8016⟩,
⟨2117,0x8003e41d00c105f02f016e0b0054821c080036,2,0x4228016⟩,
⟨5115,0x21d07c83c81e20e9,2,0x9fd8016⟩,
⟨2468,0x19908003041780ba05c0280122040,2,0x4d20016⟩,
⟨4918,0x1b2307c83c81d20c9,2,0x99b0016⟩,
⟨4575,0x1b2307c83c81d20a9,2,0x8ef8016⟩,
⟨3217,0x6c8c1e40e903c01c80e006a,2,0x6488016⟩,
⟨451,0x364612807303900d003801800a4010007,2,0xe18032⟩,
⟨4576,0x1b7ed9183e41d20a9,2,0x8f00016⟩,
⟨5117,0x1b7ed9183e41e20e9,2,0x9fe8016⟩,
⟨3228,0x6c8c1e40e905481e00e406a,2,0x64e0016⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5088,0xd9183c81cc0e4,2,0x9f00016⟩,
⟨5090,0xdbf6c8c1cc0e4,2,0x9f10016⟩,
⟨3266,0x1b7ed9183a4152070,2,0x6610016⟩,
⟨4573,0x1b7ed9183c41d20a9,2,0x8ee8016⟩,
⟨3709,0xcc83c81e20ba0548298114088,2,0x73e8016⟩,
⟨2481,0xfe84001820bc05d02a4140040,2,0x4d88016⟩,
⟨4656,0x11483fc1fa0f207883a01a00b0,2,0x9180016⟩,
⟨3592,0x13308741cc0e405b82a412c087,2,0x7040016⟩,
⟨3180,0x1b2303c81d40d4066,2,0x6360016⟩,
⟨3184,0x36fdb2307883a4192066,2,0x6380016⟩,
⟨3138,0x1b2303901a80cc064,2,0x6210016⟩,
⟨3145,0x6c8c1d20a903c01a80cc064,2,0x6248016⟩,
⟨4551,0x22907903a41920a9,2,0x8e38016⟩,
⟨4553,0x1b2307903a41920a9,2,0x8e48016⟩,
⟨3218,0x6c8c1e40e906481c80e006a,2,0x6490016⟩,
⟨3183,0x1b2307c01ec0ea066,2,0x6378016⟩,
⟨2313,0xd9185e010007903781a00b0038,2,0x4848016⟩,
⟨2025,0x1b7ed9185c010007903881b80a0030,2,0x3f48016⟩,
⟨2024,0xd9185c010007703881b80a0030,2,0x3f40016⟩,
⟨2409,0xdbf6c8c49410103c81d80d403d,2,0x4b48016⟩,
⟨2526,0xd9183f010007903901900b0041,2,0x4ef0016⟩,
⟨3047,0x3901c008603501980c8060,2,0x5f38016⟩,
⟨4580,0x8c02000f907b03d01e40a9,2,0x8f20016⟩,
⟨4734,0x23011284001f20f607903681920b8,2,0x93f0016⟩,
⟨4572,0x23007903c41d20a9,2,0x8ee0016⟩,
⟨4552,0x23007903a41920a9,2,0x8e40016⟩,
⟨2176,0xd9184041e40f10608160070037,2,0x4400016⟩,
⟨2028,0xd9184041c20c103c810406e031,2,0x3f60016⟩,
⟨2175,0xd9184041e20c10350160070037,2,0x43f8016⟩,
⟨2214,0xd9184041820790340160082037,2,0x4530016⟩,
⟨2203,0xd9182000f206a02c0124082037,2,0x44d8016⟩,
⟨2210,0xd9182000f206a0340160082037,2,0x4510016⟩,
⟨1822,0x1b2304001e40e406a02c010406e029,2,0x38f0016⟩,
⟨2207,0xd9183f81000790330160082037,2,0x44f8016⟩,
⟨2254,0xda86c8c0fe07903881a80cc037,2,0x4670016⟩,
⟨2041,0x1b2303f81e40ec07103501a407c031,2,0x3fc8016⟩,
⟨214,0x1bd7d9183981c807f03e81c407803b01c00dc028005,2,0x6b0032⟩,
⟨3488,0x19907903a01c80d806a0324110087,2,0x6d00016⟩,
⟨386,0x6f5b753b7cda76c8443a2090fc04001f20f606c0304092005,2,0xc10016⟩,
⟨4045,0x1c107083681920ba0580280136091,2,0x7e68016⟩,
⟨1824,0x1b2307f02000f2072033010406e029,2,0x3900016⟩,
⟨2318,0xd9182000f207603881a80b0038,2,0x4870032⟩,
⟨1848,0xd9182000f207203501980b0029,2,0x39c0016⟩,
⟨5016,0xf907a83981b40d6,2,0x9cc0016⟩,
⟨3696,0x21d0e403c81e20e106c0324188087,2,0x7380016⟩,
⟨2308,0xd9182000f207103501980b0038,2,0x4820016⟩,
⟨3489,0x1a907903a01c80d806a0324110087,2,0x6d08016⟩,
⟨3864,0x43a1fc07f83f41e80f106e02f015c08a,2,0x78c0016⟩,
⟨3847,0x1b707402e81700b005702a414c08a,2,0x7838016⟩,
⟨3782,0x11806a01e40e805b82c0152088,2,0x7630016⟩,
⟨3865,0x46021d08003c81e20cd06482e816008a,2,0x78c8016⟩,
⟨3867,0x8c043a10007903c41d00d006682e816008a,2,0x78d8016⟩,
⟨3219,0x1b7ed9088c01e40e905481e00e006a,2,0x6498016⟩,
⟨3046,0x6ea81c007203501980c8060,2,0x5f30016⟩,
⟨1114,0x33440d005d02dc1600a004c824410e015,2,0x22d0016⟩,
⟨2359,0x3645ac712504041c207002c80f807803b,2,0x49b8016⟩,
⟨1263,0x6c8c2020e10608104062019,2,0x2778016⟩,
⟨1849,0x6c841e40f007202000f207203801a80b0029,2,0x39c8016⟩,
⟨3534,0x9281820bf05e02dc14009d04c8258122087,2,0x6e70016⟩,
⟨1828,0x358e0fc07c03c010c0800380160070029,2,0x3920016⟩,
⟨2047,0x1b2207b03041780b70500160082031,2,0x3ff8016⟩,
⟨2035,0x1baa07c03c01b40a803c0168074031,2,0x3f98016⟩,
⟨2064,0x1b22ce803d81820bc05b82800b0031,2,0x4080016⟩,
⟨2057,0x33a023007b030417c0bc05b8280082031,2,0x4048016⟩,
⟨3222,0x3755b7d07903c00e006a,2,0x64b0016⟩,
⟨4262,0x8c01f20f607903c41c2099,2,0x8530016⟩,
⟨4754,0x21d0fc04001f20f607a03c81e20b8,2,0x9490016⟩,
⟨5116,0x23007c83c81e20e9,2,0x9fe0016⟩,
⟨3328,0x1baad6388c02000f607a03c4170078,2,0x6800016⟩,
⟨544,0x12583f01f00f006d02000e006a03401680b003800f8064028008,2,0x1100016⟩,
⟨4737,0x11804001f20f607903841920b8,2,0x9408016⟩,
⟨1866,0x6c8f4da0c803c81a80d2029,2,0x3a50016⟩,
⟨678,0x35399d111806a01e40b805b82c0032009,2,0x1530016⟩,
⟨2536,0x6c8c1f80f004001e40b0041,2,0x4f40016⟩,
⟨1823,0xd9183f810007902c010406e029,2,0x38f8016⟩,
⟨2243,0x6c8c1e008003c81a80b0037,2,0x4618016⟩,
⟨2045,0x6c8c2020c103c8160082031,2,0x3fe8016⟩,
⟨2183,0xd9181fc0fa07203880f0076037,2,0x4438016⟩,
⟨4584,0x19d012588c415c0ac,2,0x8f40016⟩,
⟨4723,0xd9187e02000f907903a01b00b7,2,0x9398016⟩,
⟨4746,0xd6487e02000ff07c83a01b00b8,2,0x9450016⟩,
⟨4655,0x36461f008003fc1fa0f207883a01a00b0,2,0x9178016⟩,
⟨1990,0x1a6f07f03c019c08002f014007c030,2,0x3e30016⟩,
⟨113,0x1a6f12581a80920370148050018005,2,0x388016⟩,
⟨1853,0xd3784041e20c103501840b4029,2,0x39e8016⟩,
⟨2262,0xd9183c01c20d904c82000d4037,2,0x46b0016⟩,
⟨2211,0x1b230bc02000f206a0340160082037,2,0x4518032⟩,
⟨627,0x364608003901c40d40580280124060008,2,0x1398016⟩,
⟨2208,0x1b230bc01e40e206a0340160082037,2,0x4500032⟩,
⟨3148,0x1ac707981a80cc064,2,0x6260016⟩,
⟨1275,0x36440e006c0180082019,2,0x27d8016⟩,
⟨4536,0xd9187e02000f9079036016e0a9,2,0x8dc0016⟩,
⟨3781,0x6441e40c905b82c0152088,2,0x7628016⟩,
⟨4559,0x6b243f010007c83601ae0a9,2,0x8e78016⟩,
⟨3857,0x1b50d3787e41920c105d02e015208a,2,0x7888016⟩,
⟨1311,0x3593a6f07482a40b2019,2,0x28f8016⟩,
⟨2496,0x1fd08003c41820bc05d02e0140040,2,0x4e00016⟩,
⟨3321,0x364610007903601920b705802a4110078,2,0x67c8016⟩,
⟨4539,0x7f42000f907303601700a9,2,0x8dd8016⟩,
⟨525,0x1b4dcbb04641e40f004801c80d40610168080018008,2,0x1068016⟩,
⟨2539,0xd3667404ce0e106082840b2041,2,0x4f58016⟩,
⟨2719,0x3755ac707801a80d2049,2,0x54f8016⟩,
⟨4550,0x21d07903a41920a9,2,0x8e30016⟩,
⟨4479,0x11283c81d00e605c02c01520a6,2,0x8bf8016⟩,
⟨4736,0xf884001f20f207303841920b8,2,0x9400016⟩,
⟨3324,0xd9187f42000f40788360170078,2,0x67e0016⟩,
⟨3417,0x4001b00c105f02dc1600a004c8244110087,2,0x6ac8016⟩,
⟨3747,0x6c8c2000f907903a01b00b7050026412c088,2,0x7518016⟩,
⟨3210,0x1a6d07983200e2069,2,0x6450032⟩,
⟨2304,0x1b23d6482000f206a03401680b0038,2,0x4800032⟩,
⟨3149,0xd6481a80cc064,2,0x6268016⟩,
⟨4916,0x23007903c41d20c9,2,0x99a0016⟩,
⟨3178,0x3755ac707482a40f0065,2,0x6350016⟩,
⟨68,0x1a6d06401e40cc03d01680a4010005,2,0x220016⟩,
⟨4574,0x21d07c83c81d20a9,2,0x8ef0016⟩,
⟨1861,0x6c841f007203881a80d2029,2,0x3a28016⟩,
⟨3375,0x9281e40d806482e01600a90500244110086,2,0x6978016⟩,
⟨3482,0x1a6f0e403a01b00d00668324110087,2,0x6cd0016⟩,
⟨2716,0x1a6f03881a80d2049,2,0x54e0016⟩,
⟨2535,0xd9185e010007903881bc0b0041,2,0x4f38016⟩,
⟨2244,0x6c8c1f00f004001a80b0037,2,0x4620016⟩,
⟨3801,0x1ac90e403a01b00d00678334192088,2,0x76c8016⟩,
⟨3466,0xd6486a01d00b805802a4110087,2,0x6c50016⟩,
⟨2604,0xd3781fc0f20770350168092045,2,0x5160016⟩,
⟨3229,0x35921f808003c81b40d805c02a40f006a,2,0x64e8016⟩,
⟨4538,0x1ac90fc04001f20e806d03601700a9,2,0x8dd0016⟩,
⟨3647,0x6b243500c905802a4132087,2,0x71f8016⟩,
⟨3509,0xc883c81920b805802a4114087,2,0x6da8016⟩,
⟨101,0x6c8c2500e607202280e20410148064014005,2,0x328032⟩,
⟨1862,0x364607203881a80d2029,2,0x3a30016⟩,
⟨1864,0x1ac903881a80d2029,2,0x3a40016⟩,
⟨3854,0x4480c105d02c415208a,2,0x7870016⟩,
⟨3370,0xda7ec881f80db0600260120080,2,0x6950016⟩,
⟨5089,0x69bc1cc0e4,2,0x9f08016⟩,
⟨2453,0x19d005482640e2040,2,0x4ca8016⟩,
⟨50,0x1ac707c03cc0e2069,2,0x6458032⟩,
⟨3204,0x3755ac707c01c40d4069,2,0x6420016⟩,
⟨2713,0x364607203881a80d2049,2,0x54c8016⟩,
⟨2721,0x1baa05401c40d2049,2,0x5508016⟩,
⟨2715,0x358e0f803881a80d2049,2,0x54d8016⟩,
⟨2714,0x34da0f803881a80d2049,2,0x54d0016⟩,
⟨2712,0xd9083e01e407203881a80d2049,2,0x54c0016⟩,
⟨1863,0x37540f803881a80d2029,2,0x3a38016⟩,
⟨2473,0x8901fe0da06082f01740b0050026c132040,2,0x4d48016⟩,
⟨2006,0x364608003f81c80e206a034014009a030,2,0x3eb0016⟩,
⟨3211,0x4601a807903a01920c705c02a4110087,2,0x6c90016⟩,
⟨3474,0x10e83d81e40ee074039018c0a6,2,0x8c28016⟩,
⟨3491,0x19907c83d41e40e806c0324110087,2,0x6d18016⟩,
⟨4485,0x19908003e41e40e807083681b00b8,2,0x9430016⟩,
⟨3146,0xd6383e41b40d904c81a80cc064,2,0x6250016⟩,
⟨385,0x1b2303c81c80e206c0350198092005,2,0xc08016⟩,
⟨2001,0xd3785c01000710370140092030,2,0x3e88016⟩,
⟨2000,0x1b230b802000e40710360140092030,2,0x3e80016⟩,
⟨4534,0x6642000f906c02e016e0a9,2,0x8db0016⟩,
⟨3442,0x19906082dc1600a90500264110087,2,0x6b90016⟩,
⟨3418,0x8901b40d005d02c01520a004d8244110087,2,0x6ad0016⟩,
⟨3479,0x1a6f0e403a01b00cd0648318110087,2,0x6cb8016⟩,
⟨3476,0x6c8c4601a807903601a00c905c02a4110087,2,0x6ca0016⟩,
⟨3415,0x199079036019e0c904b0244110087,2,0x6ab8016⟩,
⟨3477,0x33210007c83c81d00d806482e0110087,2,0x6ca8016⟩,
⟨4742,0x23007c83c81d20c9,2,0x99a8016⟩,
⟨3478,0x7e033210007c83c81d00d806482e0110087,2,0x6cb0016⟩,
⟨2261,0xd9183c01b20c904c82000d4037,2,0x46a8016⟩,
⟨3762,0x3755ac7cdd65dc4602280fc07d83300f90648280132088,2,0x7590016⟩,
⟨2482,0x12583f41f20db06082a4140040,2,0x4d90016⟩,
⟨3645,0x10007c83241700b705802a4132087,2,0x71e8016⟩,
⟨3468,0x1a80cc83e41e40b805802a4110087,2,0x6c60016⟩,
⟨4537,0x8c02000f9079036016e0a9,2,0x8dc8016⟩,
⟨3465,0x19908003e41b00b805802a4110087,2,0x6c48016⟩,
⟨2239,0x6c8b58e0f8074832415208003501680b0037,2,0x45f8016⟩,
⟨2668,0x3645a6d11803a4152048,2,0x5360016⟩,
⟨2661,0x1b2011806a01e40b7054822010e048,2,0x5328016⟩,
⟨2670,0xdd56d3c190048,2,0x5370016⟩,
⟨4725,0x21d07c83dc1c80b7,2,0x93a8016⟩,
⟨1791,0x1baa07c83a4192028,2,0x37f8016⟩,
⟨2135,0xd3603cc1600a9050026410e036,2,0x42b8016⟩,
⟨22,0x1baad6383e41d20c9,2,0x99b8016⟩,
⟨4917,0x36a200b,4,0x1940581416f82da⟩,
⟨4919,0x46200b,4,0x1a720b6c0090068⟩,
⟨5128,0x45a00b,4,0x1a700b6c0090068⟩,
⟨5129,0x45200b,4,0x1a6e0b6c0090068⟩,
⟨3251,0x369c06b,5,0xcb32c14581cb010cb2⟩,
⟨5130,0x36fe06b,3,0x335c6570ca4⟩,
⟨5131,0x347c08b,3,0x47ac79a0f35⟩,
⟨5132,0x347c0bb,3,0x47ac90d91fe⟩,
⟨5133,0x36ffaf2,3,0x335c6741424⟩,
⟨5134,0x35e405b,3,0x2d885ba8b8a⟩,
⟨5131,0x347c086,7,0x34e8a0595f12be457d0afd15fd⟩,
⟨5628,0x3751b4f,6,0x64f8cb22c04581cb061617⟩,
⟨3285,0x3751b7b,4,0x19aa50a467595fc⟩,
⟨5628,0x3751b21,6,0x6508cb22c04581cb060cd5⟩,
⟨5638,0x3751b4d,6,0x64f0cb22c04581cb060cd5⟩,
⟨5658,0x6c8033c0e106d82dc13a01e,14,0x81891222176383c88a05c31a9e57ecb0116072c1443b09691100⟩,
⟨5659,0x6eac1c20df04f82000d603e,8,0x12f634a0a879619194a328c8928be5⟩,
⟨4780,0x34de23007f83f41f40e7070836817c0bc,10,0x95f93a2273c4e1495615e72bc25820b0213d9⟩,
⟨5660,0xd484001c20db0680274118060,12,0x21ae30447a415b02a7e5568aab90f121d84b4887f1100⟩,
⟨257,0x34d80c005b810407c03c01d00a4032005,4,0x2022f2096915fb⟩,
⟨206,0x1a6c12585002200900208074032005,41,0xb5619b403382da0228006c26045b7948b289c50f8a1e943a287606442fd010407d21d8010283be00e623d826a83b02bda57c8afa15fb0a9616b42cc84d10b44036000a8a1b05a842d829d04f4⟩,
⟨958,0x1a3e10481d008203f01b805c028005,7,0x10c809407810ece12643d28883⟩,
⟨5661,0x37adb2107e03e0102041,5,0xa031a04348cb0c95fc⟩,
⟨5662,0xd3601c4062029,2,0x4d40756⟩,
⟨925,0x1b22048022c0e2031,10,0x1ce83f80ef857cc4e815f5216c3cec6db0f2d⟩,
⟨5663,0x9984960fa07403841bc0dc0648280132088,14,0x7098ed41d4c34e4ac095372b5c56c46071320187a3cb485b1093⟩,
⟨5664,0x1b7f08003cc1c20a004c8258110078,3,0x3a948510d06⟩,
⟨5665,0x8003e41d00e7070835c13e096,15,0x3e000510f1e1a70352073c103f2a925750ae815d527404e849cd9120⟩,
⟨5666,0x1a6c0cf03841ae091043810005c01d,14,0x7c291110f4038408900dc30b862718af68599255227407ed15fb⟩,
⟨5667,0x6eac3f8100079838413a07c,6,0x95810f222043490a0f941d⟩,
⟨2042,0xfe07102d810407e031,11,0x1fe8b02075f17901d782ad053a25a41ff03d1077c⟩,
⟨5668,0x33a019806c0104042011,14,0x2600c131a7416342bc95f12be457d01e803ba07900f0832e0660⟩,
⟨5669,0x24b0a00104078030017808003e019,4,0xb9417e850d84f4⟩,
⟨5670,0x125850008203e01e00c003e019,4,0xbf4135850d84f4⟩,
⟨5671,0x1af6d3684601e60c8010006402c005,9,0x21b0a080168b038a6f2c045820a1180d8⟩,
⟨5672,0xd3607001780ba05c02dc1600af02000e8038010,6,0x4db038e242e57d049595fb⟩,
⟨5673,0x69b449623107983201700b705902c0152091047021c03e019,33,0xffd10fa305c6de84f009ae198010e16270a08016824400d8002454b0ab38e57283c507c5db8556216c14e89dd0a6f2c10508ca2916192c16581cb011428⟩,
⟨5673,0x1a6e11883cc1e00c805d02e016e0b205802a412208702000e803e010,28,0x136c3f4049989cb096c58a466294212c0e5808b1410b70b3217a8a9e9573216c27406e20f171be236d88b98eba2ab6395c6d313ba⟩,
⟨5674,0x92c1e60ba05b82c01520a004f027010e018,10,0x710953a098c42dc85b13ba2bf04f849fc93ef⟩,
⟨5675,0x3cc1820b805b82c01520a004f8270122087,13,0xe8b1d5640e070e9114272a4ee89d1941e1cae36987078dc3⟩,
⟨5676,0x36a20f306402e81700b705802a414009c048821c080018,26,0x7fc93001ab455f80dd8e211c44326426584b62be8272cb158dc32c5400546d30012216c27409dd13a3195c4f849fc93ef⟩,
⟨5677,0x337424b0508218030010,7,0x1324af883a81a743cb485b15f5⟩,
⟨5678,0x34dc0a104c0244080018,8,0x98c3f407e989cb2be8132c4e815f8⟩,
⟨5678,0x1a6e0508244080018,4,0x13963f187e4162e⟩,
⟨5676,0x69b81cc0e406002dc15209c04c8244080018,25,0xff32c583314a1114211ab44f7c71084b61c44269885b162e139a4ef44e589d01b4a502cb039602138c50304e6107c⟩,
⟨5679,0x6b1c1e607901780a4048008,12,0xd3c096412907530e4c4fbc9fc942128f25864b059428⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5680,0x99849614807d01a00b004900e8034010005,5,0xb1715ac09f403d807e⟩,
⟨5681,0x36479fc07982dc15a0a904e821c080018,14,0x8d406df198a40786d584b60996507492a95f42bf41d588db90ed⟩,
⟨5682,0x35edac712583cc09203800f8064010005,6,0x1b850428a45864b059428⟩,
⟨5683,0x6eaf4800f305e02e816e0b005782a414009904a021c0f2058024810006e011,26,0x6910d2e15a6231c4609602019434a04e30c902bc2486090b879b1dfa3874a0f14231e5a42d84e80012294a53ecb0c87b4⟩,
⟨5683,0xd63e9033a00f305e02e816e0af054825010e07902c0124080037016807c022008,40,0xd5811b01418840152e23404580c4c06ca0d7c02881fe0812305c83b06602c6601d0657053a288a5218a5294fb2c32582ca1404cb2be846a866284b62c6422105db8bc8277400484e81421⟩,
⟨5684,0x19d007983c41900ba05b82bc15209b04c825010e010,20,0x1ff24c006ad157e0376388477e8dc407640ec09dd13a327f23cb400a80122be457d06d591aa⟩,
⟨5685,0x5e82dc1600a904e826c132087,3,0x42f06b88dab⟩,
⟨5683,0xd63e8f81e60b7054827410e079024810006e008,35,0x3ed45418a802c6658d4b1a11aa0eea47ac662901e2c6212d8265963211082a9885b0012284224d44ab90f027c24fe49f795f40af216c45db8bc82bf457f44e813ba⟩,
⟨5685,0x358e0f9079836016e0a904e826410e040,30,0x6b910c81e1c305c4e58c28096c33148f091d12ba854e0a9a15362a643a7480f0e0d1b5614949dd13e127f24fbc79690b621e02740a1091b7⟩,
⟨5686,0x358e0f307083601820b805802740f0040,11,0x574867e89bb21d84b589dd10f013a03cf4a140ce2⟩,
⟨5687,0x6b1c4960f307002600b2049,4,0xa0412f060b8aa6⟩,
⟨5688,0x6b1c1f20f306002e816e0b00548164080019,19,0x36b875f0a6f0a082edc72b8bc8281627184e589cc27744f849fc93ef2c10508c4e80baf⟩,
⟨5689,0x6b1c1e60b705802a413a09803c0164080019,36,0x1cae3c2069d15d52be24a2c5e391cb176e29bc532051a2c6e305cb1b1638272a4ee89d1941d283c5820a1195f827c24fe49f78f2d216c43c04e811b71e7a50a06710baf⟩,
⟨1218,0x358e0f305b82c015209d04c01e00b2040,25,0x4c21d7c12f072b96361a74272caf895f40992132cb1c95f52bf04f849fc93ef1e5a42d84e811b71e7a50a06710baf⟩,
⟨5689,0xd91e9b81820ba05882a4080018,4,0x99657d04d711b1⟩,
⟨5690,0x358e0f9079836016e0b10548274080018,13,0x4cb2c6a57d0a0589cb139858e49f093f927de43c04e81421⟩,
⟨5691,0x358e0f9079830016e0b105482740b2040,50,0x7330cc52baa10548e10040182e29bc43e80550a3414100ae065e07602edc00909a61790502c2c109c6139a272c4e6139527744e8ca0e941e283e4f849fc93ef2c10508c2d890e821e02740a10944528a45864b059428104a1494b1d0baf⟩,
⟨5690,0x1ac707c83cc16e0b105482740b2040,24,0x14de14108e58bb723a22f20ae906fd23623c38b1d963a27744f849fc93ef2c10508c79690b621e027403ab0baf⟩,
⟨1218,0xd6383cc16e0a904e81e00b2040,27,0x3bc074f100423a241a887895d02a6427306a4140b2c6a4078261163a175e507492a93e127f24fbc85b09d0236e3cf4a140ce2⟩,
⟨5685,0x12585801e60e0064021810007f03881840b001c,19,0x188c2f2865b0a8029e8af88a6f1a74353cb0414232bf04f849fc93ef0a743cb485b0c28⟩,
⟨5690,0xcdd65dc496160070026010007f03081600a001c,6,0x31185e50cb6150029d10b6⟩,
⟨5691,0x35edac7079838010007d02c014008e020,10,0x7da8b7614a0188831194d52c32582ca140c17⟩,
⟨5692,0x1af6d63892c1e609803e81840be058024811c04201c,20,0x89005c806c0fb5095429402a8853a2c32582ca1400132be2196cafc13e127f24fbc79690b6⟩,
⟨5692,0x358e24b07983a41c00a904001f40f007102c012404201c,35,0x19d00b9812d189229147da8b76166658f00bd00132be2196c61415f827c24fe49f78f2d216c529454c8ce2195c50845db85650a7429e860b94d52c32582ca1413ba⟩,
⟨5686,0x1ac707983601820b705802a413a0780388124080021,39,0x57484dd92d325ba3490b1e0ec01b4c395c6128d3a1a5057c41d809b40cb60f4c33013ba283a5078afc13e127f24fbc79690b60b6243c04e8160b1e7a50a067104c21850305cb1b11bc⟩,
⟨5693,0x1fa0f907983601820b805802a413a040,12,0x137642f8ae911bb25a64ee89fc941e216c43c04e812dd⟩,
⟨5693,0x7e83e41e60e006403041700b00548274130040,14,0x85f09bb2bba5674ace10622c7a4b749ca93ba274642d887809d0⟩,
⟨5694,0x358e0f306002a40e206102c012408001c,30,0xb90fb504fe088c06c0289176e004825b05791790502c4e589cc27740b7c9f093f927de2740a2914a52c32582ca140a9919c432b8a108a7a⟩,
⟨5695,0x36460fd07c83cc1e00e006403041700a904e82600f0040,12,0x20c433e8ace91a71e1c58f49ca93a31e5a42d887809d0⟩,
⟨5691,0xd7b6b1c1e60e004f02000fa06802c0140092020,17,0x11ec0bc205e87da963b16ec188831193e127f24fbca5294d52c32582ca140c17⟩,
⟨5686,0x358e0f307002dc15209d03c01c4092040,51,0x556c76115a01b4c395c8310d3a2c6c57c41cc83b00cb60f4cb1e163b176e15946120d242c7e58f853d0a99185033409ca93ba274632b8afc13e127f24fbc29d0f2d216c16c487409d028425354b0c960b0eac46dc79e942819c413085530c17⟩,
⟨5691,0x1f20f307883a01820ba05c02c0140040,7,0x57484dd929125b44ee8a0e941e⟩,
⟨5692,0xd9183e41e60f106402dc1600a904e8184080021,23,0x3c50b1a0e21203c58c41eb93d109ca502cafe89cb139858ec9f093f927de3cb485b10f013a046dc8f08660⟩,
⟨5692,0x6c8c1f20f3078832016e0a904e8184080021,9,0x3d7026c0334b1e13e127f24fbc87809d0⟩,
⟨5694,0x37560f907983c41c00b7054822810207d03081600a0020,20,0x1a9c57887338d3917ca5740aea86211a504a445e98c2d1a5c5074a0f141f29aa58648db91e1⟩,
⟨5695,0x35edac707c83cc1e20c805c02a413a06102f8150080020,25,0x106a099658ecb1380cd139657ec8f605c30b8212902f08fb52bf04f849fc93ef21d043c04e814522c32582ca1411e1⟩,
⟨5694,0xd6383cc1e20e006402dc15209d03e81e00a0040,23,0x2edcb1f8b760c44188c2b2963e277414e879690b613a05354b0c960b236e1308b1e0c171e7a50a06711421⟩,
⟨5695,0x2300f907983c41d00c105c02c013a05802000dc040010,18,0x9811c075e0ec07e803b12c7657ccafa95f827c24fe49f78f2d216c43a087809d0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5695,0x11807c83cc1e20b705482740c20580288124080020,38,0xa958f402c5c55686e30f6001e237bc58a0ad31cae00481d81602281616084e309cc2c7e21f409b0a7614f6102453a0b4e283e508c9f093f927de3cb485b05b121e027408db91e1⟩,
⟨5694,0x6b1c1e60f107002dc15209d03c0124080020,31,0x58f44d50f0f1cce34e4ae915d02baa4a44a0c8d242c7c58fc60b93ba283a507879690b621e02740a2916192c1646dc26111e11e7a50a06710aa6⟩,
⟨5695,0x7c83cc1e20e105d02dc152040,19,0x43204dd8f0f1cce34e4a9e95d22ba0575494893d427745074a0f0f2d216c27408db91e1⟩,
⟨5691,0x7c83cc1e20c105b82a413a040,22,0x90b8f17138a459cab990092baa4084948963b25b443c48d9141d283c495479690b621e027408db91e1⟩,
⟨5696,0x1babd36e7432ec0f907983c41c00c005d02dc1600a904f022810e078030816009001f,62,0x9188f771e822b4c90e8ecf07602b948830e131b8e4c8847b062710be21a443e821b0910179407500d82a5655a0ab10d281a48132c9e8955a2aac5724ac2141a283234b85308ec21e103c2475f13ba283c507c92a82df27c24fe49f7945229aa58648db91e12be858080090e571b5c29bcb041423⟩,
⟨5697,0xd1f03c41620a9,3,0x47ac8d511a8⟩,
⟨5692,0xd6383cc1e20b705482740f0040,29,0x163c2c7c2a98b2016410af2502c2c109c613962730b1d8c172c7e4f849fc93ef1e5a42d82d890e821e02740a10960b1e7a50a067104c2⟩,
⟨5671,0xdebebdb4da24b07981c40d00580248080032005,22,0x7da8172094409fc0bd0a7e10fa589c078941f1e5a42d8a2914a52c0e5808553028905be4f849fc93ef⟩,
⟨5694,0x6bdb58e14807981a00b0050024805c010005,5,0xfb502e4128813f817a⟩,
⟨5696,0x1ac7ce8092c2900f3058029812208804381c40d00580248084032017,26,0x7da810a0914295843e81b014fc2d38b1f0dc30b861230254141f0a742edc5e413ba002a004814482df27c24fe49f78660⟩,
⟨5696,0x3647a6dce8092c1e60b005482981300870388160092019,35,0x290858b8c4c15ac05cc0b8827f02f429f843e84f001be59006d3065e2c4e0a2454c8ce2283e32b816f93e127f24fbca2914a52c3258500090bb717904ee8b039602⟩,
⟨5698,0x3757a9bce8092c39c1b608083cc1c00c905c02dc14c0870388160032016,44,0x25902c3c7f88d280bbe179c2f28be50b86188c7098dc71c1e2d0c1d8085f10d221f447b04f0043610689d1941e283e495416f93e127f24fbca2914d52c3257c8afa0bb717904ee806c00121a5c139460b9607⟩,
⟨5688,0x1b2307c83cc1800b705802a40e2040,51,0x3ed407480f30af221a424404a82c84139460b956226565558acb0ec01d843c207848dae239629bcb201638283c4954b0414231e5a42d88db94522c32585025b09950024395ca058bb71790272c4e813ba2c0e58084e3140c13984f849fc93ef⟩,
⟨5699,0x67404cc24b08803e81200710180080010005,5,0x40082a0ec0af915f4⟩,
⟨111,0xd9183e41e60c005b82a40e2040,49,0x68305e001bc5b78fb500e601082bc81f909e0024843e964311ec0ec032f09a6104a58e0b03960201b02edcaf90012138c265425b0bc82be8502ca0609cd139627309dd141f05be4f849fc93ef1e5a42d84e8144528a4517cb0c9614⟩,
⟨5688,0x674049611808803cc1820b705882a40e2019,29,0x15c1c9821f4ab216431e1c0ef0954941e283e495441280131cae34e8af88f2d216c149447b03b023d246a48d38fdf05be4f849fc93ef⟩,
⟨5700,0x6bdb4da11807c83cc17c0b705482981140370100064010005,25,0x15d0238440e05378c170950141028d003603f213c09ca93ba27465074a0f160828460b7c9f093f927de46dcb039602⟩,
⟨5688,0x92c23011007c83cc1820b705882a40e2019,38,0x58b8ad6063201d4042020e082a21f4b220bb7133249905e2895323ca58e047b13ba283e57e016f882507603f7caf691eb0026395c69d15f123d246a49f093f927de469c79690b6⟩,
⟨5688,0xd9183e41e60b705882a40e2040,32,0x1d4a41cc85112d6182e38346d58c28098e58e4b1c16072c0434e8af695f123d647a48d491a72bf04f849fc93ef1e5a42d84e8144528a45864b0a006f⟩,
⟨5700,0x358e24b07983041760b705802a40e2018,16,0x1c3a41cc69d0c172be230a093212a8098e5078afc13e127f24fbc79690b6⟩,
⟨5701,0xf907983841820ba054826c132087,8,0x1ade41cc8510dab27745074a0f12d6⟩,
⟨5702,0x37af9d1cbb087436c1a80c803e41e60e106c83041740b705802a414009b04401f40e203a,30,0x6a7136f26be36f46b383b0017a3e246e60774126647946c3141e283e49548db8cd00026395c69d15f11e5a57f849a93e127f24fbcadf15e2⟩,
⟨5702,0x6c8f2ec0f307082dc1520a003c01c4080018,61,0x273199c10281fa926a076040dc6d30daa056a5918693152b2c4655c8ab709b1136e43c45d784c619fc3930ae915582ac826ec67113ba283c495465711b72c3258505378f0925ac395cb041423095a591469d15f11e5a5910b0396022bf612d8b1c006f1a0614e885b09d02bf04f849fc93ef⟩,
⟨5702,0x3647976079838416e0a903c01c4080018,22,0x263110f21d85918b2295f827c24fe49f796442c0e5808afd84b62c7001bc6818d3a2be23cb485b09d0⟩,
⟨5703,0x6eac4960f907983c01820b705802a413809804381840a00300100060022005,27,0x3618aac91ee25ba0ad4ab295631a48081c72602f4013c01cc26300dc0968507892a95f52bf04f849fc93ef288a517cb0c8e57⟩,
⟨5704,0x364797607982dc1520a103c01c4080018,46,0x69706231e120d8c53784aa2c6c13082d89647010810481fa83b02c5c1980b04142319a05114a6a96192c2801bcb1c0d030026395c69d15f11e5a12b46140c172c8c581cb0115fb096c14e885b09d02bf04f849fc93ef⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5686,0x364797607982dc15209d03c01c4080018,70,0x54041207ea0ec06ec934a1e983d9480291670f3a24cc90b89b62ae254aca9c15592ab4555caab15bd25ba3b087840f091b5c472c53784aa21e258d82d893ba283a4954b041423236e3340a2296192c2857e80098e571a7457c47968935095a30a060b96460a7442d8afc16442c0e5808afd84b62c7001bc68189d027c24fe49f79648⟩,
⟨5686,0x1b23cbb03cc16e0a903c01c4080018,34,0xb2383d308240fd41d8162b098c58d8b2404ad1850305cb230d3a002657c4afc13e127f24fbc29d0f2d216c27408db8cd02c2801bcb1c0d032c0e5808afd84b6⟩,
⟨5686,0xd9183cc16e0a903c01c4080018,26,0x69b09bb2286591496b0c1718501324b1b16442c0e5808afd84b6277457d4afc13e127f24fbc79690b613a001bcb1c0d03⟩,
⟨5700,0x3e41e60e106082c010c040,15,0x26ec8a192d6277434d895415f11a743cb485b15f827c24fe49f789d0⟩,
⟨5702,0x19490e0066832016008e04041e60e006082e016e0b005002700fa0710308160080019,32,0x75e3d088f28412067047fc311062805e026d82d705a3089644502c590b7277457ccafa90b6255057d0af9065b13a01494afc13e127f24fbcaf88d2e⟩,
⟨1310,0xdd583e41e60c105b82c01520a004301c4080019,51,0x3b941d78ec70824472c4db163a2c6a43c42d896461a4834a096e92de1a5c26ec9dd15f32bea46dca2f94d52c32149469b15272aac55b8a9d8d37255057e09f093f927de57d0af915f11a743cb460b96072c041478b2215d01a9042d84e80d4f⟩,
⟨5685,0x1ac0a104d826012e086,5,0x104c1a8854b869a8f2d⟩,
⟨5690,0x8701e60c105c02b4152094,5,0x100423fe459ca0e9255⟩,
⟨1310,0x6eac1f20f306082dc1600a904301c4080019,30,0x81b918d12664794b1d1635202c1478afa0955255057c8af895661a7434e06a413952746507892a95f827c24fe49f78f2d216c27408db8525⟩,
⟨4118,0x19770db04601e60c105f02e016e0a604c021c0b0020,10,0x8e085f1c98507892a95f827c24fe49f78012⟩,
⟨5702,0x6a01f20c905802a414c087,3,0x3b086d711cb⟩,
⟨5671,0x6f5f5eda6d12583cc19007102c0080032005,5,0x1627191429bcb041423⟩,
⟨4118,0x1bd7cbb892c1f20f306082dc1600a9050821c0e2019,32,0x2ac44058aab11412c8c3c24b13851a182e581cb0115fb176e57d08a18bc72be44e549dd13a32bf04f849fc93ef1e5a42d88db94520a4a004872b8660⟩,
⟨5703,0x8c03e41e60c906082dc1600a9050822810e019,23,0x106827804a810be40e0ab11556175e4504b230ebe1e1236b89ca93ba2746507892a91b71cae03600090660⟩,
⟨5704,0x8742300f305f02e016e0a60438160040019,13,0x41a09e012a042f9038272a4ee89d1941e24aa03600091562⟩,
⟨5705,0x1e60d806402dc0f0048,4,0x14c829bcb041423⟩,
⟨5706,0x33a024b07983041520a605081800b2019,3,0x14388a20bc8⟩,
⟨1218,0x3cc1900c105b82a414c0a103c0164080019,19,0x2f0c8878bb70a08130860b96072c0457ecb2505022c922ebc9dd15f827c24fe49f789d0⟩,
⟨5671,0x3647a6d12583cc1900c105802a414c0a104381c40b0019,34,0x3803f500fe0e2c53f055b0aac16b443e8bb72c8003c4b138c8a14de4ee8a0f9608284657e09f093f927de14e879690b6288a5148a5296192c2814940090660⟩,
⟨1218,0xd9183cc16e0a905081e00e2040,35,0x21f4278164311ec030c20103b01fb057b4afd96270984591c80b0660283e0b7c9f093f927de3cb485b09d0288a5148b0c85250024395c28f16362c7001bc6819614⟩,
⟨4118,0x34d826612584401e60710100064022005,11,0x590c47b04020830507c16f93e127f24fbcafd95ed⟩,
⟨5671,0xd9189981e60e006402e816e0a904881e00e205802000c0040008,35,0x9ccb248b4e1a5c41886ad09bb2b3655907040e090950086c9ca8ce227744e8c9f793f9195c42d84e814522c32149406c00120984369828f16362c7001bc6819614⟩,
⟨5673,0xce808c41e60f0064030416e0b0054821c080010,17,0x5c31c9858a4ab3941e24aa4f849fc93ef236e395c954895613a00ec0af915f4⟩,
⟨5671,0xd91e9b04cc0f306402dc1520780388160080020,57,0xbb105ee2d7c0b90823094401fc13f9627043605e853f02891532592483115a02c520ea44d00da6076040589ca8ce227744e8ca0f141f195c0b7c9f093f927de3340a229452294a58642928e5701b0004828f163800de340cb0a1636098457b49548bc813a057c8afa15fb⟩,
⟨5671,0x6c8f4d80f306402dc1520780388160080020,25,0x162b21d00ec02e180c301d413c043e962713a046dca2916190a4a004828f16362c7001bc6819614098457c8afa15fb⟩,
⟨5675,0x4960f306082dc1600a9050027c122087,3,0x58ac87411b7⟩,
⟨5703,0x6c8f4d80f306402dc1520780388160080038,60,0xeea0c0c6f88aec2ab02b4cb1189bb07584b588310a6414e2016c144823206604e549dd13a328460b7c9f093f927de5148b0c80d800244aa4afe95a02bc226806d315ed1cae208c878858d0b32170cb15865e0a4a57d0a0f16290778589c4e8051e2c6c5850b1c0cd0098457ec0378d03⟩,
⟨672,0x3647a6c079832016e0a903c01c40b0040,47,0x9cc53f0cce2c9226d0b1e9062075221f427802a02c8e208c878858d0b32170cb1589a02b403698b14865e0778589c9ca8ce227465074a0f141f195c46dc66805251cae1478b1b163800de340cb0a04c22bda2740afa15fb⟩,
⟨672,0x1b23d3603cc16e0a903c01c40b0040,67,0x86c47b065e0760358c9a50f4c1eca1b7c8b38f14242e26d824410f10b8642dc72615712a705588aac15592aae5558ade92dd134059187840f091b5c472c15015f22bfa4aa4afa15ed2bf64ee8a0e941e24aa0b7c9f093f927de3cb485b09d00eac46dc66814522c32149472b80d800241478b1c006f1a065850b1b04c2⟩,
⟨5671,0x3647a6dce8092c1f20f306082dc1600a904381c40b0019,25,0x4880b86590872615622aac565896b16461e103c248e58a6f2c80507892a960828463cb485b11b72c28149472b9602⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5693,0xdd5eb1c49610107c83cc18207102c007c032014,15,0x2d0c43e86230838179426b8d28182e4b7896b0d2e283e5148a6a9619⟩,
⟨5693,0x3757a6d12583e41e60c105802a414c07102c007c032005,33,0xa42162e313056b017302e209fc1418a7e10fa13c01108289191429bc784963d283e32b8b04142305be4f849fc93ef1e5a42d8a2914a52c320360b039602⟩,
⟨5698,0x6b1c4cc24b0a403cc0e206802c0124010005,11,0x290858b8c4c15ac05cc0b8827f050629f8a0f8cae⟩,
⟨5703,0x1babd6384001f20f306082e016e0b005302800ec06802c014009204001f005c010005,30,0x93510371a5055904bc09bb14a815a42b38bc518982edc0b9963e04fe0a0c9dd141e24aa32b8afc13e127f24fbc29d09d0294a543cb0c84a8⟩,
⟨5707,0x4001e60c105f02e016e0b0053028012c040,6,0xab7103813784e549dd13a3⟩,
⟨5703,0xdd5eb1f3a210007c83cc1820b705802a414009804381c40d0058024810002e008,29,0x3b01be2556024f91e51376445090b90cb2c961028b2393ba2bf04f849fc93ef216c46dc72b887d09501284253964200245294b0c89d0⟩,
⟨5698,0x6eaf4db9d107c83cc1900c105b82c01520a00388160080019,34,0x5db963e0aca29e860b92d61a5c591c10e04f010fa59081448c8a14de4ee8b04142305be4f849fc93ef0a742740a2914a529aa586429280d800241478b039602⟩,
⟨672,0xd9183cc16e0a903c01c40b0040,72,0x10d212a00fc821b11ec19641d80dd926943d307b2900522ce3c5090b89b621e257c885b85c122563930ab8952b2a70558860b95582ab25568aab95562b7a4b7496b16461e103c248e596422c7a589cb03960205404ee8a0e941e24aa57e016f93e127f24fbc79690b613a046dc66814522c32149472b80d800241478b1c006f1a065850b1b04c2⟩,
⟨5671,0x7c83cc1b00c905802a414c087,2,0x75f0dae⟩,
⟨5693,0x12583cc1c00a90530164092019,8,0x2bf658085e416070a1c58dc2928502⟩,
⟨111,0x6c8c1e60b705481e00e2040,23,0x44ac4dd95732ba4575467f12d62c7a5924b138baf0540130872b851e2c6c58e00378d032c284ee84e811b7⟩,
⟨672,0x1af40798164092019,5,0xb5f09f813f49ca93a3⟩,
⟨1218,0x69b02000f907983601900b705481c4092040,30,0xa2280411f6210281de0402083026ecb1495d22baa4a389dd11b719a000506a795ed0dfa1d584e312a913a00a2425b15fb05be4f849fc93ef⟩,
⟨1310,0x1a6c12583cc1820a10388184092020,12,0x2341008a2283b02c323f608a780142bda57c8afa15fb⟩,
⟨2491,0x34d824b07982c01200710308160092019,23,0x13700fc9619289c511408c811a08040ec06570f2d216c0050af695f22be80a2416f93e127f24fbc27295fb⟩,
⟨1310,0x36440f907983601900b705481c40ae040,41,0x4f044632402e18df52c5626ec28f0a7a09ca306096b04c219c45074a0f0cae1a9e57b406c00140dfa1d584e312a905120b7c9f093f927de0a805388bb6179027409dd04b62bf65808b039421⟩,
⟨2491,0x6b181f20f306c832016e0a904881c40b0040,49,0x232009e29d42780c9015aa21f476083ac07524b5883115a00b862680b14962b1b4c3f6020c139519c44e8ca0f8cae19a057b4afa0bc8132a036000a0e571a9e1bf43ab09c6255227401448a71096c57ecb01160705be4f849fc93ef⟩,
⟨5686,0x34d824b07982c01300900388160092019,23,0x7e426e144e2c325104a2280410814100832f03b01e5a42d800a15ed2be457d0afd828905be4f849fc93ef⟩,
⟨1218,0xd9103e41e60c805b82a40e2040,50,0x26e161903f25294027827f14f413940b90c1816be4b58648051e09843b004dd8da62c6c0a801448a71272a33889d18cae05be4f849fc93ef1e5a42d800a15ed096c265472b8d4f0dfa1d584e312a9176c2f20afd96022c0e50844e813ba⟩,
⟨1310,0x69b04481ec0e006683200fc07983c01920b70548274122040,24,0x1e9a3d7c8b38f14269458a06ec8fd808304ee89f78f2d216c46dc6a789560dfa1d582d890f1138c4aa4afd89d0⟩,
⟨1218,0x6c881f20f305b82a40e2040,63,0x5138a20821b0060104847b04020760147824405c3216e393027295712a5654e0ab10c18175e5560aac955a2aac56f496e8a6d2c4e59187840f0923962a9826113ba283c495416f93e127f24fbc79690b6236e3340af6895601b0005025b0e571a9e57c8afa06fd0eac271895495fb13a05808b039421⟩,
⟨1310,0x34d824b08c04401e609804801c40b0019,16,0x10fa07e480b08f60cbc0ec016f93e127f24fbc79690b6002857c8afa15fb⟩,
⟨2491,0x3cc1920b705481e00e2040,48,0x2ab035506ad0dbe263a306027280ea10fa4d309b00d641ac6170c4d0162b1fb014785d78a641b5c2a989dd141f216c46dc00a15ed096c265472b8d4f0dfa1d584e312a92bf62740b01160728425114a2916191a0413080379425⟩,
⟨111,0x1e60b705481e00e2040,56,0x43613942540c181c100ea4aab087d1d8413c098b02212b6e170c4d016292c5636987ec04182c6c0a801448a7113765148b0c8d0209842ed837e89c61cae03604ca84b617904aa4af68d4f002857ecb011607284201bc66813ba283e509416f93e127f24fbc4e80756⟩,
⟨1218,0x6c882c011807983801900c105d02e016e0b005302800b0040010007c032014,25,0xd2e136a188cab2048e0910086c53d828914e2581c60c142127745078a0f925505be4f849fc93ef0a74274043e841c⟩,
⟨2453,0xd9183cc1820b705482740f0040,4,0x2c763314681806f⟩,
⟨1218,0x1b22d36674032011807982e016e0b00530244110058020008003e019,26,0x9b0134c1ac8358c26114d52c320ea426e087d0838507c69d04182bda3f604e312a901b0004caf895f22be83cb485b09d0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2491,0x69b33a011807982dc15209103c0160080019,46,0x6f8a7109e03f3443e899e07522fac60c048c09ca13089dd141f0a7446dc0378013083026806d315ed1cae581ca1089950b1a16642e1962b1fb034e8af895f21e5a42d84d3093512ac4f849fc93ef2be8271895489d0⟩,
⟨5672,0xdd503cc1820b705482740f0040,8,0x2c7632606821618195c5854a13806f⟩,
⟨2491,0x1a6cce803cc16e0a904881e0080019,32,0x14c60a805d789bb1cae2ed84ca8bc827745148b0c96280b1a16642e1962b1fb034e8af895f21e5a42d84d3093512ac4f849fc93ef2be8271895489d0⟩,
⟨2491,0xd3667401e60b705482440f0040,25,0xd721ba4132c4dd858d0b32170cb158fd8138c269849a895625524f849fc93ef1b4c34e8af895f22be83cb485b09d0⟩,
⟨2491,0x67401e60b705482440f0040,49,0x13001fe63fe46ad10c4036240e06e18e0f0b8655e82cc95582aac16346f7963c23c2331479e94212c0e58084dd8da6134c4e5467113ba274650a08db806f126a255895493e127f24fbc00a80131cae34e8af895f22be83cb485b09d0⟩,
⟨5673,0x6b1f3a00f305b82a40f0040,39,0x393073395672baa4a44a0c85c31a4816640c5858d182e517cb1e163f23c258646628f3d2c165084671141d283c4954a1411b700de4aa40098e571a7457c4af915f41e5a42d84e809bb⟩,
⟨5688,0x7e01f20f307883041700a9,5,0x129125b44784a0e941e⟩,
⟨5691,0x36e0f907983a01820b805802a414c087,17,0x106225ac36ac9488ec223044e549d1941d283c567cab315d02ac45918aac9565⟩,
⟨5692,0xdd5e9b334410107c83cc18209c04801e00e0005,6,0x692018b25ba2faca2f9619⟩,
⟨5692,0x34d99d011207e03b01c00d403e41e60be05c02a414c09c04801e00e0040,27,0x41888a2128e135426f0b1e1618193058e0b23139527744e8ca138cae002634e8af895f22be83cb485b06fd0eac271895489d0⟩,
⟨5693,0xdd5ec8b3a01c008003cc1820be05c02c0120040,12,0x183006308a209c51378004caf895f22be83cb485b09d0⟩,
⟨5692,0x67401e60b705482700f0040,47,0x34900c592db17d658f4a2f961919283408681963c2ba055b8acf95592ac85588ab31565222839302e185990b1a507892a9425195c46dc03780131cae34e8af895f22be83cb485b09bb0dfa1d584e316022c0e58a495489d0⟩,
⟨5693,0x35e8160079838010006102f0124040011,7,0x2d7c5410a090c4610249ca93a3⟩,
⟨5695,0x6eaf5e9a9ace8092c2020f8079830416e0a904e81e00e0011,40,0x26904198a9b15a02ab43c207340c951b5c2990538963d0bca34a01eb92dc17d64b5469713952746395c69d15f12be457d079690b60dfa58083ab12a90af216c4a6a9619192832b8a128d06⟩,
⟨5698,0x19d007c03cc1c00c905b82a40f0040,38,0x83315a0133629907840c951b5c2a989ca93a3284a32b872b8d3a2be23cb485b06fd0eac3418b1f8bb6132a2f209dd16282c782718b0112a92c0e58a41d809bb2be457d003789d0⟩,
⟨5703,0x3757af4d6367402000f305e02dc15209e04c024010e061024808003e005,29,0xd222bb811207040ad502e412a00458b5f043621f415e8223054003600ae04cb272a4e8ca291619050c0ec0af915f405be4f849fc93ef⟩,
⟨5698,0xce803e01e60b705481e00c2040,39,0x20884d69647015229c4b2103d7187a50784ab00131a7457c479690b621d043c42bc85b1288a5864b1f8bb6132a2f209dd16282c782718b0112a92c0e58a41d809bb2be457d003789d0⟩,
⟨5695,0x67401f00f305b82a40f0040,56,0x436122015008f601b029c432f04cb1cd03884aac1564136a451060c16422c7e3250a0f1255284a32b816f93e127f24fbc8db806f0026395c69d15f11e5a42d81d809bb2be457d037e87560af216c45db099517904ee8a2916192c5058f04e316022c0e58a495489d0⟩,
⟨5698,0x6bd33a011808003e41e60e106082dc1600a9048012408001f,30,0x10d848805400360ab2065e099626d4b2291442774507892a91b72552004c72b8d3a2be23cb485b09d0050c0ec0af915f405be4f849fc93ef⟩,
⟨5698,0x3757b22d6367402000f907982f016e0a904f024008001f,33,0x822135a591c05483d7183059085388f09283c25580098e571a7457c479690b6076057c8afa06fd0eac2718b01160725522ed85e409d027745114a291619⟩,
⟨2491,0x33a00f305b82a40f0040,46,0x209887d0c4605705d78a6714c858f42f28d2807ae4b785f592d61a5c5908b1f94d528a458645db05792c50265487890e80b6258f04e316022c0e58a41d809bb002657c4af90bc8255257d09dd141f1e5a42d84e8006f⟩,
⟨111,0xf305b82a40f0040,34,0x72610b71cae1c5469c95732a7a559caea91b22c704b684ca8cc51e7a5084b039602139657ec4dd806f19c44ee8a0f125528504f849fc93ef1e5a42d84e811b7⟩,
⟨2453,0x33a210007983c416e0a904f827010e040,61,0x163010fa0ad464802e70968232475d0e5101f02a4061612b522e629bc60b8e4d01b8444c734110f218a41bc330156e2aac592c81c0e0f1cae00489ca93ba2746507ca149608284657d4afc11b700de5148a5296192c16581cb0115fb2850445037e056d0a7442d84e809cb27c24fe49f78756⟩,
⟨2491,0x33a210007982e016e0b004f82180f2040,45,0x1f911ec145c1d7886e0b7413247e996350cc04320af889aa136a54ecab30d3a1a6c34dc69c13ba27460b7caf995f52bf03cb4a1014522c32582cb0396022bf650a02f5056d0a7442d84e8111413964f849fc93ef⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2453,0xce884001e60b7054827c138040,31,0x3bcc98b0eba1ca245cc88995b22adc555881c09951c1e395c4dd86fc222815b49ca93ba274614e885b09d00eac46dc685006f13964f849fc93ef⟩,
⟨2491,0x8003cc1820be05c02dc1600a604f027012c040,14,0x85b95390e2a558cab7103720704e549dd13a3283c495485b09d0⟩,
⟨3661,0xce883cc1820bf05b82c015209e04e026c10e03a,19,0x38ec80b9558200854e0a9d11ff22ce42dc49990cb272a4ee8a0e925527c24fe49f791b7⟩,
⟨5672,0x33610006082f81700b00548298110040,7,0x45cc4e28eba2ae45560a9e153a⟩,
⟨5673,0x35edac711084001e60f005e02b00f2019,17,0x50a1f6a243047f0cc919e034908f70032198a3428a1094fb2c32582ca1404f5⟩,
⟨2491,0xce884001e60b705802a4138040,49,0xdf0a0829bc73416292ab055bcab80715219442dcb1404f51d5613187068daa095026ec7269608284646dc03789cb28a45864b0596072c0457eca140951176e2f0c9dd00131cae34e8af890dc132a57e09f093f927de3cb485b09d0⟩,
⟨3661,0x6b1c4961c108003cc1e00be05e02e016e0ac0530278138079,20,0x98c3834b1490382ade55b89ca93a3176e2f0c9dd0d3a2be24370afc13e127f24fbc79690b6⟩,
⟨5672,0x1ac712583cc13c09c04c01e4040011,26,0x7da850a045008a447b04f5098c037016f95f528a45864b059428176e2f0c9dd00132be24370afc13e127f24fbc79690b6⟩,
⟨2453,0x67442000f305b82a4138040,36,0x182e41cc61416280cc0270472690ca076024cc66291b11fbe469c8d909bb1cae34e8af8895121b82654afc0f2d216c27408db806f13964f849fc93ef2842581cb0115fb⟩,
⟨2491,0x10006d030416e0b00548274132040,8,0x1c4234d883509aa1e5a42d887809d0⟩,
⟨3661,0x33a222108003cc1e00bc05601e40d0037017006c022005,24,0x12c0157c49d8c520ebe233c05e8cc919e034908f70cc527c24fe49f7942129f65420b0c960b2c0e5808afd9428⟩,
⟨2493,0x19d108003cc16e0ac0548280080011,54,0x68408d31a4826f469413fe243239346480ec21f1836a86e608442c96485c3da11e5283a5078a0f92550a7401bcb0596072c0457eca1415642ab055bcab880121cae34d84da93ba1e5a42d8af1156e136e46dc37e10f013a01d58878899513964f849fc93ef⟩,
⟨3661,0x375622510e87f02000f306082dc1600ad0548274136079,35,0x342069408d31a4249a8958131610d240e08110c901b5c36a8803117c1b0c459c9ca93ba27464fbc9fc941d283c507c92a91b71a1443c4ab215582b68395c69b0f2d⟩,
⟨5672,0x358f97712583cc13c09803c80dc040005,18,0x7da850a083c03605db811c09922f1c9dd15f52bf04f849fc93ef28a45864b059428⟩,
⟨5680,0x6eaf64623011087f83d01de0c804001e60ef07482f81780b005602a414009e04e826c12208e044021c0f2037,19,0x33384698cc5221047b47b513781ff63a407418dbd272a4ee89d193ef27f2507c6850c90⟩,
⟨2491,0x67442000f305b82a4140040,78,0x28188c71a5029bcb1192191cd0305cb1484d7176e58a02a004c9178e0ec0b180ec21f1836a86e608442c96485c4de91e51c9a54acaf115a71cae0048ab995712ae455bcab70d362b685560ab209b1136e26d4a0f141f24aa5820a1195f52bf014e879690b6236e01bca1094fb2c32582cb0396022bf650a02d890e821e226ec37e10f013a01d584ca89cb27c24fe49f793ba⟩,
⟨2493,0x19d108003cc1820bf05d02dc1520a104e826c10e079,38,0x4698869192036a88be0d86217c555caf09562200a4024b1d116718564794694121724d45074a0f1255236e582ca1410f10df84f849fc93ef0eac408460b90ec2c0e5808afd8e57⟩,
⟨2493,0x67442000f305b82a410e040,52,0x11ae246c6160c901a50221085f0ec21b54442042f95dd2ab040e0af115a72ac455bcab8156e138a26f472b939527744e8ca0f141f24aa50a485b11b700de582ca1410e821e21bf087809d00eac305c87609bb132a272c9f093f927de581cb0115fb⟩,
⟨2453,0x33a210007982dc152040,23,0x485c4e28f162c7455b869c0d48137a40844dd86fc21e243c04ca89cb27c24fe49f78f2d216c27403ab11b7⟩,
⟨2491,0x6ea81e60a1,5,0x16022c0e453cb059428⟩,
⟨2493,0xce8092c1e60c10548298142079,23,0x145cb25003911ec13d41d804cb1fb041d016f93e127f24fbc00995f12be457d079690b60cc05148b0c89bb⟩,
⟨4476,0x6bdb58f9a208c03cc0f20380100064010005,5,0xfb50a1401080218525⟩,
⟨5672,0x33a024b08003cc1700b705302840c205802a8110032017,20,0x2bba558c85f04881a4816342bc844801d2507892a96191376036000995f12be457d079690b6⟩,
⟨5672,0x8003cc16e0a90508100070019,62,0x8e5162922e63b086c30eba2aac558c704086910fa10787da9628095010682890c171fb426981d8005f11ec45f06d70a6f01f00360a0f12552c10508c16f91b7126a4f849fc93ef176e2f209dd00130cc05148b0c89bb2c0e580849589bd1cae34e8af895f22be83cb485b006f12ac4aa44ca89d0⟩,
⟨5692,0x8003cc1920b70548284080018,62,0x69408c724302ebc69211eb1d3a42f8b1890211f604310434954e2a6c40e0ab115e12ab455587840ec223944e549dd13a3283c49548db94fb2c3226ecafe962e20ec36ac70684cb2c82331425b14212c0e58084958956255227304de8e571a7457c4af915f41e5a42d84ca806f13a04f849fc93ef⟩,
⟨5692,0x4001e60b70548284080018,47,0x29147da817a02e42a5c13f0c4c00a21024546828614de58f060b83b220ec132c657160828460b7c9f093f927de2edc5e413ba00265294b0c89bb2c0e580849589bd1cae34e8af895f22be83cb485b006f12ac4aa44ca89d0⟩,
⟨5672,0x2000f305b82a4142040,4,0x2c5013d4b1e006f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5692,0x674049611807982dc1600a9050024411007902b8080032017,21,0xd861d1655586e190e81c10170c43e8487083c4fbc9fc8d3a01b0004caf895f22be83cb485b04a8⟩,
⟨5692,0x358e100079838016e0a902c0100070019,56,0x2bba558c95810f209102f74692058d0af2111c22400e916f43ed4b1e09a60760017c061811d083408d4a2913d12c32305cb05941d283c507c92a9428236e01bc49a895625524f849fc93ef176e2f209dd0e571a7458a029280d8002657c4af915f4132a3cb485b09d0⟩,
⟨5695,0x1bd6d3668f84601a80c805e01e60bc05d02dc1600a9050027413609104381e40c2019,13,0xd230a4447b46480f6a1d20361c7418d541be23698a1491b7⟩,
⟨5695,0x34d99d012588c0350190079830416e0a905002740f206102c00e0032016,41,0xc98082439a00208a6e11ec04641d8163f2c3053e4a211619289c5140a27945208344f44a138cae05be4f849fc93ef1a74149406c00132be257c8afa0f2d216c57b437e87562552208ca0f10f1⟩,
⟨1731,0x100079838016e0a902c0100070019,66,0x7c616301b9821103618a7107600ad490b87b401be030c11911e628a43934b0c9614183058fca9595e22b4e55ccab895722ade55b84db89b121e2163424405990b863930ada15582ac826d437e89c62bda5808b03963c2774507892a8756236e01bc9548e571a7458a029280d8002657c4af915f4132a3cb485b09d0⟩,
⟨3661,0x353410007083681740b705802a414c0a00488220090040,7,0x26787e689c614e2580885b09d0⟩,
⟨5680,0xd3604001e60e105b82a4122040,32,0x1b7a3fec6c38d542b6855604da89a0138c57b49dd11b71a1401bc72b9628134c24d44ab12a927c24fe49f78da61a7457c4af915f4132a3cb485b09d0⟩,
⟨5692,0xd6387002000f307803401780b70548244080019,30,0xb1495281b7a35504dc11b700de2edc5e40df12ab035689dd0da6134c24d44ab12a927c24fe49f796281a7457c4af915f4132a3cb485b09d0⟩,
⟨3661,0x100079838416e0a90488120080019,35,0x45ccb1e11ca1d843ae8aac0d5a1f9a3fc853796071c9a4ee8b041423236e395cb1409a6126a255895493e127f24fbc6d30d3a2be257c8afa09951e5a42d84e81630⟩,
⟨325,0x10007982dc15209102c0100070019,50,0x8f591101be240e00a29527139836f47fe162b1b86383c66285c32c8058c8a1096070512580872696301b4c26989ca93a305be46dc49a895625524f849fc93ef176e2f209dd00131cae34e8af895f22be8265479690b613a058a029286c3⟩,
⟨5675,0x37541e00ec04402000f807983841a00c805002741300600180080022005,11,0x43e056a8c0f015e418c53713952746509cb059428⟩,
⟨325,0x8003cc16e0a902c0100070019,77,0x30400e8348c3ba868923dc32606c30eba1cd036b8b1595b0169c55c8ab78041136e2040878858d0b32170c726159d2ab055904da95fd0dfa2718af696022c0e582cb0a161828845864a27944d28a4030c47b03b00cbc051461e86c32774507892a9427285232b8a1402df27c24fe49f78756236e342803792a90026395c69d15f12be457d04ca8f2d216c2740b140525⟩,
⟨325,0x4001e60b70548100070019,51,0x170c72604882ac808684da88f60dfa27181d8065e2c043934b03944c17623ed428885170a141434281851b028a03602928ce2283c495416f93e127f24fbc3ab11b700de4aa45db8bc82774004c72b8d3a2be257c8afa09951e5a42d84e81628⟩,
⟨1731,0xcc84001e60b70548100030011,54,0xb1982862c5429bc88811ca1e2826e07610e3b1ae221a4ab9155920703c3cab115342a6c54d4a99139527744e8ca0f12552c10508c16f93e127f24fbc8db806f2552395cb140e0d198a5084b039602133636ac69d15f12be43cb485b09d0099657d025b0995⟩,
⟨3661,0x1bab0fe04001e60f105d02dc1600a9052028013e099045021c0f2058,13,0x8c71a4221546940f122aac44548880e3a1c3a5078a7d9619⟩,
⟨3855,0x1a6e07882c4152040,3,0x2730b2091b2⟩,
⟨3661,0x4001e60b7054827c080018,45,0xbaf1d6239343619167076047acb16111021d001bcb0594281c3a5078aef09b525524ee84dc15701c4235c47878cc52842581cb01099b096c36ac69d15f12be43cb485b09d0099657d04ca91b727c24fe49f79628⟩,
⟨1731,0x2000f305b82a4080018,41,0x11ca2c681e6c36187b41ad83c5080f16312c543934afe89b81ae255c07108f0f198a5084b039602133636ac26584b6236e24d44ab12a927c24fe49f78d3a2be257c8afa09951e5a42d84e81628⟩,
⟨325,0x10007982dc152040,4,0x28a13d4361806f⟩,
⟨1731,0xcc84041e20da05d02c01520a6050026c122087,7,0x4de47610d5a2ab254d0a9a8da6⟩,
⟨2453,0x8902020f807983c41740b705802bc1520a004e826c122087,21,0x12d02430485c9570f8b1ed23da89bd937c1d063a4c6ad15e92bbc54a49dd141d283e395c6d30dc4⟩,
⟨2453,0x347c0f307882e816e0b005782a4140091043810003e019,38,0xb1902892c0e29bcb01092b134036f48e513791d8455604ca8dc41b4c5820a1182df27c24fe49f790b61a14051427a806f0024395c4ab8bb717904ee82c6859913a057d0afd15fd⟩,
⟨2459,0x68f823210107983c41740b003c8100040019,20,0x110213704e316022c0e582ca7c85112c325140a26145219c45094a1404f5179057e8afe89d0⟩,
⟨2459,0xd1f04041e60f105d02c0120079020007c032005,29,0x9c625aa58085d896070a2e146c8be01f7133623d81d8065e05be4f849fc93ef1e5a42d829284f52be457d05db8bc82bf457f44e813ba⟩,
⟨2453,0xd1f03cc1e20ba05b82c01520a004f021c080019,25,0x137b1ab43d30aac155721da37c47af916723d626546d3099b0b1a16642e195f42bf457f49dd10b613a001bc0a28012⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2453,0x3cc1e20ba05b82c01520a004f021c080019,56,0x1da8384c8330e082b405610aab13221e1039a06d70a6f11f43148648087d120e148846394fb19e6145c6920d282c32509860b960b2842581c96d92dc25aa58084e615ed132a4e549d1941f28504f849fc93ef2c10508c79690b613a0342869701450a4a13d40378e57⟩,
⟨2459,0xd9182000fe07903881a80b0038,3,0x31fc482090e⟩,
⟨3661,0xd6384041e60c103c81c40b2019,21,0xc7f1898246c6940bbd25ae4b605db8c171f6a145c285050d277432b869704f52c1650a00190d0a⟩,
⟨5672,0x68fc2020f307801e4080019,25,0xd2819e8266c4860e4d29f600c8b0c8cc5284c582ca1096072c042730af68cae28504f849fc93ef13a0342869704f5⟩,
⟨5675,0xd7b6b1c1e608003c81c40b0038,14,0x7da8b7a171c2430482090e195c50840190d0a29f65864b059428⟩,
⟨5675,0x6bdb58e0f307802000f2019,7,0x3ed4285050d2c563314a1084f5⟩,
⟨4118,0x1a6cce8099849619008803cc1c20b0044021c0e2019,5,0x101607780ea4a0f8012⟩,
⟨1267,0x3cc1740b705802a414009e0438164080019,42,0x64806e209e6057043e9016134036b8662943f289853d42870a71176c144428b85030a2a146c5d78ce20eac342829280121cae2718b0116072c562edc5e415fa2bfa58a04e813ba132a34b80a2806f⟩,
⟨1294,0xd9184041e60f006081e40b0038,12,0x19e834a048394fb13362410b0c8cc5284c58506570d2e⟩,
⟨3316,0xdd5ec8b535a3e079830416e0b0054828010e07102c010003e019,36,0x10fa23289a60c1826c013946b18d64098429c44d00289056a14781191452288a5864a0f82df27c24fe49f789d0236e051429284f500de395c06c00122be857e8afe9602⟩,
⟨4118,0xdebec8b535a3e079830416e0b0054828010e07102c010003e019,34,0x8f58dc41ebe36f86dc8c1809ca130853889a005120ad428f023228a4511416f93e127f24fbc8db852509ea01bc72b80d8002416342cc89d02be857e8afe9602⟩,
⟨5676,0x1b500bc03cc10007903a01c40b0038,7,0x314462f090712184fbc9fc9425⟩,
⟨5676,0x1b50d7a05e01e608003c81c40b0038,13,0xb96171c31dc5af8c5116f4319cb16139527464fbc9fc9425⟩,
⟨1310,0x6c8b58da3e079830416e0b0054828010e07102c010003e019,58,0x3e98b261a46349c96b92d818302b5458b04e51ac635902610a7113400a2415a851e04645140a2114eb29f253e0b1610161940586067a1429195c0b7c9f093f927de46dc69701450a4a13d40378e5701b00048b011607176c2f209dd0810283c43c42c6859913a057d0afd15fd⟩,
⟨1218,0x1e60ba05b82c01520a004f021c080019,54,0x43e88ca269830609b004e51ac635902610a7113400a2415a83b00464030ca2916192c30326028f050e09e62718b0116072c562edcaf905c3179057d0afd15fd2c5026549dd141f284e32b816f93e127f24fbc4e811b71a5c051429284f500de395c06c0012⟩,
⟨1267,0x4041e60bb05c02dc1600a004381e4080019,25,0x85e1198582cab105122c0e55b896a9602136c58a04e615ed21962f14865140c283c50a0afc13e127f24fbc85b09d0⟩,
⟨1310,0x7983c41820ba05b82c01520a004f826010e040,29,0xf8b280037206b58f1322e658e84db10172adc5558ab215632070393088a139527744e8ca0f12551e5a42d88db81451cae43a04e80e0f⟩,
⟨2453,0x21c05b82c01520a004e024411c087,4,0x1be23a2caab0da6⟩,
⟨2453,0x1e60c005b82c01520a00438160080019,49,0x155720c037c48b3920123d6232488a911010d240e0ab109951b860ec006194522c32582cb0396020ac227184e589cc272a4ee89d1941e24aa50a09f093f927de14e885b0d2e0a4a13d40090e5721d0274070784c209e6051403791b7⟩,
⟨1218,0xf306082dc1600a9050021c080019,38,0x98b0dae1ad63c4c6c411732c7426d880b95b22adc5558b141563207014787261114272a4ee89d193ef27f2507892a8f2d216c34282928e5721d0274070784c209e6051403791b7⟩,
⟨1218,0x7982dc1600a9050021c080019,20,0x1f6a581c5db850a0a1a58085e40995138c272c26104f327744f849fc93ef13a046dc0378145⟩,
⟨1267,0x1e60b705882a4080019,21,0x162b2c0e2edcb010bc80d8e57e8a0609572bfa58a078793ba27c24fe49f789d00eac01bc6970145⟩,
⟨2453,0x2020f304301e4080019,43,0x2dd8223844d1f6a28e45c90c521224241c48614fb19e058645db8d241a50305c289160b28422f1c96d92dc25aa581caf896281398580869d140b1a9e4ee8a1415f827c24fe49f78f2d216c274069704f5⟩,
⟨3316,0x1ac710e84041e60c105c02dc14c0a104381e40b4019,8,0xa2459208a111410cc05148b0c89bb⟩,
⟨3316,0x69b41e60b70548168080019,51,0x170c24410c4083459202890fda076023d88be15f22be8272c67a15622aac3b088e5162b176e4ee8a0f125505be4f849fc93ef216c27408db8d2e09ea395c06c16072c0436b853780f828a458644dd80120cc013082799608284626540a2806f⟩,
⟨3316,0x34da0f305b82a4080019,32,0xa2e00e460b88f622840e2c4e58556179016b467a16072c0457e016f93e127f24fbc29d10b613a013d4009066028a458644dd84c2132a051403784f3⟩,
⟨1218,0xf305b82a4080019,12,0x138c26f495495fb19e8130872b899509e627400378145⟩,
⟨1267,0x35edac707981e40c2059,3,0x3ed45b80b88⟩,
⟨2453,0xdd5ec8f34410107983c41600a905302200f206102c0154070014,25,0x12ae282043c82c68d240b502f74aee8448088e555c51c8ec218a4324048388fc27de4fe4a0e941f1a5c53ecb0c8b7a⟩,
⟨2453,0x36479d012584041e60f107002c01520a605082200f206102c0154022005,21,0x5790bbe16a058b86220c462b58209887d110826540c30b7a01b6507c697066029aa58644dd95f4⟩,
⟨2493,0x26612583cc1c00b705802a4142096044021c10007903081600ae011,17,0xb9619202e3076106232aac104c70413ef27f2507c33014d529f658644dd8e57⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2453,0x1e60c005b82a4142040,63,0x2634448103818ec55586940c6c1d84506c4890c901a4822f045d08b9110821f44de8fb5132a13cc7878cc52842305cb038e0d1b5641d81d81602176e132caf90e57002424ac25b0bc82be8502ca060957139627309ca93ba274632b84e811b700de34b80a2962e27c24fe49f784c229f6543cb0c89bb⟩,
⟨2493,0x19d01258304142018,3,0x132c83a15f4⟩,
⟨3316,0x1bab12584041f40f107003040f206102c015c040011,10,0x3118413171621f469408cc25b834b8a6a9619⟩,
⟨4118,0xdd5eb1c496101079838018207902c015c040011,15,0x2e303118b96082400c86628cf4283e342869714d529f65864a108c17⟩,
⟨4476,0x66e84960c10508240030010,4,0x9920ec01d895f5⟩,
⟨5676,0x33759771258304142018,5,0x10dc20d441bc26495f5⟩,
⟨5680,0x1ac7079838017c0b705802a4132087,20,0x23ac3b0874e959b2aac54c874f9038198a38346d58c28272a4ee89d1941e236e395ca108c17⟩,
⟨5681,0x1bab12584041f40f107003040f206102c0154040011,10,0x311041316ec21f469208cc25b634b8a6a9619⟩,
⟨4118,0x6eaf5edac7ce8892c2020f307003040f205801d0080022005,26,0x1bc8ad60c46021043e841207ea23106629631030c2de87da9016283e32b89f093f927de3428697144529aa5864a108c17⟩,
⟨5682,0x3757ac7ce8892c2020f3070030417c0b705802a410e0790100060022005,14,0x2799016176e12b425e9630182e4ee8afc13e127f24fbc29d10b6⟩,
⟨2453,0xf305b82a4142040,27,0x581cb190d3a002657c4b16117c2c0457ec4de913e228445044ca962e13761980afc13e127f24fbc79690b613a001bc0a284c2⟩,
⟨5682,0xd36092c1e60c105b82a4140018,14,0xb151348222835c870e8dab0dfa132c95495f41a9e57eca0f0756⟩,
⟨5684,0x33a00f306082dc152040,29,0x13482c5435c888a0dab2c6034e896a95f1198a58e426595f2096c4aa4afa13e127f24fbc79690b6028a5084b0396022c64265426109d0⟩,
⟨5692,0xd4de5d849622408083cc1e20ed07003041740b005682a414008804381e40bc058,23,0x2ccc20983b015ca21f46ad0ad31a4823309bd920325b64ee8a0f9423216c34b8a6a96192c1650a060b9607⟩,
⟨5692,0x1af6d4de5d849622408083cc1da0e006082e81600ad054828011008703f81e405e01f,22,0x5a18b3510fa1ecc01908c4198a58f02f284f3182e507c6570d0a1a5c5084a7716192c16581ca140cb9⟩,
⟨5692,0x1af6d4de5d849610107f03cc1820bc05d02dc1600ad054828013a08804381e405e01f,38,0x20a887d07602cd44698d5f0f6600c89a50cc525ae4b54b1e0cb91e983d9480295b92ab0555c6c313ef283a507c92a90b6236e3428697142129dc586472b8d282c16581ca141167⟩,
⟨2018,0x6c8f4dd9d10b803c00fe07902480e805e011,6,0x3f1040a07ea1ecc89d0cc5⟩,
⟨2018,0x19d112584041e60c105f82dc1600a9050021c0f2018,49,0x101607a612f060b92d50fc429bc1d80dae1b4c58f05db8764099212b425e84cb095438582d891670f1c58a869411e525684450960921721964ee8b0414232bea57e09f093f927de14e885b142129dc5864b0596072c0458c8a140012⟩,
⟨1310,0xf3078830416e0b0054821c0b0040,29,0x156e136c5588878885f2c54233028f1255236e582cb0396022c6450a02638e1d0fc458d00a2806f132a507826115f827c24fe49f789d0⟩,
⟨1310,0x79830416e0b0054821c0b0040,34,0x98b0dae1ca23ae88b989b62adc56d4aac95622aca217c462051e27de4fe4a0f1255195c46dc6850d2e2842581cb0116321cae1f88b1a09950984051403789d0⟩,
⟨1310,0x3cc1820b705802a410e040,48,0x262c36b87288eba22e62710ab715b52ab25588ab2885f11a600c866292d725b04b5460b84f30a3c2edc25e8e1d0fc4395c9dd141e24aa57e09f093f927de46dc685006f1a5c0514a10960b2c0e5808b19099509842740a141634⟩,
⟨2018,0x33a397712588701e60c105f82dc152099,12,0x203c58e886e0933222842d88db89552bf04f849fc93ef⟩,
⟨1310,0x1e60c105b82c0152040,32,0x206e411c8c690dc1e2c43c48ff89b60fc4132489595f12acc55b869d0d381a901478a0f12552bea57e09f093f927de3cb485b09d0236e13084ca9634⟩,
⟨1310,0xf306082dc152040,36,0x82a1f6c43e88d325ae4b6060b8c2800640ec066284c725503f7c7879639104a1478b0594212c0e5808b19141f285057e09f093f927de2740685006f1a5c05142610995⟩,
⟨2018,0x7982dc1600a9050026410e036,11,0x38e881295561bf8382042d887d27de4fe4a0f0e0d⟩,
⟨4118,0x87016e0b00548280132087,5,0x10251c7437f0aab1532⟩,
⟨5682,0xd7b6b1c49610107983c41740b705802a414009904a821c0f2018,36,0x11203ed463b0c1716f431b09ea891211922e585d788d71d4c34a0a9b11152ab458a871d101e204a32b86970dab1c1a5084a7d950f2c32582ca14098d1c3a507844207e2⟩,
⟨325,0x7982dc152040,57,0x1633050c29bc8e5162a1d8444401d8155923d61b0ca9a86df1ad858c83f10d711c3a3c3c66294212c0e36acb010bb7099657c872b892b096c2f20afa140b2818255cafe89cb139814784ca84c2028a01bc8db93ba283a507892a960828460b7c9f093f927de42d84e80756⟩,
⟨1310,0xd7b6b1c2020f307883040f2037,6,0x2798c1711984b54b059428⟩,
⟨1731,0xd6383cc1000790340160092037,11,0x314847d08c027de4fe4442142129f65864b059428⟩,
⟨2453,0x4421a807402e81700b00548228110087,5,0xf1322ce395875e0ec2⟩,
⟨5674,0x37560fe03e81e40d0037,4,0x11a634206940d26⟩,
⟨5682,0x140060010407c03c01c00b403e011,3,0x17e81f483c8⟩,
⟨5682,0x1a3e0a0030008203c01b808003e011,6,0x1f607670bf458c82e98883⟩,
⟨5683,0x6eab4d810006c02e016e0a904c82500f0048,11,0x2994aac8d022a6e54d48db0a641d3a36ac7068d4f⟩,
⟨5684,0xdd508c01e40da06c82640f0048,6,0xb0516071a0429c484f908f⟩,
⟨5689,0x1baad3606a01f00b705482200f0048,11,0x29c48e70d842c0e32788bd960a1a0834086590d4f⟩,
⟨5690,0x6c8b3a026607c8364132048,7,0x42809de960727a629c48511094⟩,
⟨5684,0x3755a6c133036416e0a904c82200f0048,14,0x9de9634284a4f4c8498a712c0e556cb0516391a0458e8afd9614⟩,
⟨5690,0xd36092c45021d0d003c81c00d4064829814209c04b0240110041,12,0x36239c87ce93811f604ef450d90b62bf6353c00a8014⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5692,0x6deb641a6c0d483a01b00b8053026412c090044012008800c,55,0x3e907ca01b525c44c7091b923222ba32e418914af28b816980888ad5244e41bc5068a1125a458e864d0c2814b630782c68da1135a41d880f102020583a9874e8cb21a9e57d0afd8015002850948bd95592ab65484aab15362a9c560caad15c62ab029c4b03960a⟩,
⟨3921,0xd3608c043a1f00c604001e40f106483041780b7054829014009e04e024011e088,17,0x13df240e48a07a88f5b1f28479878c8fa324c83ad86db0e571a9e54848e311b2⟩,
⟨5695,0xe004001840b004d0208074022005,7,0x5340311145a081c169808883c2⟩,
⟨5696,0x6bd33a011d070036c13c08003081600a003e01b808003a00e,8,0xb502d80311034429a05180a2d1459⟩,
⟨5698,0xd9069b023809e040018408203700e804401c00c,13,0x149128c817e41a2009d05f2005044185a20784174c2e195fb⟩,
⟨5696,0x1b20d3603801b609e040016008203700e804401c009,16,0xbf20a68a48964028ba59080298014110616881e1160f183c174c2e195fb⟩,
⟨3921,0xd9069b04941a906c832416e09e04a823c022009,52,0x6880be4a33145f2c32341064d0f5113ea34b8b20037a083032c802986fb00ac5558aad951c2aae5718aac0baf21280f082c6934825a40ad4a9b155a1a9e50948bd909218503078814101f0ba6170c43e93d32126132c47b0068002857d0afd89d0⟩,
⟨3921,0x6c834d824a0d483641920b704f0254022009,47,0x444a2d0352288050fc04208082c80177c1ad0b45162c39c452b01b11ea2170c20c00151c1a395c37d80562aac2ebc43e93d3078416349a412d2056a54d8aad0d4f13a0582860f1093178c424826588f600d00050afa15fb⟩,
⟨5698,0x6b1b4d80e004f823c10006102d01600ae04c0208074036011,37,0x97c0abe15683cd076007d80fa4614035405c205985288a4b15505108a27035229c45298a59950929a45344a67854d163c2d1458b0dc906f410606a795f42bf60f400398014⟩,
⟨5701,0x6b1840a0ce03081680ae05002600ec07003701700a001c006,10,0x23781a514a212885258352163c2c58a369480⟩,
⟨5703,0x20502b811c07603801b80b8050006,7,0x694356046f14a21288a369480⟩,
⟨5704,0x1ac6d36092826c0b0054827c10007603081680ae04c02080ec0700370130074036011,22,0x77d101620de132cb210c3e0914128c4791052222811bc34615f42bf636d86a785b112a615682ac92d2⟩,
⟨5706,0x12503d81700b705802a414809f04d025810e036,14,0x6d20f7f1d745520aac910f2acc55949e9886a10fa395c88a12d2⟩,
⟨5707,0x34d80f606082dc1520a004f826811c031,12,0x24a6393041195642a9255187bf95fb1cae353c88a1052⟩,
⟨5708,0x1b20d3602600ee06102d010407803801b80c803a011,21,0xa3b086400bc0968c4311760be4a2d144d289809e047b04cb196457d0afd806819d203640398014⟩,
⟨5709,0xd3603d81820b7054827c132031,4,0x104441bcafd8d4f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<90 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803b007200dcb1f0036006a00cc0188030005e00b8016802c005600a80148028004e0098012802400460088010928424f8008000f801e003a007000d801a0032006000b80150028004c00900110020003c007000d001847b0005800a045a00240040007000c001400200030004000414e0000 else 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001b8036806c00d601a4035006800ce01980328064187e0188031806100c0017c02f005d00b8016c02d005900b0015c02b005500a601480288050009e0138026804c009401240240047008c011402200430084590c0208040) else (if page<3 then 0x188030c06100c1017e02f805e80bc017602e805c00b6016a02c405a00b3016402c005780ae015a02b005580aa014c02a405400a7014a029005180a12c7e028004f809e013a027004d809a0132026004b808a012a0250049809201220240047808e011a023004580890110021c04300850108020c0410081 else (if page<4 then 0x2060408080810001fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b813080ed01d803ac07500e9019c039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c1df01370198032c06500c90190031c06300c5 else 0x29205200a38146028605000a1013f027c04f409e013b027404e40910138026a04d00998121026404c4098012f025c04b4096012b025404a40940127024c049409201230240047c08f011c0236046808c8118022e045408b0114022604440890110021e0438086810c021604280848108020e04180828104))) else (if page<8 then (if page<6 then 0x31406240c40187030c06140c20183280c06080c0818002fe05f80be817c02f605e80bc817802ee05d80ba817402e605c80b8817002de05b80b5816a02d205a00b3816602c8058c0b10c8902c0057c0af015c02b605680ac815802ac05540aa015302a405446b48150029e05380a6814c02964ab40a0814a else (if page<7 then 0x39607280e481c8038e07180e281c3038407040e001bf037c06e40de01bb037406e00db81b6036a06d00d981b2036206c00d781ae035a06b0b2381ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c0654b228194032606480c8819024c006340c6018b else 0x41608281048208040e081810282040406080810081ff03fc07f40fe01fb03f407e40fc01f7017207d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc)) else (if page<9 then 0x49c0934126024b049409241240247048c0914122024304840904120003a047e08f811e823b047408e411c0236046a08d01198232046208c0117822e045808ac11502290450089c1130224044608881108220043e087810e821c0436086810c8218042e057410a8214042608481088210041e0838106820c else (if page<10 then 0x5120a20143828611ec0a14142028323fa0a08140828004fe09f813e827c04f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a813482681ba0099c133026004ca099013186f604c4097c12f025d04b8096c12d025904b0095c12b025504a858bc656825304a40944128024f else 0x198048ac16202c305840b0416002bf057c0af415e00e805760ae815c82b8056e0bc415b02b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a1053e0a7814e8f5105360a6814c8298052e0a5814a829405260a48148829000a85900147828e051a0a30145828a)))) else (if page<16 then (if page<13 then (if page<12 then 0x5fc0bf417e02fb05f40be417c115122a40bdc17b02f505e80bcc17902f005de0bb88c782ed05d80bac17502e905d00b9c17309f005ca0b9017182e105c04cd416f82de05ba4cdca04140905b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c5 else 0x67a0cf019d833906700cdc19b033506680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c18503092c780c201838306060a0c10181925f06040c0418002ff) else (if page<14 then 0x6f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f1137 else (if page<15 then 0x7760ee81dc83b8076e0ed81da83b4026c0ec81d883b0075e0eb81d683ac07560ea41d403a7074c0e941d203a307440e841d0039f10ea0e781c9039c07360e681cc8398072e0e581ca839407260e441c8038f071c0e341c6038b07140e241c4038722f80e181c2962d07080e0c1c1038107000dfc1bf037d else 0x7ec0fd41fa03f307e40fbc1f703ed07d80fac1f503e907d00f9c1f303e507c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f48b1203d0079e0f3867a16312c7a0f341e603cb07940f241e41632078e0f181fc964c078a0f101e183c22c8459201e083c0077e0ef41de0999))) else (if page<19 then (if page<17 then 0x86a10d02198432086210c0217842e085a10b0215842a085210a02138426084a108c21104210840107c20f041d0838106c20d041908300b8820b8416082a10502098e4f08241044208040f081c1034206040b081410242040407044a1018202840408061008200840007fe0ff81fe83fc07f40fe01fb8a0a else (if page<18 then 0x8ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436 else 0x96a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b8476)) else (if page<20 then 0x9de13b827686f409d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c962609b0135c26b16250478135426a04d009a6134826881c4099e133826689bd2c58133026584ca0992132026384c6098a131026184c1098012fc25f04bd097812ec25d04b9097012dcb1704b6 else (if page<21 then 0xa5421d829485280a4e149829285242c5258ac29185220a42148028f851d0a38146c726851a0a32146028b85160a2a145028985120a221440287850d0a18142c28505090a10141c28305050540141028185020a02140027f84fe2c6c13f427e04fb09f41308b1404f909f013dc27b04f509e813c827884f0 else 0xad0159c2b312cc0aca15902b185620ac215802af855e0aba15702ad855a0ab215609f605570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb4e16982d285a40b4616882d085a00b3c58882ce859c0b3616682cc85980b20165c2c785960b1c16542ca05930b2416442c6858c0b1616282c485880b0e16182c285840b0616082b885800afe15f82be857c0af616042bd03e40af215e02bb85760aea15d02b985720ae015bc2b7056d0ad815ac2b50569 else 0xbca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8258682e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b640fc02d885b00b5e16b82d685ac0b5616a82d485a8) else (if page<25 then 0xc4c189431206230c441884310061f1412187830e861c0c34186430c06170c2c185408e86140c26184830786100c1c1834306060b0c14182430406070c0c181430206030c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f705ef0bda17b02f585ea0bd217a02f385e6 else (if page<26 then 0xcc41984330065f0cbc197432e13d10cb6196832c86580cae195832a86540ca6194832886500c6e193c327064d0c98192c32506490c90191c301064007e2191832286440c861908320863f0c7c18f431e063b0c7418e431c06360c6a18d031986320c6218c0317862e0c5a18b031592990c5418a43140627 else 0xd3e1a7834e869c0d361a6834c86980d2e1a580ab869508481a5034986920d221a40347868e0d1a1a2c346068a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca4c5c3320663))) else (if page<30 then (if page<28 then 0xdc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a0 else (if page<29 then 0xe4c1c9439207230e441c84390071f0e3c1c7438e071b2c3c1c6838c87180e2e1c4c38907110e201c3c387070c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e1 else 0xed01d9c3b307650ec81d8c0b607620ec21d803af875e0eba1d703ad875a0eb21d603ab875610c41d503a987520ea21d403a7074c0c361d2c3a507480e921d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39c87380e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca43940727)) else (if page<31 then 0xf4e1e983d2912a0f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b50769 else (if page<32 then 0xfce1f983f287e40fc61f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f346f707cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f721eec3dd07b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a8 else 0x10465934b258821104420804d4081f103c1d3c40e039d1036206840c8818102e205840a881410242044408080f101c2034406080b101420244040807100c201440208031004200440007ff0ffa1ff83fe07fb0ff41fe43fc07f70fec1fd43fa07f30c221fc83f887f00fde1fb83f687ec0fd61fa83f487e8)))) else (if page<39 then (if page<36 then (if page<34 then 0x19b2217c42f085c10b6216842c885810ae1f8842b085510a85928429885210a21c50428084f04002134426084b1f9421284248848108e1c344230845108821084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b4416082b105c20a84148828104e20984128824 else (if page<35 then 0x1142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e11122220446888c110c222c4450887110a221044188821102220043f887e10fa21f043d887a10f221e043b887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c61c584308860 else 0x11c0237c46f08dd11b8236c28f08d911b0235c46b08d511a8234cb1508d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b10d8622c045788ae115a22b045588aa115222a045388a6114a229045108a3)) else (if page<37 then 0x1240247c48f091d1238246c48d09191230245c48b09151228244c287091212222440487899b121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e01bd11f6210c47d08f911e8236847988f211e223bc47808ee11da23b047588ea11d223a047388e611c8238c47108e1 else (if page<38 then 0x12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a411ae128e251849d0945127225104a189421282250049f8938127c24f449e093b126e24d849a8934126624c84988930125e24b84968d6a125824ac49509291250249c49309251248248c4910921 else 0x13382668b22099700de26584ca0993132426444c808f5131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc586c4be833a12f825ec4bd097912f025dc4bb097512e825cc4b9097113f425c04b7896e12da25b04b5896a12d225a04b3896612ca25904b189620e9a25844b0095f))) else (if page<42 then (if page<40 then 0x13c427804ef89de13ba27704ed89da13b2063c4ec09d713ac27544e989d213a227404e709cd1398272c4e509c7138c27144e209c3028a3c3c4e109c1138026f04dd09b9137026dc4db09b5136826cc4d909b10e2a26b84d689ac135626a84d489a7134c26944d209a3009626884d089b01340267c4cf099d else (if page<41 then 0x1440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d2c742830505961d1410281c5030a051408280c5010a01140027fc4ff09fd13f827ec0c709f913f027dc4fb09f513e827cc4f909f113de35a04f709ed13d827ac4f509e902ca27a047c09e713cc27944f209e3 else 0x14c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a21)) else (if page<43 then 0x1532217454c0a97152c2a5454a0a932c6e2a485488a90151e2a385468a8c1516273c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a6e14e229c05378a6d14d829ac5350a6914d0299c5330a6514c859245318a6214c258ccb1c9634 else (if page<44 then 0x15a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac5158839e45618ac215822b0055f8abe157a501c55e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c025801a0aa522742a8c0a20aa215422a8054f8a9e153a2a7054d8a9a else 0x16242c445880b0f161c2c345860b0b161402dc5848e6016102c1c5830b0516042c0c58088e516002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad5)))))) else (if page<67 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then 0x16a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05939223164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b13 else 0x17202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b611f6a2d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b52) else (if page<48 then 0x179c2f345e60bcb179450385e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e982798ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b91 else (if page<49 then 0x1818302c6050c091810301c6030c04180630086008c0017fe3a645ff0bfd180a2ff05fd8bfa2c382fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf else 0x189c31306258c4a189231086240c47188c31146220c431882310061f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d))) else (if page<53 then (if page<51 then 0x6432286440c87190c321427611391908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c0b68c5218a231406278c4d else (if page<52 then 0x1998332c6650cc91990331c6630cc51988330c6610cc1197e32f865e8cbc197632e865c8cb8196e32d865a8cb4281432cc6590cb1196032bc6570cac195632a86548ca8194e32986528ca4194632886500c9f193c328464e8c9c1936326864c8c98192e325895d0c951928324c6490c91192032386468c8c else 0x1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f2588067c0cf719ec33d46798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b0335c66b0cd41e7a334c6690cd119a038506670ccd)) else (if page<54 then 0x1a90351c6a30d451a88350cb1a8d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d26225234946920d231a443484b118d201a3e347868e8d1c1a36346868c8d181548345c9530d161a2a34506898d121a2234406878d0e else (if page<55 then 0x191636446c78d901b1c36206c68d8c1b1636286c48d871b0c36146c20d831b0035fc6bf0d7d102635ec4d78d7a1af235e06bb8d761aea35cc6b90d711ae04d206b78d6e1ada49ec6b60d611ace35986b28d601abc35746ad8d5a1ab2355c6ab0d551aa635486a889951a9e502c9050d4d1a98352c6a50d49 else 0x1b9e35606e70dcd1b98372c6e50dc91b90371c6e30dc51b8835506e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d988f71b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f191e36789318d9c1b3636686cc8d981b2e36586ca8d94)))) else (if page<61 then (if page<58 then (if page<57 then 0x1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf035706fb8df61bea37d06f98df21be237c06f78ded1bd835906b18d621bd637a86a80de91bcc37946f18de41bc437846f00d5f1bbe37786ee8ddc1bb637686ec8dd81bae37584f08dd51ba8374c6e90dd1 else 0x1c98392c7250e491c8e39187228e441c8639087200e3f1c7c38f0b180e3d1c7638e871c8e381c6e38d871a8e321c6238c07178e2e1c5a38b071589c91c5438a47140e271c4c389471200c01ae8388c7110e21202c388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a384c7090e111c20383c7070e0d) else (if page<59 then 0x1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c0e771cec39d473a0e731ce439c437a8e701cde39b87368e6c1cd639a87348d931cd0399c7330e6507a239907318e621cc2397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca65918b138e522c7639447280e4e else (if page<60 then 0x1d943b247640ec711a43b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb71d6c3ad493d0eb41d663ac8b0f8eb11d603abc7568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c0e971d2c3a5474a0e931d243a447480b041d1e3a387468e8c else 0x1e0c1ce87828f041e063c0801c11a61e023c0077f8efe1dfa4fd877e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb))) else (if page<64 then (if page<62 then 0x1e8c3d147a20f431e843d047a00f3f1e7c3cf079d8f3a1e703cdc79b0f351e683ccc7990f3101443cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7001e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0e1e1a0ecc7860f0b1e143c247840f07 else (if page<63 then 0x1f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a80f4f1e9c3d347a60f4b1e943d247a40f47 else 0x1f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e808c08d821f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f88)) else (if page<65 then 0x200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef02c23fb87f68fec1fd63fa896c8fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f963f247e40fc7 else (if page<66 then 0x208a411082190422082410081f903e207a40f081d903a042c40e481c1037206c40d4b109034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405480a101320244044808100f201c4034806100b201440248041007 else 0x2110421c843108521044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f1ca841b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104e209a4130825904a209241208239046))))) else (if page<78 then (if page<72 then (if page<69 then (if page<68 then 0x2192367486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485190a22142428084f909e213a263c84e109b2134426484c1097212a4250849909221224240847908e211a42308459089 else 0x221644288849108235a441c883110522084408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a2434086790ce219a433086590ca) else (if page<70 then 0x229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d9138226c44d489a113324ba44c88989130225e44b8896912c225642108941127224c4494892112322444484890111f223c447488e111b223444644cc1118222e445888a9114222644488889110221e4438886910c else (if page<71 then 0x231646288c49188230e46186c9125e2308460c8c1118022fe45f88be917b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac11571bd045588aa915422a635ac79c91501376453c720914e else 0x238c47288e291c4238647088e091c0237e46f88de91bc237646e8b1c11b9237039208db91b6236a59048da11b3236403348d88e3421a446c08d790a4235846ac8d511a92350469c75711a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c91191232046388c6918c))) else (if page<75 then (if page<73 then 0x240c481490212032404480490011ff23fc47f08fd91fa23f247e01d511f723ec47d48fa11f323e447c48f811ef1f9847b88f691eb23d447a48f411e723cc47948f211e023c6477c4ea11de23ba47888f091dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647248e411c7 else (if page<74 then 0x2488490c9211241248048fc91f123d247848ec91d1239248a48e091b9236246a48d0918122f246648c8918922e245a420c916122a245248a09138737244c489491212222442488090f921e243a487090d8e332434486490c1217242c485490a121324244844908120f241c4834906120b241235f09041207 else 0x230a4a14941928225024a0093f927e24fa49e493c127724ec49d42cf927424e6413c9391271212c49c0937926e1b02333c9360d4e220649ac9351269139049a0933926624ca4990845126224c2497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246)) else (if page<76 then 0x25844b0496012bf257c4af495e12bb25724ae095b92b6256a4ad095992b225624ac095792ae07f6379c95592aa2558503095492a8254e4a9495212a325444a84950129f253c4a74837129c25364a6894c1297252c4a54936929425264a489489290251e4a38946928a137c4a309458755251226fc9441287 else (if page<77 then 0x26004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d825ae4b5896a884e25a84b4c40e90f31d704b4896892d0259e4b3896692cb25944b2496412c7258c4b1496212c3 else 0x26804cfc99f133d26784cec00b1336250c4ce899c823726704cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c9811301)))) else (if page<84 then (if page<81 then (if page<79 then 0x27024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d1c9a3134526884d0c9a11341 else (if page<80 then 0x27804efc9df13bd280a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c19382 else 0x280650089fe940127f84feca0013ff27fc4fe89fc93f827ee4fd49fa13f327e44fc49f813ef27dc4fb49f593ea27d24fa09f393e627c44f949f213e127c04f8c9ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c1)) else (if page<82 then 0x289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a079404 else (if page<83 then 0x291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e else 0x299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e))) else (if page<87 then (if page<85 then 0x2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce else (if page<86 then 0x2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e else 0x2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e)) else (if page<88 then 0x2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e else (if page<89 then 0x281a5838b06960c2c165828b0496082c0e5814b0216032c045804b0015ff2bfc57f4afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce else 0xb0c96182c2e3354b0b16152c0c5850b0996122bf85844b08160f))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 14, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank32862]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5710) : wantedMask i=outRhs i := by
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
  · by_cases hh67 : i<4288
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
      · by_cases hh61 : i<3904
        · by_cases hh58 : i<3712
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := outPg3648 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
          · by_cases hh59 : i<3776
            · have h := outPg3712 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · by_cases hh60 : i<3840
              · have h := outPg3776 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
        · by_cases hh64 : i<4096
          · by_cases hh62 : i<3968
            · have h := outPg3904 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · by_cases hh63 : i<4032
              · have h := outPg3968 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
          · by_cases hh65 : i<4160
            · have h := outPg4096 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · by_cases hh66 : i<4224
              · have h := outPg4160 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
    · by_cases hh78 : i<4992
      · by_cases hh72 : i<4608
        · by_cases hh69 : i<4416
          · by_cases hh68 : i<4352
            · have h := outPg4288 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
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
        · by_cases hh75 : i<4800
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
      · by_cases hh84 : i<5376
        · by_cases hh81 : i<5184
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
        · by_cases hh87 : i<5568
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5658, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank31733) j)) : ∀ i<5710, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
