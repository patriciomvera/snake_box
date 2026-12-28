import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x70802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0907025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040306010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,519) else (0x33e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070233a82a091007183c140a1703040d0d0230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010102a12b0c0210380a055811130b0302a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050601061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f06033485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f13291004210702318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a4020101803050b00,490)) else (if page<3 then (0x201f72f8502b3206001870702019e32c51a1050050233fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040301af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201f008070315050201c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b0220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0042510030c060133a155081311033c07022f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c0309050b00,580) else (if page<4 then (0x3001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac09760302021107032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c04140b012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c05050909032d31ba02bf01af11101c040807150b0230b50395330208200307026237070708121a02040121020f050e00,579) else (0x7080a0f080719070204872ee903a728084f060333c6280f062208112b0801028f021d11020a0229080101805b150c03091728080130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060331b87a064017050301b7280818040201c11e020401ef010801bd2001b608120807120e090201da071f030403050202021b060401d603050210080719080301c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c25080301cb30b8083042021c090e091f030e1007080901070817091703021c1a0230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c802060617113014050b00,609)))) else (if page<8 then (if page<6 then (0x48931e1042d2f0502318601800c1304032ef1029544201807030c0d1c0a02019f2f8502cf026227105c080102ba33bd14532450060133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220070333f20c0702071101024809012d2d2e2d3284141101f807031e17780d0235aa07010502041d070235a60b0107051c060233a34c030c1018060202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a0180083817050232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b337092106025a3195202009180f30080331b87a0640040431b8220e270307050207220a05309a019e22350307050c1f2f170a0c0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c09031507192b050900,619) else (if page<7 then (0x401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060233e10e020f120707100b070a0202d21920070413060302e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a012d31a50196441e060117101907100f0901071f05041c051703091802338c048a020f07050407050e0a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c0501018701e132f6106c0c0b61050900,492) else (0x1ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233fa290503110715070333f701c31d251005037f05040107141c030405080b0201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e601804020101405070800,436))) else (if page<9 then (0x1b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d0601318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306080700,611) else (if page<10 then (0x201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b02018a01b430e30401bd580f08403f0a0b032d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a80402019720060232934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa110405180703020c0807070333d47a4a06051c080700,510) else (0xc0222203005040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e060236ef1008070811060336ef1008071108060336ef10080712050401c01f080a07071f07013192740c052a11071911150a0133ef0f071208071917080230a403e102380710060201c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a080101f00807030213060236ef180f1107090f0702379c041701020c0602018e32211707050336fb1b0a1a04080707012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d031c0207060236cc4d1f0203040d0701083802022020020204a201036201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d050240010320040202020204090400,424))))) else (if page<17 then (if page<14 then (if page<12 then (0x3a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c41060401c13b020401c020020501cf1c02181c050430a201d101f946030e09070433ca03b301031a050701eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d104080715060302ae01817e03043a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b300c02220a0600,450) else (if page<13 then (0x1c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e09130701103002022010020232c401e707030e0c10070132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b41040436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5300c0309180c0700,411) else (0x1a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080e0a00,405))) else (if page<15 then (0x1bd12111f09050601018d33201807050311080030a302da40080199050132af01032eef038a20080189050131e601022f31b9018003012ec602be0a0707020f3f08022f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a3019008283807190801019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a09060233811001830304019e172eef02cb073e0b3818320a0401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f03020408100700,562) else (if page<16 then (0x19d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa070920040101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100103019d3397020408783e0908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030331d9023b03032eef03b3374004021030020230b801c00197030320200202200103101010030132e002ca0709111f48180901370b0232e002ca0709111f48180903350b0233946d13601f03152908026e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e05022eef0390019a03034001032008020201bd120e0a180503020602020401030201914d030a12020408110a00,459) else (0x3a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022d31c2018d6001980708074a090301e32d34c707114806032c32c402e9027c150a20210903019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d1019903032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b4006022020020233986702033010020233ae06126e040333fb370920110500,496)))) else (if page<20 then (if page<18 then (0x32f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070132d93303d7280b0617070236e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e33804060e10140700,442) else (if page<19 then (0x30a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c160800,412) else (0x34a2202001801018060102bd2f6f2f8502ca081801b108023298710b05205717070132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e2120060231de2a1907210130200803318a018d330f080a17070202be2e32cb437a050331d8062a1907222f2216070a016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c017092205790801308a01c02018031606022f8501ba01b91739016f0701121b53030101b52eef02f210694806012eef03b33d43040102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c442030012c1a290a0133cd1051030232a7383128180500,506))) else (if page<21 then (0x45038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f8602d2061317190708100a6e0b012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce020334817a20030233c60e3248081806022f33f10273040332f94d450303180802020233cf019e030332d451020434c6126e030333e7671f030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a030320010308010334ef01045b34ed020434c20601800110050230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020131d9052a190708105a080231de2a190708100a0e42090234ab087016092a060201ff050d1e12050231b22c2207080a0707090f070326120e0a100201f631b2018d02082623070802021e190300,470) else (if page<22 then (0x24002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202005021509071902050e0b06090130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c0309181a0600,392) else (0x20e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010202aa350201092b060301c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f030608110b024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e10050131b7186806120c0601328804084f200506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe01090813050204401b0300,467)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x20010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff1216040220010304083803012001030410301d0400,484) else (0x2d33e9601f030e0729080132ac01804708302106010180400b34031e060135ec10102638051c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a070202d030c0042c42023c30040c040b0901071f09170307140233b301ff212136103007042b0c021038481f0505090235aa0404397f05040117090132d01c20081718491f10090235f7630c10061d030a11090132e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f040432ee1031601f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c03012001030208381f0400,585)) else (if page<26 then (0x180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103432ead01b201f807380603200802020206020204043803010180010320100202020e0202040c0202080830030101b5432eac6b01e30c28018808024331d9025b04022eef01052eac02f04303032eef039023030332b206020332860104329c020457040232b20e0203328a01042eef03b3084f040232b80908460402404002022f850104432eac03ea030330a3039a084804032eef03bb020432880c2f030320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030133ae220e560c020b21080002860180600f10063b070101b5328d01800f4011072039090130f30c2801c80f09030514060a0c28081f0910025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f05050706020180601f0309053007010180601f060b01022d080101b543319742021c1f110729200b00,428) else (if page<27 then (0x3a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020534a9087811040501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b060132b801037131b1086f04016a010132b80103432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d060231f0054a0a2640210700,415) else (0x1b430a103950d0c045918080131fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e020430a901c02711040730a901c030081f0a4d0c080301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e10806012120260700,401)))) else (if page<31 then (if page<29 then (0x32914f37030302fa2130030333de4f07090402300808030130a402a301af0f2119060236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b40c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a130704581908013291186818280500,457) else (if page<30 then (0x35b2721d03025b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030101b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f070135e301032d35b8020331d9018f020334a8080187030310010308010301e334dd02043485010433d7018601200402021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f21050201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a0702020e020101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0370908290600,418) else (0x4532c70878040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf4020630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019e174430f602051f11092838260207030f02019d3191018040490702022c09000180010102be32f408285f40290700,440))) else (if page<32 then (0x1811e213f040230a502ca3711182f06032709022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e0701019e30b208565f0625160911063f050c0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f20050331e117310f50080a070201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c90878082e0500,483) else (if page<33 then (0x19d32b81018040332a9180a1504031030020231f201d429020c0c24070234a2093769040331f10106081f0663040334ac3505051748060301890187339a211f061e0c390903201f062b38050334a240020535aa1030482105031f065b0817100601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070133c43737030235b2081632301e200702019d32a967030333c6184f0303019d32e0020432ca010433c601053291183730040301e333de59202f0709070101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100001f00f03020438060101ff0603073105015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c07070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a210024611300600,512) else (0x1a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f08012ee902e73f18040531da350a0e090712070202d231d10718180830070302b702161812260a560801019c32904f030233c4010330a103a3020333ae1837030230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c03011008020202060202040438030102bd019d31e94f2810300701019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba020831d00a3503072fa002c70523030205175f0902404002024a01033392023b030333983702032f8a02c93014330503019d2f8603bb1f3010310700,422))))) else (if page<40 then (if page<37 then (if page<35 then (0x3388010232cb01024332c902024332c70202019d329b0202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0a0c0201c0380728080502182006010512011107090201c038072e040301b706420826020602101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133c806061b211110362a090133f501fe01050c1016061c280a0101f807020401fe011110200501338b120e11070a5f070202b13f03070406010d1806130505070a10560b0207112703020507072209030a35030205051219470a0a01712fb203957c04360600018001014201014001010a330200,542) else (if page<36 then (0x5b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a040232f3018311042305022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a060230a7019157060417030705390a032d33a901ff0819050334ba40291018050334a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e050301e332cf018078180e021708023485018006731e0c14070235a3070f120f050301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a2906025c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe0111170811060230ff2d2101ff18042604260a070708300307100135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f01040701400102080102780602030101b533a977030633c060020634881810030534a20f013069050334a210305704043488180f3151061220080202bc32f37c0708102009080201805f100c030137070004b1010133b60180360300,542) else (0x3808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a6202029040401b10136030205070a0601110601500e012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c07040335ad018104113105010801030210020201f807050c013006012d35a4060807042f070132f102041e01710829080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f05025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d370800,487))) else (if page<38 then (0x1fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b080235af027a0212060a0219070a0133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040301ff060b030333ab01f8070a07050302b11801880f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080704045d33a90180080c640a0606040e0b0201ff030e030d05022c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d06010199070f030401990707080120060201f82eeb1b02d17a070817110902019d07030c12050301f807140d0f1106015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af0180370300,510) else (if page<39 then (0x20e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303090c29060133ac04086503091325080101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e0121203a0600,505) else (0x2e338f0818040230f301f9261907050501993f050202180f5108011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e480901061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b030101ff03020418050201ff03020c040301ff03060810200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050101fe0109080d061d07010601f8010612050406080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301383d0200,526)))) else (if page<43 then (if page<41 then (0x35af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c060230ed02b00c03090329040107022e0e11040517110101ff05030911050201a00f02070a16060103880c11030d13060135af018912030301ff090f0414050201fc03090315050335af019704050f0c060132f301831020040233d8510193041805022c5b32cf01ff1107071108022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a030101c03f020601df200302040870070131fb146c03013c0e020232fd4008690401030306082b0306070301c03f030204050301fd0f3005020218070201c03f030e0403030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a18050301fd3f0502110960070101c03f060308155b070102d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f09040557400a00,542) else (if page<42 then (0x100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee9038620204818410800,408) else (0x338701e20e223f050132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133f006020d10110602101004450400,367))) else (if page<44 then (0x34dd0182020334bd0273030336823702030808020201e333d70186030333f60f0203038c0708030333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f05021010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050200702081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e40480900,373) else (if page<45 then (0x10100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d129087d06012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f06013201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d05022d35a8020331e1771003022d35b00820490500,472) else (0x100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a08030e09071101091622080202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e06013806030f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030130881d02ce1304296f070101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c044d0400,436))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x5b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a3046703022d31ab01f0010e0903354f090233f83e2f0302602002021b02d10189030331d501e0100f4101160703101010030104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700e024f0400,338) else (0x2f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef0402540400,372)) else (if page<49 then (0x602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e0501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b277103905012d5b34a22068040b12080101f807030e10580600,381) else (if page<50 then (0x1404060b070821070201c90711070908181840090131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101a91f060b33112c07011f090b042c12060231e920281001971009201803040e2b0d010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19060534a3071107181108100f090302e2071812170403080a09021f050c010e0a170111070a025b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808105d0400,537) else (0x5b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110690501039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f0603083006020705050806052440600900,360)))) else (if page<54 then (if page<52 then (0x2020c030133cf050182030232fa2b5703020808080301100206030110040202020204030133d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d401890402640500,363) else (if page<53 then (0x34b301025b34b1020201e333d7018003015b34ba40390401028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a30241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020103ac31d90180030231d101f80e1802200f310e090134b10106018934af09403106080701358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d5020180040235910104358310400303358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010108020e030108040c690400,375) else (0x358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c34080134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc010101800101018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b34b30180700400,410))) else (if page<55 then (0x1c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d261140060133af01fc0d024431060133af01fc0d1244210601338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab020101800501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00180780300,469) else (if page<56 then (0x199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f070302ca4603071001030b0803308d02d70a201005050a01b60a20030d060502ca0a160a0709050a080302d1121e30040409100f110805062817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f020101870a0033e6010133b8010101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e0180603033506030111050102e819100f0b01860600,510) else (0x319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e19071308050201af181910040401c02007090f0503200b05070305030708013801a81b04050330070301c020020501af18191004041c140c0309040f070302890830070805050701040101019f291108071f060202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f070301c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c0300807210101870800,482))))) else (if page<63 then (if page<60 then (if page<58 then (0x2a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070201e019060533050230ff2d2101ff0306132604260a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301b709310e040301c001370304018801b60a310707060301f10a0418040202ac03300f09050301b7093f0315050202bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04191007030f052303050007190f2003041009061907090f070201c31a020501bd0a160a18050301af1120070a050301c0200709010e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040309100f0821050402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca46030711030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e020801870400,506) else (if page<59 then (0x19f2435030302b4190f052405030a0e020807082107036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e130602029e41070e040f060218070804110504050304030e1f06030a0e020807290707030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907050d01870700,428) else (0x1cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201f709190f081806020804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c9071f020f050402bd10020601d60a0e0208071907032001c01807051406032d32fb01df0305338701d0020501c31c1108040331c401b60a1f12070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e02080719060401be060b27090807031f090101c0300807051d060102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f1107170118070101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030432fb01b6013a040501cd01db02060e10019f3b040633d41322070405073011010705042d34ad0e2a0601050207090301f107030410050201c807180139050301c901076001980711103806030185019f07180436071201870900,492))) else (if page<61 then (0x1807080429050434a307070a1021170704029c3f030e1005040d0307030e30080708031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d020502da1020050408100704019d2f86038a090802020c080401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f3001870800,512) else (if page<62 then (0x100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a5071110040407140d2804030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3807030e01880800,535) else (0x2f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e02040289100807190503028918070514050301e130be02e8110404080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b81138030402c9300205150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a06010804032103090f180802029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c03010838020220200202200103081802023001031010020230080801890400,405)))) else (if page<66 then (if page<64 then (0x100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc02017004014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c060201cf0828080706060104010102018b020032ef010509090426060105280b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b22018a0600,461) else (if page<65 then (0x1e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e010020301e7090c030401400103200202018d0400,381) else (0x20020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101e007110f0a10050a080101c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f0600,409))) else (if page<67 then (0x2b4010602b1010602ad010602a81804031130060102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290070920050101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030131d802cb0711071819100f090140020e01910400,380) else (if page<68 then (0x200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302c3040216060111070201c0380601050c10070102b728070e03010f070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002b0250308043506010302bb0c0a02020212080202bc010602b9180403113001940700,419) else (0x2af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d09011010020101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a021e019001a8191f010314070902400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060102b93807030e1006014901e0011205071d04060e0c0b0102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b50103200103081808030140040401970400,422)))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then (0x1fe01180c1d23060101fc03041e1f210601400102040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be1801103001990600,359) else (0x21e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e0403112707014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b1d23019b0700,438)) else (if page<72 then (0x35b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c20030618070104111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e0110806050429070101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301202002019f0400,402) else (if page<73 then (0x80602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a40700,390) else (0x2ba010402ab09020308200202021e0202041c020201f8070315040301ff030213182006010c030507150c031808012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b1060502310a06020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0370303019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030c030c180419060201f8110106091711070230bb02c91f120707060101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020238060201a70400,407)))) else (if page<77 then (if page<75 then (0x40838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a0334050202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa02032d34a810030234aa010402b7010402a4070903025b34b202032d34b00203080103018901b532fa030402be010402ab010840040110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f80721012e060134e301032d34ba02032d34b8020310010334b109202001a90500,399) else (if page<76 then (0x1008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e0300709050102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070101ff05040118050301f00f090316021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b00900441a940202441a9302020e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc010414060210083801ad0400,411) else (0x1f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b80900060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a11070701210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c01b10400,441))) else (if page<78 then (0x1fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032001ba07003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d01b80700,474) else (if page<79 then (0x20010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe010504182001be0700,363) else (0x2b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c60800100102080102042001c50300,314))))) else (if page<86 then (if page<83 then (if page<81 then (0x100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa07092001c90500,334) else (if page<82 then (0x1e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502ac010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c01d10400,327) else (0x801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020401db0400,329))) else (if page<84 then (0x280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01e70200,313) else (if page<85 then (0x1d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028402910200,278) else (0x1bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d902b70200,278)))) else (if page<89 then (if page<87 then (0x18c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf02d90200,280) else (if page<88 then (0x194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f02fd0200,277) else (0x6401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f0200,230))) else (if page<90 then (0x4101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006703c90200,216) else (if page<91 then (0x2d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f10200,249) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c9020001e101012d01b602015901012b35c702002b359d02002b359b0200029034ef0200,113)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5848 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5848, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨274,0xdeb84001c00c105d8160082031,58,0x8b50f1e205238f80a581122d7a21987ab122b18002118af396142be0580049909391ade58bcb17162c2c54211c8ef0637180456dcac895232a38543c96a12b610ce2114419082f104419549af08c126384c6098b949b14e020cc00c0db82d5a5ab8b58083a1fc6340841c8836⟩,
⟨5848,0x1baad6388741e40e904001d80e006102c0104032005,14,0xadb150e180003ec6bd9291298a4fe469e96c41a045b08b6416d0⟩,
⟨5849,0xd402e01600a90530290122087,2,0x7ab0e1f⟩,
⟨5848,0x8003801820bb0500160082031,55,0x4f6ca3210d01e82387826a94c527f25b6069e96c12d7a2198b6c90b6296848ac42316592c2857c049909391ade536cb17962c2c54211c8ef12d4256c219c422084526bc2304985931c26304c5ca4d8a70106600606dc16ad2d5c5ac041d0fe3107220d8b6b8112⟩,
⟨3339,0x6ea81f20f207482a40e006a,3,0x343c6859294⟩,
⟨5850,0x1baad3604641e40e905d82000c205802080dc062019,13,0x8e70a2235f46858d0c10cc34ac96a12b610883408ada950d⟩,
⟨274,0x4001c00c105d8160082031,39,0x52b0a5e14b311c85b1469e96c42d825af4b6d04322b6a545c2f104d52a1a54288ff837e072641fc83a0c022db05b5c0890422106c2110422882f1182526c53808332d6020e86810839⟩,
⟨2102,0x2020f907483041780b70380160082031,5,0x8381a7e532c9ce8a66⟩,
⟨3074,0xdd503c01c00c105d8160082031,62,0x31895e72bb0563ca8e894611e45858b0995b52b622b28b6c8958180034249170d7d1c3e0ee86878d0e1a1821981fd8d2b2d7a5b0469e89a525a84ad843388451064208832a9318106636e0b5696ae2d6020e87f18d0229b635bc49c8932107020ec41b083910884d78533011211824c5ca4d8a70⟩,
⟨1585,0xd3603c01c00c105d8160082031,53,0x6312bce576047916162c265b649170e1f0774341c43303fb1a56269496a12b610ce20c832a9318106636e0b5696ae2d6020e87f1893912642304a87951c2a46564460015b72dae30084228d021ade20e041d8836107221109af0a6602244c5ca4d8a70⟩,
⟨1585,0x3c01c00c105d8160082031,25,0xd3e1af45b10b6096bd0c623000adb96d71804211468114db1ade20e041d8836107221109af0a6602244c5ca4d8a70⟩,
⟨399,0xd4d83801820bb03c0160082031,72,0x2d0c3c7c0c780cc1c8430f82d38b7a09aa20dc31b89c601f620a06640d1a27ea4a3466f09d52b965470a560da11b4c5b5c6bd0d7b134a4ad84338845106420bc32a88331b70006800c16ad2d5c5ac041d0fe329b635bc49914bd10702998b5f96c22d9020ec41b131726bc21109cf939e287e20e446408c72d885b0408906311182526c5380822⟩,
⟨399,0x69b41c00c105d8160082031,64,0xf361ea856709b00c8c30f826a8ac801f635a49fa928d19bc5664adf8da0295818dcad915b72d8a208c6000834031e231c46416c62d885b04b5e89a5108a20bc4110655106600606dc16ad2d5c5ac041d0fe31a045b08b640d6f12642304a5e8838107620d8422135e14cc4c5ca4d8a7010724e783188112⟩,
⟨274,0x1c00c105d8160082031,42,0x463922e02965b647308ea62c24578c94883ba10cc0fec0c7943f0c6224e4a6d8838107620d85330112107236e000c16ad2d5c5ac041d09a525a84ad87f18867108820889af08c126304c5ca4d8a70⟩,
⟨399,0x6eab6420f107482a40c2059,6,0x5750acb1af64a5493e9294⟩,
⟨1585,0x33a019806c02e01600ac054826410e010,5,0xe5007780ee8b5716b0⟩,
⟨1585,0xdd56c874d80f106082dc1600ac05481840b2010,20,0x273a49bc6bd852b0a54135431895f22c2e585873a018f263030687730dcf07745ab8b5816b7⟩,
⟨2099,0xdd5e7401e20c105f02f016e0a904c024411408703801a80c205902080dc062005,42,0x4e98c26185436846d3139e273e35bc8ef08482c5a585cb0a8e74156e2efc6af16c11af82b28033051e0a543d4c733063309aa41b44338a70108a20c832a931818345ac00348ee61c3e543cae596d7⟩,
⟨2100,0x33a00d806082dc1600ac054826410e010,8,0x1ca037b41de13181c3e0ee8b5716b0⟩,
⟨1585,0x69b01e20e006082ec082031,44,0x1ed0428cb0b8aca2db25b04618122e2d882f0431885180a3c148441984d51068387c1dd16ae1dcc0eacb58086607f6373c00c8d2b2d6e269496a12b61fc6219c422135e11824c7098c1317293629c060d0112⟩,
⟨399,0x6eab58e0f106082dc15209104381e00c2059,10,0x9379617273a39d0a6f0d7b031e5b4060d16c4⟩,
⟨2099,0x34db9d007883801820be05e02c01580a90438164082010,26,0xb6416c21af82b207a98e6620da5b5c0c785180a54387c26a83ba10680eac98c0c1a2d825af47731317293629c0b5716b0⟩,
⟨2102,0xdebe9b73a00f807883601820bb05b82a410e07802b015009004101b80c4032011,43,0x1d059a81f927be249c4241640232c384c77c8fae1c4e49f42d38ac818600224b610bbf1abc5378b640d7c134a3f8c4338a700caa4d7898e16c12d7a3b98a81027800d20228b58014f0a74543c00b8422⟩,
⟨2103,0xd9169b42000f9074036016e0b00548298114048,8,0x1f5c2b2093796c229bc5b20b6096bd⟩,
⟨2105,0x6c8c2000f906c032416e0b0054822810e078,4,0x1ae43ebc7138ee6⟩,
⟨2102,0xdebe9b73a00f106082ec16e0a904381840b204101b80c4032011,28,0x24383ea8a54926f157a20e441b8e9025284e7441b0e94029e146028f05210a5414e87f1886726164c7098c0c1a002e3b98211150f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2102,0x6eaf3a00f107003041760a90438184082031,52,0x166c2b20a118efc26e24dbc6d085c0188e2b8093785a721a043700ad815a02b229986f48f371e8257c8b0b0f5d25245a746fb8e241d8e3a4826a883611824c6060d16c12d7a005c77316b0106618c4089131c262e526c538135e10ce4ad8a8e16d7⟩,
⟨736,0x37579d007883801820bb054821c082031,58,0x6d309d317e24d906ca8bb71838456817882e000e42f505ec05a721a011940ad0d6f1bd23cdc7a090e82be45878b0b16121c483a4876504d51918323c28788362b965470b6b884510641954985931818345b04b5e80171dcc5ac0419863102244c7098b949b14e04d7843392b6⟩,
⟨2102,0xdd569b41e20e8070030417c0b205802b8152099048021c0b2041,45,0x104027c224a07098c30178a2b206038bf217b22ba86bd926f21a0448c5330f371e8243a0af9161e2c2c5848aef8f5d1bf23d0c7120e9211824c6060d16c41dcc4c5ca4d8a702d96323ca6f16c12d7a5b08b6416d0⟩,
⟨736,0x19d007883801820bb054821c082031,33,0x837273a35ec28c052a09aa20d864788232da00b8021108332d60269496a12b61fc6219c422135e26164c7060d01122d885b04b5e86311dcc4c5ca4d8a70⟩,
⟨2083,0x36460f907903c41d00d806082f816e0b205802a4114087,11,0x3a40a548e2324383d747d5161724de4e7498c0ee6⟩,
⟨2099,0x69bc1e20e006082f816e0b205802a411408704001c00b2020,27,0x19045bd8b3627c24f7c5db0e131f5c389c6180ac918082ba86be08232b225b5c69e16d029c05b20b610c8e2d805afc60d0ee6⟩,
⟨429,0x1ac9cd203c41d00da06c03241820b705802b81520a1044021c030010,16,0x2080448c0d684d307744f848518e130034005ca7016172bba58487ae8ee6⟩,
⟨2103,0xdd5eb2753b9ba13387f02000f107003441820bb05082000b605602780f8040010,24,0x13a636982589366291411ac1c80da1283415fc61285c617cc311c59b06490c822e18a9195912b965b5c6480bb6⟩,
⟨2103,0x6eaf593a9dcdd07f033010007883801a20c105d8284110087040016c0ac04101f0080030010,18,0x2d28de9020c134c59b03ba282a42a45bd8837262e526c53800172d625470b6b8c90⟩,
⟨2105,0x6c8f58e0fe07c03c810006e030816c07c037,7,0x272c6d309252d9e572cb6b96d0⟩,
⟨429,0x1b23d64e9b73740f807883a01c00d806082ec1600a9044021c10005b02b012008203e01e0080030010,40,0x1ad226cc6d092ec296020e469c12ea25d620dc56401ad23bc5a08b1695f22d325850b0a96162c263d7496a135e26384c60b6096bd1dcc4c5cb5894e0192030c046a88c1293629c06be16d0⟩,
⟨429,0x6c8f593a6d07c03c41c00c105d82c015208704001c00b204101f00f0040010,25,0x4d30774389070f81ad1a782fc8575052a1aa230186480d6029c03068b5896b410664c709859317293629c07f18d7c⟩,
⟨2103,0x6b2353616007883801a20c904001840b6020,6,0x3208b7a166a4f849ef8bb6⟩,
⟨2103,0x1ac8d4d88c036c16007883a01c00d806482f81700b7059029811008704001840b6020,8,0x21d0536c74c0e131ee420dc6181640⟩,
⟨2106,0x358e0f303c81840b4059,3,0x30886081482⟩,
⟨2290,0xd646a6f34819808e03c41a20c906082dc1100870308104030010,9,0x5a51bd204182698b3507744f7c8518017⟩,
⟨2343,0x1bd7d6469b73480f807883801820be05902c015208a04382000f206102c8104040010,39,0x4ba89cf93c11252529c8740f091c923a607810f7211e420e841b95f22c3c5858b0916852c803be47d70e2724fa2b20575052a11824c6060d16c12d7a3b9898b949b14e05470ac896c2⟩,
⟨3074,0x11803e01e40f107403601a00c906082f816e0b205802a410e037,19,0x4ba89cf93c11252529c8740f091c923a607810f7226303b987b08e272c805a14b090ef9⟩,
⟨3681,0x36a1b23d646a6f34824a07c03c81e20e806c03241820bb05b82c015208701b8080030010,42,0x2c4915905cc512403d0928125241002d290d008ca3b148918de91e6e3d0474904d3166a0ee89f093df21463008af915dd2c2c584877c8fae1c4e4b507f1935e26164c7098c00171dcc5470b6b96d0⟩,
⟨5848,0x36a1b230d484001ee0f207883a01a20bc05d82dc16008003c81a80d0038,22,0x964942a25e252d46790cce19be336c98d896912d435bc96a15b72dae5b40b3d16122d32584cb411614⟩,
⟨5848,0x36a1b23d646a6f3481a908003c81e20e806883041760b705802a410e08003c81a80d005b01c0080030010,22,0x178807a166a033c25f10a720f80ee82698ec52db04c2c00b951c2dae5b408ef162d2c2a4c7098c135e⟩,
⟨5850,0xda86c8f3740f607883b41d00d006082f816e0b205802b01520a1044021c10005b01f0080030010,30,0xa119016186c3c6083e047408e417801dd04b209aa134c72410e81d8a3b6498c16b12a465b5cb68161e2c245760b0995e72c2c3d747730d33⟩,
⟨5848,0x36a1b23d646a6f37410007903c41d00c105d82dc1600a9044021c10007903501a00b603e01c0080030010,24,0x296a529c4b514bf1ade5b6897512eb2db04778b41162d2c2e5850b0a8f5d256c4d78985931c26303b98b5896d0⟩,
⟨429,0xd91e9b41f00f107003041760b0054821c100070035016408203e01e00e0040010,35,0x134c1dd0e241c3e5b6046a8aec15be2b207308d3c1a36354462c0c8c0a1e249cb6101ad1af8230460d16c12d7a5ac4b5a083326384c2c98b949b14e03f8cb6b96d0⟩,
⟨429,0x6c8f4da0f107003041760b0054821c100070035016408203e01e00e0040010,17,0x10e81c463b787ad94db10464a500d68fe326164c7098c0c1a1dcc4c5ca4d8a70⟩,
⟨2083,0x1a9cd36e69015208904381840b2010,7,0x14602698ac8077438907138e1f⟩,
⟨2343,0x11803e41e40f106c030416e0a9,2,0x937939d⟩,
⟨3681,0x66e82380c1050826012206102d80f0030005,8,0x864033c25f05e020f841fcb5884d5⟩,
⟨399,0x6b1f3741c007883801820be05e02dc1600a904c021c100078030816c0b205001e0080030010,18,0x3248c24184c36846d3139e273e477873095912a385b5c0c783ba09a64c6000b96b1⟩,
⟨399,0xd916b1f3741a907883801820be05e02c015208804382000b204902080f0040010,38,0x2ad042e0b8c17802d281590774547023290742dae448c6f48f371e823a486bd818f15c42b4828c0aea26305b1000b96b1191e57c8b0b162d2c2a249cb0b94de18344c5ca4d8a70⟩,
⟨2102,0xd6469b73480f107403801a20c906082f81640b005702a410e06102c8104030010,17,0x16d7106c547026988f22d7a57c8b0b0f5d10465b087731317293629c01dd10a3⟩,
⟨399,0xd9169b73740f107403801820be05e02c81600ae054821c10005902080f0040010,33,0x1591106e5b5c5df8d7b0a3c1484295083618042b200c789272c3c585cb090f5d11824c6060d16c41dcc4c5ca4d8a7029bc208cb6116c8191e5b04b5e96b1⟩,
⟨399,0x7883801820bb054821c082031,40,0x15d435e856414ac24fa4a3c94a128d031e5b08a6f0c8f2d9006b41fd0d292d6820cc17009a525a83f8c4338844108a20c841788220caa4d78985931c262e526c53801122d885b04b5e8631⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨429,0x1b22d36e5244601a8078838016e0a902c8104074031,23,0x146056404d31f083dfc1dc96af2d620fe8b5a0f622d7e4a48b6114de191e5b2043396c12d7a5ac0b5716ad⟩,
⟨736,0x8c01f20f106c030416e0a9,4,0x24e0249c98c1691⟩,
⟨2099,0x1bab0e006a03300f106c030417c0bc05c02c015209904882000f2037,8,0x1a04247c7a3939e273e41d083c0f7f⟩,
⟨2099,0x1a6ed36e5244601c00d406601e20e006082f81780a902c8104074031,33,0xf841ec42b2094916c21918324028c852a09a620cc1dc96af2d620fe8b5a0867108a230498c16c12d7a5ac0b5716ad2da035f01700c1a035a4c5ca4d8a70⟩,
⟨399,0x3c41c00c105d82a4082031,37,0x16b107f2134c1c48f8b15923d88575052a1a78538c64716c0106635f017001ad2d5a58a8b0915ee1b7036c86db818f134a3f8c433884426bc4c7098b949b14e030680890631⟩,
⟨429,0x7883801820bb03c8104062011,43,0x3adc8ef01592a382354b6b8db82da05ab46180ac929c05b2026a96ae18082ba829516c22d603238b5f80130dd020a01fa83f207d810884d28fe310ce20c8417935e11824c7098c1317293629c0089018f⟩,
⟨2099,0x69bc1fc0fc07883801700b0050026412208704001e40b2037,9,0xdd8159234085750920191c30686c18e1e⟩,
⟨2102,0x87439019007903c41b00c90580280122087,2,0x73693f9⟩,
⟨2103,0x69b42020f106403040f206102c80f8078037,7,0x2354b680c062d905b085640aea⟩,
⟨2103,0x69b42020f1070032018207902c80f8078037,10,0x56f88d515905b40b610c8f192020dcb6096bd⟩,
⟨2099,0x197607883801820bb04c81e4082031,40,0x1cda4fe4a6d8837109020a4419963e2bcc4e789cf95f32be257b86eb8f411c3c3a4883a0db807745ab44d28fe310ce2114419082f26bc230498e1318262e526c5380c1a022418c40c781ad⟩,
⟨2103,0x1a9d07883801a20c904001840b6020,11,0x19045bd8b3627c24f7c5db15912dae5b40b6416c2⟩,
⟨2105,0x1ac7d3784001e20d8068032417c0b805b82c816009904382000f206102d80f8078037,30,0x6b489b31b424bb0a5108391dfe34e0a2592ea25d64340b420f372c7e58ecb1195f31da4384c7128e921b06538061816d02d905b08b5f93fc⟩,
⟨2099,0x7883801820bb04c81e4082031,48,0x2d621e28b5787310e660ee41ce90782c5436e06d90839106e2354b680ac92d90301057516c2191c5afc41496b02d5c20cc4d28fe310ce2114419082f0caa4d78460930b26384c6098b949b14e0306808916c12d7a18c40c781ad⟩,
⟨2105,0x69bc4ce10006082f81780b0054026011408604001e40c203e01e00e0030010,27,0x1ddc2d68728097a1784b58907c20fe134c8ef03b92d5a58a82650db81b644c6098b84d42a38548cadb96d72da05b20b6116bf⟩,
⟨2290,0x19bb0540104074031,4,0xf141cc43998728⟩,
⟨429,0x7883801820bb03c8104062018,49,0x162f23bc384c73083b60774134c00b88392a382354b6b883727f85b406180ac929c05b206020aea2d843238b5f88292d6013547f18867108a20c841788220caa4d78460931c26304c5ca4d8a7018340448b5888f2031e26940d68833⟩,
⟨429,0x3c41c00c105d81e4082031,22,0x27c96d71a363544b680c5318b0323027b05100a1e14a80d689a5293629c060d01122d825af4318818f⟩,
⟨2099,0x1e20d806082ec16e0a804301e0082031,17,0x1332298c4e746be14e02d905b08b5f88292d605ab8b5696911b7036dc4d28fe3⟩,
⟨2105,0x33a20a802080e8062011,4,0xdd00fd41f903ec⟩,
⟨2343,0x34df9bacbb88743e011c07c83c81e20e806082f816e0b20580284132087030816408203c,20,0x15924b805708b360864041806614a20bc016947481123223a3a4860d16b1002e4e74b5f96ae⟩,
⟨2103,0xd91e9bc2000f907903c41c00be05b82c81600870400164040019,22,0xa548e902782388c7810e1425d420dc6180ac90a48146064716c22d7e58f8b41968f26645320b600c1a⟩,
⟨2343,0x34df9bacbb88743e011c07c83c81e20e806082f816e0b2058028410e06102c8104078018,3,0x134c49396b1⟩,
⟨3074,0x69bf3741c808e03c41d00c1050824410e06102c8104078018,15,0x384071010a3166c2b240830ae1097c398483e107418345ac400b96bf⟩,
⟨2103,0xd91e9bc1f20f207883801820be05e02c815008702c8104074031,43,0x52889b78e901b42311c749015b02b41354b58083907743008493883723bc5a0cb1f16992c5e5a3cb46968c2d224cc8a640c8e2d80219c422882f0caa4c6098b949b14e030684790017273a5470b6b96d0⟩,
⟨2343,0x33a010006c030417c0b70580264122087,4,0x1bae38781de0422⟩,
⟨2103,0x6c8c1f20f207883801820be05e02c815008702c8104074031,22,0x9a3168e298a4cd4b16162a108e47788368927105020a441b886726304c5ca4d8a7018345b5cb68139d⟩,
⟨2103,0x36460f1070030417c0bc05902a010e07802c8104074031,18,0x8369076105020a48f294aa29b65368a6014b7106e4e74b6b8d7c2da0219c5380c1a⟩,
⟨3074,0xce80304142091030816c07c03c01b8080032014,12,0x2a3a54582358602086412402ad05e2072641fcb580422⟩,
⟨3544,0x3645a6dce804001e20c105f02f016e0b0048821c0c205901f00f006e020,23,0x39b89fc962e2c5447786010ac8177e032c28c051e0a42135449393181834005ca6f16c12d7a5b08b6416b0⟩,
⟨3681,0x3757b7cd916b1f34426707f03f013008a04001840b204101f00f0040005,23,0x332048e8cdc13a626b06130c2a184834685df84290196147831984d511825b106d08da62a1e5710ae596d7⟩,
⟨399,0x1e20e006082ec082031,69,0x3470bc42b885690e3e06fa2b200d2083612724f64af308482d165900af895ee02fa3d0470f0e921cc25644a91951c2dae36846bd8d7a273c4e749cf8a661bb05ac041408292d7e5b08a6f0c8f2d9020dc00d0017106606b40c796c42d825af431889a51fc6219c4228832105e19549af08c126164c7098c1317293629c060d0112⟩,
⟨429,0x1bab08083e418208003b01840b603e,9,0x9d3184c30a86d08da627404e84ae596d7⟩,
⟨1585,0x1babdbeec8b4db9d008083801820be05e026412208702d8164082031,38,0x9e008461ed83af47248ac81e562ba83270d7a035a30c0433884510641954b6116c8191e5378b6096bd2b225b5caf3163e2be235bc42415f31e823a4870f0c1a14cc4c5ca4d8a70⟩,
⟨1585,0x69b73a010107803801820be05e02641220870380164082031,41,0xd1119c627544e30da616f44e846eb0dd91a9a2b206038ae20c6235bc42415f31e823878749084510644c5ca4d8a7018345b08b640c8f1a7c5b106a88d5e29bc34fcae596d71a7a5b04b5e8a66⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1065,0x34db9d008083c01c00c105f02f012208a0380164082031,45,0xcc80190344448e887b085236846d301ad27404e845df8d4d01961478295063309aa18c44228832105e208832a88c1262e526c5380c8f1a7c5b106a88d5e29bc34fc00c0db82d5a5ab8b58150f2dae34f4b6096bd⟩,
⟨1585,0x1c00c105d82a0082031,52,0x268c4ffcb4713352c5e58b0b150ac81a9a211c8ef05180a5441b426a8927085236e0b6b8d3e2d5a3578a6f0c8f1a7a5b10b5716c12d605af4414082910cc269496a12b61fc6219c9af131c26304c5ca4d8a7018340448b5f96c22d9034fc0c78844⟩,
⟨2099,0x1bd7d4e67404940c805082600c205902080e806e031,6,0x564051807f613541d396b0⟩,
⟨2099,0x1ac708003e41e00c105d82dc15206102c810406e031,39,0x4a687ae8d11104634a41fd16b710663b8877311de1d9036dcb1796172c4649bc93509a51fc6219c538135e26384c6060d16b12d685afcb6116c82d885b5c69e8d511abc537869f8844⟩,
⟨2103,0x36fdb210b003c81c00da06082ec1300790240104062018,33,0x64e1dbe3b9868403ba159036e069483fa2d6e5ab4b5804d309aa26947f18867108a195498b949b14e0306808916b12d685afcb6116c81a7e063c4220631⟩,
⟨2118,0x6dfb6439d10b004701e40e006082ec13206102d8120082031,44,0xb4a16c42f003ba176c448c0ac90741d363b7c7518ee6002e57c86d916162c243d8c7c58d081a222b2069483fa2d6e26947f18867108a4c5ca4d8a7018340448b5896b42d7e5b08b640d3f031e21103188c30⟩,
⟨2099,0xd6384001c00c105d8184082031,36,0x1d4205646dc00182d5a5ab8b580846106e30c0575052a180e35e841995912a383544b6b8d3e1abc537869e96c41fc6219c460931c262e526c53801121a7e063c4220631⟩,
⟨2099,0x4001c00c105d8184082031,45,0xd0e2dae14948368c0223bc1c605650e1f019614ac28c03ba09aa5ab841a0ee62d600fec6e780191a565adcb5e96c11066269495b0867108820c8417865526bc230498e1318262e526c5380c1a0224063c3c08631⟩,
⟨1581,0x2000e006082ec082031,19,0x547031696d72d7a3540b608d3e18b232346478c931066195460d01121a7e063c4220631⟩,
⟨2099,0x1b2207003601820a90300104074031,11,0xeac1fd96b72d7a5b0462e8c8f10ce4c5ca4d8a70⟩,
⟨1282,0x37afac608083c01c00c105802a412208a04001c00c205902080f8040019,37,0x64916902e206d08da627404e846838d0e0a4a190459b8bb61e52140828095912a462304b5b8d2b0a542df07360a661ec0387c56505180a563b986e796bd2d824c5ca4d8a70⟩,
⟨1282,0x358c0e006082ec082031,62,0x90414e7255439a842416792c8058485e4125d1dc44e8091716ca0e6035f468716d70a043d805650e1f0a56146028f05210a540ee826a96ae10683b9868996b007f6373c69596b72d7a5b0495b0fe310ce2114419065526bc4c7098b949b14e01e04533062d106618c469f818f1088306808909a5⟩,
⟨1065,0x67401c00c105d8104062010,60,0x196803207ad091d10f635bc6d08da6035a4e809d08bbf1a0e34ac065851e0a5410a470f863309aa0ee841a12b610ce2114419082f104419549af08c1263818b44198c1a02242694b620d511abc537869f950f2dae34f42810844031e00607730db82d5a5ab8b580fe30c624c5ca4d8a70⟩,
⟨2100,0x1babdbeec8b58f9a2133840418209804502000c205901f00e0040011,22,0x25881ad00702efc6a682780a3c14a831984d511820b6cb5f96c22d9053786af150f2dae0060b5696ae⟩,
⟨1065,0x33a00e006082ec082031,33,0xf411bda3a487120834085236e0b5696ae2d603f8c43388451064208832a9317293629c0533062d106618c469f8c1a0224269469e8d3e2d8814080c78844⟩,
⟨2118,0xd4e69b41820b705802a414009904381840b2010,8,0x1e8237b4749082318345ac4b5a16bf⟩,
⟨2118,0x36fdb21d4e69b44940f206082dc1600a9050026411407003501840b2010,18,0x5750d0615903d886d68f7f077258486dc0db21b6e211898c0c1a2d5e5ac4b5a16bf⟩,
⟨2119,0x1b7eda76c87539a6d07902dc1600a904c022810c07003501840b2010,17,0xf841ec62b2068305180a54134c1dc96ad2c2436e06d90db72d5e5ac4b5a16bf⟩,
⟨3681,0xd6384041e00c105b82c01520a604402000e006a030816407c03c01c00dc032005,26,0x65a00c81eb4247443d8d6f1b4236980d693a027422efc6a680cb0a3c14842950c1a1a7c5b10b6b8d3d1aa23578a6f0d3f⟩,
⟨3127,0x1bab12507e02020f907403601820a904001840b603e,11,0x35b49440c371ade309061501ad1b4c4e846d093a0⟩,
⟨3806,0x1babda76c8b58fa6d12504041f20e006082c01520a0048822010e080030816407c020,31,0x19245a40b3a17102cd45bd0e6a1cd82b205710c372d1e58fcaf396152c2c3d8c6d08da625344e809d0931729363068b6116c82d885644b6b96bd⟩,
⟨274,0xe006082ec082031,54,0x41b8c3015d4301c6bd0ede0774134c73088231dcc005c42388461a1a34a41fd16b7085256446a896d71a7c3578a6f0d3d2d8814084198a660c5a18c4b5896b42d7e5b08b640d3f031e306808913171182526c32a8822105e20c84228a70134a3f8c4338844⟩,
⟨399,0x1b2207003601760a90308164082031,78,0x4e30da619c617c899c8d6f1c72164087410441b5804187490ea322663d8477315cb2a384c5c46096d7166a50486838d0d1a7a2de8a1310a0214639f870996401c5c44bc2688d080a642b2070f8db8003030846038ae207745ab46178d2907f44a84b5a16bf1aa25b086af14de2d90269496a12b61fc6219c422136526d045e88be917c22cc5b10b6096bd2d524e480891369⟩,
⟨1065,0x14007c83c81d00da06c030017c0b705802a4132087040010407c03c,8,0xd1418d475908cb1ec437e84498e24⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1282,0x1b7ed91e9073fa0fc07d03c81e20e806d03601800b605802a413208704001840b405902080f8074020,20,0x27ce384cb0b8ac91d982b8468d888414a0232c31e863527245540b6b89bb1b425b407121317⟩,
⟨1282,0x6dfb647a41cfe84041f40f907903c41b40d806002f81600a904c821c0c205a02c810407c03a,17,0xe021d643abc755868a0a0410a471215502dae49d494a0dac13763684a6b16d0⟩,
⟨1581,0x36fdb2308083e41e40f106c03001760b005482640c205a02c810407c010,36,0x1e6a49306e48ac91eba3d885708f7f254258401dc96ad2c2459006db0db81b6436dc28109a51fc64d948be917c2d6c4a889b412d4256c46342c311660a9c46889c91294⟩,
⟨1585,0x65dc4960bb04c01840b4059,11,0x5b0829216bf099e4a8496a12b6234416188b3054e⟩,
⟨2099,0x1a6f07c83c81e20da06c02c015209104381840b4059,11,0x384cb0b90a31c002b24b610ae12d7e49d494a0e1f⟩,
⟨1581,0x1b7ed9184041f20f207883601800bb05802a40c205a02c810407c010,21,0x6350a0e19ac26896b4106636e01dd16ad0c6218b47f1936527245540b6b8dac13763684a6b16d0⟩,
⟨1282,0x6dfb64610107c83c81b00c005d82a40c205a02c810407c031,32,0xa0436e026896ad0a0e4d9c31a83f907ba18b44d28fe310ce4d948be917c22cc5ad8951136827244b5095b15502dae36b04dd8da129ac34fc42216d0⟩,
⟨1581,0xdd5892c1f80bb04001fc0b6031,12,0xf141ea83e80c360b0416002bf8c2f134a1538ae596d7⟩,
⟨2103,0x66ec4960f907903c41b00bb05481840b405902080d806202e,29,0xf62071258486dc0db21de859009f38fb20a482b24b610ae12d7e1f001fc96b52d685acc4d292d41fc6219c9b2917d22cc49d494a08c1⟩,
⟨1282,0x1b7ed9184041f20f206c03001760a90308164082031,41,0x790f160bc041980cc02fc36e000c05c92d5a17802c81367106e17e846e86530f9a140831689bb1b4c3684a6b94d61b5826947f1886726ca4da08d1058622cc15389c90d3f10885470b6b96d0⟩,
⟨2103,0x10007c83c81e20d806002dc152087,2,0x77c126f⟩,
⟨2118,0x19bb08003c81b40d805c02c015208a03c01840b4059,10,0xb488fb21a2c2b24b610ae12d7e5ad469416b4⟩,
⟨2119,0xd91e6e84620f907903801760a90308164082031,30,0x6098eab07f43eb882f83ba1dce39cca54921c1f54582cb0b89a510ce4da08d1058622cc153893a92941a7e21106dc16ad26ce4e480890fe3⟩,
⟨3806,0x1b2311804001f20f207403681b00a9,9,0x144928d25178a54946e26924a18b489275⟩,
⟨2118,0x4001e40e006c02ec1520780308164082031,28,0x77439cc61614a9108c0fe490e08471f5436dcb0b8ede134a3f8c4339365234416188b3054e2724044893a92941af834fc0c78844⟩,
⟨1282,0x1e40e006c02ec1520780308164082031,13,0xa3f1aa2369828114d729ac211808916d01a7e21106be018f⟩,
⟨1282,0xe006c02ec1520780308164082031,42,0x7760ac01cde2b9c41183ba2c7c58c46db9617185e5ac41fd12a12d1e5a34b4896b52d8452a894394df29c05300a5b8502252835f04d292d4256c3f8c9b416c12d7a5aa49c9011226d234fc0c78844⟩,
⟨2083,0x4960f305d81e40c2059,8,0x185e5ad441d14df2d825af4b549369⟩,
⟨2118,0x66e84960f106c02ec1520790308164082031,27,0x428c7098e2e24fa2b201dd0e242d840fe86dc112f180c3010b5684d1185e4d9c4d28fe310ce4d94b54936926d014a85750823⟩,
⟨399,0x7003601760a90308164082031,37,0xe2e225e384c25f10a31b7017841dd16ad076c15b061605c827fc2b2460203f92d6a5ad0423082315d414a82810d3f031e26947f1886710884d948d1058622cc15389c90112⟩,
⟨1282,0xda86c8f5e9ac70e403c41d00d80648244110087,2,0x8518e15⟩,
⟨1065,0xd3767f42800f907903a01b40d806002f81600a904c821c10004101f00f0074020,5,0x8cb110818d42149392⟩,
⟨399,0x3801b00bb0548164082031,65,0x8931176237421489bb1b4c3684a6b94d61b584a2c62d8adf15901408345168f2c7e3ac0b0a96161d98134428795501c3e36e060e0d1b1a785b5c1dd16ad185e354469f96d02d8434a41fd12a12d6831606460c8f192032380c789a525a84ad87f1886710884d948be11662d6c4da0b6096bd2d524e480891369⟩,
⟨1065,0x34dd9d1074036017c0a904c822010e036,2,0x44988bb⟩,
⟨2118,0x6b1c4961f807883801b00a903501800b004902080fc06e031,13,0x128a29ae316c6d308e211ba20c4b680c8f1a36354462c0c8c⟩,
⟨2119,0x36a1b23d7a6b1c3f00ff07c83c41b00a9,2,0xa6b928b⟩,
⟨2119,0x24b07f83c41d00e006c02ec1600a904881800b0041,56,0x26363b1498b90af25dc368452d0dac11c4316c423917a22f65b4089796992c265a3cb0a96822c282b20281163f2c2c3b3060e0c2f26ca346c6a88c58191834a464796c12d7a5aa49b496c2192010a4268850f2d68387c6dc16ad25424ad896a0fe3191c45f08b31368⟩,
⟨3781,0xd9181fc0f206a02c0124082037,2,0x52d88e2⟩,
⟨2118,0x3801b00bb0548180082031,64,0x1376368431a94d61b584a2c62d8ec51b4c211c42308cb08522b20281068a2d1e58fc75816152c2c3b30268850f2aa0387c6dc0c1c1a3634f0b6b83ba2d5a30bc6a88d3f2da05b0869483fa25425ad062c0c8c191e324064709a525a84ad87f1886710884d949b4117c22cc5b04b5e96a9272404489b4818f⟩,
⟨2119,0x337424b05d8184082021,3,0x16402f285b6⟩,
⟨4701,0x36479ba07883801b00c005d82e00fe0780308160082037,25,0x1373188e35d432594d629d018106d08590137616f031a884722fa45ec8b313922aa05644b6b96d0149a35f046588dd⟩,
⟨4747,0xd9183c41c00d806002ec1600a904c821c0fe0780308160082037,26,0x4dd8da10c6a535834513431d603b30a6f96b524ba237446593652d825af4b54939226d25540b6b96d0149a49d494a0d7c⟩,
⟨4747,0xd9183801b00bb054826410e07f03c01a8082031,52,0x17ea2fbc323816d15aa2b246110e130c5a368485714d620be1a28b0513431d60585cb0b0e001a36538cb6116c02d7e10a4460928b1c48219c9b29368234416182a7117d22f845989c90112031e5644b6b96d0149a211893a92941af834fc4220017⟩,
⟨5848,0x36a1b23133092c3500e807002ec1700b0054821c0fe07d0308160082020,26,0x9508ac907742b5420e864717102df459c0a2c19b8333870f921c1de4380476e92d4256c45f48b315912b885b5cb680a4d⟩,
⟨5850,0x1a6e12586d82300bb05c02a413008702c010406c020,16,0x964109028380cf115c3b9826896b111765ad09b411a222f445f08b30017⟩,
⟨5851,0x13307201f40f207883a01b40d806482c0152087,2,0x9f38ef4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5848,0xda86c8f5ec24b07c83c41c00d805d82c015209804381fc0fa06102c010406c020,32,0x17ea2fbc323816d15aa2b24b6d96c22d7e5b68b1f961e2c2c5848b6c14df26ca45f48b316c12d7a5aa49b4950f2b225b5cb680a4d24ea4a5000b88c1⟩,
⟨5848,0x36460fc07c83801b00bb054826010e07f02080d8062020,33,0x4970b2018d421202b10a0e033c26896b12d6a5b6061109bb0c5a36847f1886726ca4688166854e272404480c78d3f1088543caa816d72da029344230017⟩,
⟨5848,0x1b2307003601760a904c021c0fe07802080d8062020,28,0x174e504832586462840311c9ba93731aea5358a7416d8118245f48bd9166272404480c78d3f10885644b6b96d0149a211893a8d7c⟩,
⟨2103,0xd9183801b00bb054826010e07f03c0104062020,45,0x646188e2b5498b9373159220dc6ba8ef629ac53a0b610da129be5afc4dd96b52d6818d492e88dd11965b60433936522fa45ec8b316c12d7a5aa49c9011226d2063c69f88442aa05644b6b96d0149a211893a8d7c⟩,
⟨4747,0x6c8c1c00d805d82a410e07f03c01a8082031,14,0x25f05e109de17942db0837251646882c311660a9c4e480890846⟩,
⟨5848,0x32ee09e04e0184082021,4,0xbc216942f285b6⟩,
⟨5852,0x1bd7d7b69bf2ee22807d03e41c00c004f02700fe07d030816008201f,25,0xac922762b5459b0bd51182133c5a40bdf188e232c28386470c9618d430205fa27245540ac88a4d2d845afc4dd96d8⟩,
⟨5852,0x36460f907003601760a904301fc082031,55,0x4d20927922d1b923d607ae8f621efe133c15885a50bc25b706d083b929ac30881fc8ede18584a849b392872c205ab4b0916911b6c36e06da8db21b6e269496a12b61fc6219c9b282cd22fa46342c311660a9c46889c90112031e2118b6b96d024ea4a5069f8844⟩,
⟨2103,0x1b2307003601760a903f81e0082031,34,0x4498a3d0f8020dc2f0125d108e1e842fd8d280fc01ee094596dc252849d46be12d4256c4da02c3054e22f845989c90112031e211869f88442a1e5b5cb680da7⟩,
⟨4747,0xd91892c1fc0d805d82a413208703c81c00d6041,15,0x224c3e00d3c0f4223e069687e00f704b5095b136822f84598b680e24⟩,
⟨3786,0x3647ac707883801b40d806002f816e0b0054826410e08003f81e40b0041,22,0x345063d1d60258846e8eca124a22989490ec71d2437dc77316cf2aa056dcb6b96d01b4e360c4b68e24⟩,
⟨5852,0x1b2305b02000fe0790350160082037,14,0x35b88820dbc2558474892311ca2374aa195b72dae5b406d3896d⟩,
⟨5853,0x1b23ce889984960fa07883a01b40d805f02c015209904382000f206a0308160082036,20,0x2d4288c56a8cf715925b6cb1f96161c00538cb6116c02d7e10a4ab096d72da0005c8978e24⟩,
⟨3786,0x6c8c1c00d806002ec1600a904c821c0fe07903801840b0041,23,0x5b0069e08842dba5b7098b8eca251626949b2917d22f84598b5b13682d825af4b54939226d234fc6d38a4d⟩,
⟨4747,0xd9182000fe07903501a00b0038,7,0x337c678895c180056dcb6b96d0⟩,
⟨5854,0x1b23d3783e81e20e807003681b00c005b02c015c0a904f027013008703f81e40d406102c010406c01e,31,0x1f00b5986100bc027000ab865e12ac399867211101dce582076f8ef527ce33dc9458d1b2a1e5540adb96d72da029344b685e1002e4c5ca7196c0⟩,
⟨5854,0x1b2307003601800bb05b02c015208703f81e40e006102c010406c01e,22,0x3e007a10fc01ee0b6f0d3c2d8022104d292d4256c4d948d105860a9c45f48b316b626d04e4869f8eca⟩,
⟨5854,0xd9183801b00c005d82d81600a904381fc0f2070030816008201e,6,0xb6e08f82dbc5b406d38a4d⟩,
⟨5855,0x36460fa03f81e40d206102c0104074037,22,0xadd0980177627605f18bf5184c33a04ab09ca1246244c47288dd2b96369c4b095b72dae5b40526896d⟩,
⟨5856,0x334809c04c0184082021,3,0x12f827785b6⟩,
⟨5857,0x358f9bb13303e81e20da06c02c01520a604381e40d4069,7,0x3b7c9f394df19ee5ad4b5a0d02⟩,
⟨5858,0x1b2312583c41b00bb05b82c015209804381fc0f206a030816008201e,38,0xb0f1612115c39d02590a3e08ce13442f005902dc22304b6f8d02251626947f1936522f445f48be16c12d7a5aa49b4950f2dae5b40526896d24d63b98b7005e10b0c45982a711a2⟩,
⟨5854,0x6c8c1c00d806002ec1600a904381fc0f2070030816008201e,23,0x2f00b6100da2d7e13442c80c2f17ee34a46940d1f1a3a5b88b6f0eca002e4da09c90d3f2dae5b406d38a4d⟩,
⟨5854,0x1b2307003601760a903f810406201e,54,0x7b107c01f08184067b96df1a780ee4a6f85bc12c85b001fc96b51a505acc2d296d818584a849b396ad2c2436e06d90db72dbc17844d292d4256c3f8c433884422fa46342c311660a9c4688b6096bd2d524e480891369031e5540b6b96d0149a21184b68837⟩,
⟨5858,0x12583d81760a904b021806c02c,13,0x8b324d61e589b396ad2c4236e06da89a51fc645e88be1166⟩,
⟨5859,0x1ec0e805f02dc1640b0054822010e036,6,0xb0a96211eba2290773126b⟩,
⟨2103,0xd9183801b00bb05481fc082031,77,0xe421c720ee8a550cf726ce22103cb16e30550008400b96e2063c53d0add84b213000d084e90379170650985be8b38083a2a3866f08c11ade340865e08e516781eb84dd86ae08c0258894589ca0c8e192c31a863d0bf618102b605fa0bca16d0b6f096112da20dc5268da7134a219c2a7117a22fa45f08b316b626d04e48089018f108c548caa815912b6e572cb6b96d0⟩,
⟨5854,0x364624b06c02ec16c0a904381e40cc06102080d806202c,33,0xee71dbe339067b90ae1a3625901dd03f50fc030bc9b387c00f2c1e8496a12b610ce4d948be91661a7e25b4525931729c634f0b600884134a5ad89b40844⟩,
⟨5854,0x364624b06c02ec16c0a904381e40cc06102c010406c031,29,0xedf27ce33dc773895c19c8337c68d87b82dbc219c9b2917d22cc34fcadb96d72da025b4525931729c634f0b600884134a5ad89b40844⟩,
⟨5854,0x364624b07f83601760b6054821c0f206102c010406c031,39,0x510c9de12f125da5a0c906169b2d344dd4a5a921c29b035b4a548a3212ac33c866816de1a78538cb600884134a219c8be917b22cc5ad89b40d3f10882584adb96d72da0292c4b69317⟩,
⟨5858,0x6c8f4de26607f83f41f40f107403601600a904501e40d4069,5,0x12ee1f684f9c67b96c0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1178,0x6c8c1fe0d806002ec16c0a903c819c0c205802080dc062005,58,0xb4192eb2d3650c89b91426188e2ce485702f0020c0cc41dd05900c1e0fe895096b42dc4194c24d06b729b011e06b688821380118c36f0a32123825584860ceb19a0269496a12b61fc6219c9b4117d22f645989c90d3f2a38550caa809612b6e5b5cb68096d262e23c05258844⟩,
⟨5858,0x1b23d3687c41d00e406c03401600a9048822810e048,8,0x29c052a4b610e731590585c7da1685⟩,
⟨5860,0xd91ebdb5361f007f83f41e20e806802c012207403081600ac005,10,0xbc0b351792538084b92ec29b05b04b6b96d0⟩,
⟨1178,0x3647a6e06c03001760b6054821c0fc0790308160082031,54,0x2f905900c6a17244dd897b1b425b90b71090819a233784b110ae184423884748cbc19be0ee84238c2f1a520fe895096b4134a4b5095b0fe310ce4d949b4117d22cc5af4b5493691a7e55404b095b72dae25b498b88f01496211024d16de2724005c6d316d0⟩,
⟨5858,0xd91eb241f80790308160082037,17,0xcd1136023a45f309051376336c5288da1146457104b095b72dae5b40525896d⟩,
⟨5860,0x1b23d37892c1fe0f107403601a00bb05802a410e0790308160082037,24,0x1c00389089784d11a5023880330ac92c2e3ed0b4292ee1fc60b342a7150f2dae5b4052580172d805b88b6116bf⟩,
⟨1178,0x36460e006c02ec16c0a904381e4082031,45,0x105f2c143ac0b0b0e001c4844bc2688d2811c4019856493e7215e5b90b7114e32d845b00b5f849a11e05b7898b886726ca468816685860a9c45f48b313920224063c69f88442a1e5b5c6d308372da0292c4230017⟩,
⟨2609,0xdd5892c1fe0f107403801760b705802a40f206b03081600a0041,27,0x3ea851894b924383f1c32314d82d7e211c5288d291a504b507f1936822f445f48be117b22cc56444b095b72dae292c4b6926b⟩,
⟨5854,0xd3783fc1fa0fa07883a017c0bc05b82c81600a904501e40d4069,11,0x4dd4b4e94b529723ec868d8fc719ee5b0093594d8⟩,
⟨5854,0x1b2307e83a01c00d806882ec15208703c81a4082031,47,0x4c6c9c012a42d325a78b0b96132c24313c62390a71ce8191c32303ba108e0fe895096b42dbc53604d292d4256c3f8c9b4117a22fa45f08bd91662b225b5c5258a31176c12686d308371a7e2110b680846031e4e480890867⟩,
⟨2609,0x6c8c1c00d806882ec15208703c810406e031,40,0x2b742eec4be0116120a26ec6688cdb023e368451916de11d228c42be8bb6134a219c2a71392022434fcac895c41b4c20dc4b0896d002e23c0422094010f41268adb96d72da0292c423018f⟩,
⟨5854,0x1bd7133830010007d03c8160082020,7,0x278c31a8a3b13765540adb896d⟩,
⟨2609,0x36460e006c02ec15208703c810406e031,44,0x23224a90a2e92ec212e53606d096de2d045978b0b96142c2639d01dd084707f44a84b5a16e41462250047809a525a84ad8433936526d046888bd9166272404480c78d3f10885b5c6d308372da0292c423049a⟩,
⟨5853,0xd91e9bb37424b07403601760b7054821c0f206102c010406c031,25,0x161e2c245b6873a16dd077434a41fd09a510ce4d949b4117d22f8459869f88442a1e5b5cb680a4b24d623049b38847⟩,
⟨5860,0x1b23cdd092c1fe0fd07403601760b7054821c0f206102c010406c031,22,0xb4d1375246252d4a5c94b129c63f1cb6016dd1fc6219c8bd117d22f845ec8b3126b1dcc536069f8844⟩,
⟨5860,0xd91e6e84960ff07e83601760b7054821c0f206102c010406c031,27,0x2fe066f8bc91a5a52a44ae0c00129434f0947928d1a045b906110c2f26ca5b04b5e96a926d234fc42215b72dae5b404b68a4b⟩,
⟨5857,0x3647ac7cdd892c1f40da06c02f816e0b2054827813808703c81c00c205802080e806c031,22,0x70f83ba2dc630b06b78964180034f0b7096c007f234a0b5a08671a7e56dcb6b96d012da292c77308c1⟩,
⟨1178,0x1b2307003601760a904381e4082031,43,0x2b2471396dd2dc634086b7895c1476336c4a28da114645b90b708a3109342694433884426ca46882c3054e22f445f48be11662d825af4b54939202244da46d3083712c256dcb6b96d0149621180c7896d⟩,
⟨1178,0xd9183801b00bb05481e4082031,48,0x249837247ae8f621e6a3e1069e03b929be33dc4b216c007f25ad46940c2c25424d9cb0816ad2c2459006db0db81b6436dc24d0a4b12da269496a12b61fc6219c8c6858622cc15388d116c12d7a5aa49c9011226d2211869f8844⟩,
⟨2609,0xcdd83801b00bb05481e0082031,40,0x24705304a5814aa1c54389890e0e001f5636dcb4613431dbc4d2ca6b92751b4c340c6be08371a7e5b40b6416c229be3570b5f96b51a505ad07f1886710884d94b6096bd2d524e480891369⟩,
⟨5853,0x1b22d6384001fe0f907883a01b40d806802c0152088,7,0x5294b478f6626884b9893a94de⟩,
⟨5857,0x9984961f008003fc1f40f107403941a00b0,6,0xa1314122864508497592ea⟩,
⟨5860,0x1a9ccdd099849611808003fc1e20e807283601a00bb05802a40c2041,19,0x1344033112f15903ea87da16852dc24870b549369059a15388be916600305ab49b38fe3⟩,
⟨5853,0xd9166e84cc24b08003fc1e20e806c02ec1600a904881e00c2041,33,0x16822c284bac73994be29565b90a8796d71a3435ec6bd16dd26ca5b10a6f16c12d7a5aa49b48d292d7e5b08b6413681c3e36e0b5693671fc642b88be9166⟩,
⟨5860,0x4cc24b0b004701f40e004001f40c2058020808003a005,6,0x5d3864b0c8c2ce02e48106⟩,
⟨5861,0x35eda6dcdd05e02020e106d036413c09c0380104062021,20,0x128a28c8564149d1aae5b086be0d3f229045288a7914e228819a03288dac2d825af460d1474⟩,
⟨5862,0x6c8f4dd9fd12585e01fc0fc05f02c81600a9044021c100079035016008203a,11,0x5b8c6810d6f11084a2c51d89151b4c3684b68096d⟩,
⟨5863,0xd4e66e849617808c03f81f80e106c82ec15208003c8104062020,30,0x760ac809a232208a716e61c3e0ee869483fa2d7e2694433936522f445f08b316b626d05b04b5e96a926d2306865900181b705ab49b38fe3⟩,
⟨5863,0x66e849617808c03f81f80e106c82ec15208003c8104062020,31,0x5b981540ac90076251452884d114645b408a78c892d905b08b73896112da2694433936522f445f08b316b626d0306865900181b705ab49b38fe3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5864,0x1b22cdd092c2300e106c82ec082020,22,0x13e803b0a0e2b2026896c219104538b641365059a1538b6096bd2d524da460d0cb200305ab49b38fe3⟩,
⟨5861,0x37af9ba12584041c20d905d82a4082031,21,0x149d2dce52786be0d3f2dd05b94adb950f1b585aa49b491a20b0c45982a7084428e830886179365⟩,
⟨5861,0x19ba12584041c20d905d82a4082031,34,0x4a795b51292543469496e82d7e2b2033596c212da5278a4e8c88229c5b206bd8d3d2da05b5cb728c2f1b584d949b416c42d825af4b549369108830686591474⟩,
⟨5861,0x12584041c20d905d82a4082031,25,0x128b146a5278a4e8cf71a7e3224b64096d2d843168b5f8d282d685b946590dac26ca5b18b6096bd2d524da44220c1a⟩,
⟨5863,0x36479bb12583f01e20e805d82c015208003c81840b0041,41,0x123d28604f207d91426248649ac6b78b380f2c2b24a5488c1147628b03db8cdb128a3378b710da1146426947f1917d22cc57104b095b72dae5b404b694df2d6a5b04b5e96a926d25b08b5f96b4⟩,
⟨5865,0x36479bb07903241760b0054826c1000790328160070036,21,0xe271b663d84b0f88b6248649ac6b7879612c452a43db8cdb19bc26947f1917a22f856dcb6b96d0⟩,
⟨5866,0x36479bb12584041c00d905d81e4082031,55,0x5a6c9069370277a51585ea8c2217c61604674095619e2255c90e0cbc199c5ba467b96df25163698a6694d82dce34f0b6114df191c5b00b5f88f22d6a34a0b5a09a510ce15389b2917d22f64598b6096bd2d524da469f88442b962584adb96d72da036b060d096d⟩,
⟨5867,0x6bdb5920fd07d03b01d00d906803241780b0054821c0f2075,11,0x3bccb1e96172d345a749b813bd28ac2f545f18d6d⟩,
⟨5868,0xd91ebdb59210107d03641a00c905e02c015208703c81c00c806102080e802e006,27,0x654b6f95082b2e17ec5fe0703197825884ab095c2dd63698a6694d814642584adb96d72da036b060d096d0f022c1893e8d3f⟩,
⟨5869,0x3647a6fcdd092c2020d906482ec1600a903c81c00c2041,53,0xb3802f050985e00e42095e12c471c89622952336c66f16ec21460ee82590278084800ec06784d129c65b0856296c02d7e26946d611a2059a15388be917b22cc30684b68d3f2a1e56dcb6b96d02d62308861793651b70006800c16ad26ce3f8c5830847⟩,
⟨5870,0x6c8f59210106c83241760a903c8194082031,53,0xb38284c05e07360bc0222012bc25883ba2c10579421203fa1f6a033c26896ed108e52a48a10c9029c0269443388442a1e4d949b411a20b0c15388be91662d6230bc00c0db82d5a4d9cb7516e5272420d47f18cde12c4336c60d0dac12da56dcb6b96d0⟩,
⟨5871,0x1a6ecfe892c1ec0e805f02c81600a9044021c074036,2,0xb718884⟩,
⟨5872,0x66e82800c005d82000fa06102e8104070037,7,0x17c831a85900b92211c9c909bb⟩,
⟨2427,0x364610106c83241760a903c8194082031,63,0x19a089f063517dc21e060e0146176e5bc04dd8da112f65360484092311ca5bbcb5f96c22ddc35bc668896212b8336c66809a510ce36b04b695502b6e5b5cb681365234416182a7117a22fa45f08b316b626d05b04b5e96a926d230bc00c127d1a7e21107138db82d5a4d9cb7516e5272420d460d0fe3⟩,
⟨5870,0x3c81d00da06c03401600a90500264122087,7,0x391871b8f5d1be43ac08978e24⟩,
⟨5873,0x6c8f4da10007883a01c20da06c02c01520a004c824410e0800350160082037,13,0xac811c45b086bb14e02ddc42b073316c12d7a44bcb488eab⟩,
⟨5874,0x6d43647ac707403681b00b00548280132087,5,0xeb01c02537c8978e24⟩,
⟨5873,0x364624b08003c41d00e106c02ec1600a9050026410e08002c010406e010,13,0xd272ddc5bc485603ba26ce5ad4b7913652d825af4b549369⟩,
⟨5875,0x6d43647a6f08003c81e20e806d03601600a9050024410e0800350160082037,10,0x700134324ea35f04710ac91ccc387cb6116bf⟩,
⟨5875,0x1b2312584001e20e806c02ec1600a904c021c10005802080dc042010,20,0x9c4133c2e683ba2de6537cb5a8d282d6819ac3451365234416188b3054e2d825af4b549369⟩,
⟨5873,0x6c8c2000d805d82a410e05802080dc062021,20,0x108e2118b5a96f12de45bcc4780d3f10ce1a2842203db0ca84d94b6096bd2d524e4832a9369⟩,
⟨5873,0x2000d805d82a410e05802080dc062021,39,0x3d74723090d1e3657ccaf815ee1bde3ac071203ba0cd034a495096b42d7e5b08a6f16c82de24b5095b08670d1421101ed865426ca4da08d1058622cc1538b6096bd2d524e4832a9369⟩,
⟨5874,0x364424b06c82ec082021,16,0x18e0211c33416b42d7e5b08b641365234416188b3054e2d825af4b549369⟩,
⟨5875,0x19ba12583a01b20bb05802a410e08002c010406e021,26,0x646114022882b204710d292d7e35f0b610eab18de31c442386680d144d949b411a20b0c45982a716c12d7a5aa49b496f2⟩,
⟨5876,0x3647a6f06d03641320800350160082037,6,0x6be08e222a62b14b6116bf⟩,
⟨5877,0x13c09c04c0184082021,3,0x1784b7005e5⟩,
⟨5878,0x36479bb12583641760800300104070031,46,0xb4d937525da52d4a1d8da61ada333851908c1251625704a288e219ee2b24b728c8918b43238433936522fa45ec8b30c1a1a7e56dcb6b96d01a503570a6f96b52d825af4b5493692d845afc69e16c02d68211047909a5⟩,
⟨5878,0x33760d905d8104062021,32,0xafa2b544b208c119ee35f0b7a114222a62b14b7a8cb22dec5b08b5f8d282d68194432a1365234416182a7117d22cc3068ac896d72da05bc89c90655⟩,
⟨5879,0xd3767f44960be05902c01520a004c821c074036,7,0x58784570e921d4c3b98442112f⟩,
⟨5875,0xd905d8104062021,32,0x2de623c0b7b88292d7e5b086dc0c712d5a211c33413672dec5bc860d09a51fc6219c34508440ca84d948d105860a9c45e88be11662d6c4da09c90655⟩,
⟨5873,0xd9183841760a904381a80b004902080dc062021,8,0x1af8527047116f10ca85bcc69f8844⟩,
⟨5878,0x7e01f20f107083601600a90500264110087,5,0xdff1d82527094a112f⟩,
⟨5873,0xd91ea734dc0bb04c8104062021,48,0x25245bb85e48ada15ba35f0b7b16f12d22394456410ac1ccc34fc42216c12d7a5aa49b48d291efe0ee81ed8c22185e4d9442308472d685bccb7b8db82d5a4a8495b12d41fc620a4b5b136822f845e88b313920caa1a2843389a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5878,0x1b22d3683681b00b005602a414009c04c824410e08003801a80b4037,19,0x2b94563090d1a0c3d747230f1b2be657c0af70def1d6035446af14de2d885b04b5e8f7f⟩,
⟨5873,0x34dc0bb04c8104062021,41,0x16ee2524538072896c221585bc469f96f62dee36e042303ba2d5a211c6178d2910524a84b5a09a525a84ad87f188670d1421101ed865426ca5aa49b491a222f445f08b316b626d04e4832a96f3⟩,
⟨5880,0x1ac907403681b00b00548280132087,5,0xe001d603890a70112f⟩,
⟨5881,0xdbf6b272f00da06c02c01520a004c82280e0010,10,0x7bf8f4707725848af70db81b645be069e16c8⟩,
⟨5882,0x1ac90cc03e81e20e106d03601780b00560280138099048821c10007202d0124082038,25,0x137228b45274519094515d235f09ac0ec01be4512c78f8f2c1d26390c7a094e02b6e5b5cb6816c81c3c5a7472990ac⟩,
⟨5883,0xf803f41e20e80708334160091,2,0x84b949d⟩,
⟨5884,0x1ac907e02000f207202d0124082038,7,0x25145190ae62b6e5b5cb6816c8⟩,
⟨5882,0x69bc1f40f107403841b40d805e02c01580a004e02641220870400168082038,25,0x1345226a52706be16fc2df6405871a15e62bb057c4af795ee2df42b247690d5c2d905b08b5f96402d0a5a4472990ac⟩,
⟨5873,0xbb04c8104062021,58,0xa2d0bd519062f8ca4e895c2df82ba46be0ac9298c4fe868116fa2cda394c8560db8191c30881dd16ad108e30bc9b388f22df256dcb6b8d3f2da05380b6416c22d803570b5f96f1134a4ad87f188670d1421101ed86510ca84d948be917b231a16188b3054e23444e4832a96f3⟩,
⟨5882,0x69bc1000790350168092038,6,0x4a70afa15cc5b20b6116bf⟩,
⟨5885,0x36a1b2307883a01c20d806482ec1600a90500278138091,20,0x1b924f206dd0f5d1e6a5840aef8f1f2c2459006db0db41b6436dc6df0f841c5a4b5095b0fe3⟩,
⟨5886,0x65dc49609e04e0260082021,5,0x5a50bc2136c27104cf⟩,
⟨5887,0xd3786441e20e807083201780b0054824410e080035010407001b,22,0x2bd0da12df448246be14ae24ea48947398e002c2857a0af296c02b885b5cb6816c82d845afc5648e1f⟩,
⟨5888,0x1b7ed9187c03dc0f107403981c20d006703341600ae,6,0x964949e25d24ba8a1094ae⟩,
⟨5887,0x6d434de0f207883a01c20da06c02f01760b0054828013c09c048821c10006a02080f007001b,38,0x9a1949c24ea35f0b7d057819b83338a5897001b425bec80b16822bb059e8b0a16132c243d747230de11e343cb0b7f8e1f15925bf485612d4256c5b00ae216d72da05b20b6116bf⟩,
⟨2118,0x5d8104062021,42,0x1dd16ff1b705ab4b7f0d3c1a7e5b20b6114df2d805afc42308f22d6a34a0b5a16f50cd65bc4b7996c12d7a45ec2c311a22d524d948b3054e27241950328865207b6195442209a51fc64da4433868a⟩,
⟨5873,0x1b23d37e6ec1e20e807083601760b0054828010e040,43,0x2cd80bc94191b424ba85088d3302be336c0b18cce243848b467b8ac91dba3bc8b0a0d7c2d0a58b076f0fa823bc49d09cc8a182d6a34a095b0fe326ca45f48be117b22cc2888b6b96d02d7e538cb600017⟩,
⟨5873,0x1b23d3783c41d00e106c02ec1600a9048021c080021,11,0xf181dd04d126ce5bc4b7c068a26ca2888b6116bf⟩,
⟨5873,0xd91e9bc1e20e807083601760b00548240080021,15,0x477893a139914385ab4b150db81b645bc47f1868a22f845ec8b30a22⟩,
⟨5875,0x3c41c20bb058028010c040,11,0x28489cc8a1c2d5a58a86dc0db21fc645f08b30a22⟩,
⟨5887,0x19bb01d00c4052011,3,0x1e281f483e8⟩,
⟨5889,0xd91e9bf2ee24b06082e413c09c03500bc052005,11,0x1ddc0308d7c099e4d4c89a02cd0a9c54d8b6b96d0⟩,
⟨5889,0x3647a6fcbb892c38210007403681b00c1050027813808703500c405e029,24,0x1be60aa0267823d00c21ddc3aa0d7c268a5c0436782cd0a9c54d8b6b96d029c65b0008c80172c5458acb47162c⟩,
⟨5890,0x1bd7d7b69bc3820f206d03601700a004c821c04800c,15,0x5885648bd50042389415410d008ca37cc74096c22d7e005caf8162c⟩,
⟨5891,0x1b23d63e9bf37797712587042000e806d036017c0b8059028013c09c04380b405200c,38,0x45707ac09641b90127820c047a0a5c29480cb099e5c0865e07b70eee1d506be13452a1e54d8b6b96d01ab85b08b5f94e32d805acc6940c221858046400b962b2c3c58a8b47162c⟩,
⟨5891,0x6c8f4df97707883a01c20d805d82a0062021,45,0xcbc049e1edc14b87c01af8133c98c135322685c0c198878a2e02046450907281a505acc9cc93671438269496a1365234416182a7117a22f84598b6096bd2d5228889b495362dae5b406ae00172de621183450867⟩,
⟨5892,0x6f5f4de0f207883841b00bb01880a4042011,25,0x1702142444d09cc84d118441e201e30c2f07d20fa0b7f8119134a4d949b4117c22cc288800b96f3108c1a284338321⟩,
⟨5873,0x3647a6f07883a01c20d805d8240062021,53,0xada04da2b245ea8cbc1af83894868011f02383b046f98fa02e045a38af811342c5813446110a12078c30bc9cc870d0e501c00b8203dc06420a281dd17032de23f8c9b2936822f8459851115612dae5b406ae16c22d7e538cb6000172de621183450867⟩,
⟨966,0x337424b05d8260120021,4,0x78c0ee82689367⟩,
⟨5891,0x1b50d91892c35010007883a01820b0054828011408703c81a00b0049,19,0x4ba85db0d3300a2057c66d8163199c48701540edd1c025a147d412742ac25b5cb680017⟩,
⟨5873,0x1b23d3783c41d00e105d8240062021,63,0x2cd8a10803e199c16943db85e10f144ba810880cb0d9e2ed8267823d00900ee813f87542dfe046439416832e065850b16962c14244e6467b8a182d6a34a01e30ac918b44fb86388c1a2de2269495b0fe326ca468816685860a9c45f08b3150f2a6c5b5cb6816c22d7e32c851100172de621183450867⟩,
⟨5891,0x3647a6f07883841b20bb04800c4052021,60,0x115c4c603d604b22c3c093810600cb2c5432f02678a120f6e0ee89cc878a2dfe286069416b3078c31c460d09a5256c4d948d1058622f445f08b3150f1ab85b08b5f8cb20dc81b3c11e87541af85320b60027f059a15385110ac927f83408b788119002e5bcc423068a10ce54d8b6b96d0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5891,0x1b23d3783c41c20bb04800c4052021,58,0x6d093751ad252d0a5906cb2d32333865e162b0f6e2848574878a2d6a34a09cc8c2c26ce28701dd17042e061b3c11e827f0ea804644d291a2059a16182a7117d22f845ec8b30a222a6c56dcb6b96d01ab85b08b5f94e3002e5bcc423068a10ce34086be14c82d802b249fe16f1⟩,
⟨5873,0xd91e9bc1e20e105d8240062021,43,0x470137170207b80c841450a12229e44d05748c2207744e641e30c2f26ce1c00394170315924ff0a640d3c1a045bc400b96f31a94219c345136526d045f08b30a22108c5584b6b96d02d845afca7196c0⟩,
⟨5891,0x19ba079036017609003880c4050021,21,0xa0d1d6249d01fe83e71b700ee8b5683c626ce26947f188670d144d949b4117c22f645985110846⟩,
⟨5892,0x34de14803501a00b40580280124010005,3,0x5800b5026e⟩,
⟨5891,0x1b23d3783841b00bb04800c4050021,57,0x126f1220250898b88c1109c2b60b82051704fa2be05648ef2099e5850758962f2c5828346dc0018185849d01dc83ba0e5028601ff16b51a505c0c4d292b61fc6219c3451365059a45f48be117b231a16188b3054e2344288842315612dae5b40b6116bf29c65b0069f96f1⟩,
⟨5893,0x34de14807803841b20bb04801c4062021,34,0x42717042df409f42840018099e30b01dc83ba07fc34a05808ac9078c31689f70c71183426947f1936526d00b348c6858622cc15388d116c22d7e32c85110846⟩,
⟨5873,0x6c8f4de0e105d8240062021,16,0x26ce1e281dd07320e680fb4b8197051a7e5bc44d28a22108c5584b6b96d0⟩,
⟨5891,0x337424b05d82400c2021,3,0xee81f11367⟩,
⟨5893,0xdbf6c8f2ec0bb0480184062021,33,0x16142c583b305068d3c22681ca025f05e12dfe0f141e983fe079836e01dd16ad134a3f8c433868a234416182a7117c22f64598b5a8a182e06288895b0846⟩,
⟨5894,0x1b7ed91e6ef2ee0c105f02f013c09c04381c00c204001d00c4050021,21,0x55009c613702678ecc2c2858b0a880a0d2a6e49d069e039b0e50219c345054e2d6a30b051103e1⟩,
⟨5895,0x32ee09e04e0184042019,4,0xbc2169427184dc⟩,
⟨5896,0xd91e9bf3760da06c82640c205a0148084014005,16,0xce61da8b82027f1af81de0562915322843068ab096d72da05b08b5f8d28⟩,
⟨5889,0x3647a6fcdde5dc1b40c105f02f013c09c04381c00c204001d00c4042005,39,0x1da868186732e025c10571878a0ef02b241988e2505505c086f9970814241da008c97061a7e219c34502cd0a9c5584b6b96d01ab85b08b5f94e32d8034a06110c2c2268133cb838a22⟩,
⟨993,0x3647a6f05d8240062021,29,0xc9d2e02133cb838db800300ee41f0970514305c0c64816f1134a4ad87f1936522f845ec8c6858622cc15388d10a22108c5b00b6116bf⟩,
⟨5873,0x6c8f4df97705d8184062021,24,0x2e02005c6d9162a141a44d064e84cf2e0e26947f188670d144d948d105860a9c45f08bd916614384d9c5110846⟩,
⟨5889,0x35921c107903841b40c10500264122087,4,0x1be6387889a114f⟩,
⟨5890,0x35922210f807b83c010007903c41c20da06c03341600ae050024411a060,11,0x4b24a1592ef25d0512c813145118d6320c64210ac⟩,
⟨5893,0xdbf6d43647af6d6488943e00f807603841b20c806082f81780b805902c01220790380124032005,17,0xbd5240e03fc9158ce424a634f0974109f2ac256dcb6b96d0273242b069f9670⟩,
⟨5894,0x1b50d9183c41da0cd03c81a0092005,10,0xaf81631ad233386d09421284634ccb6b96d0⟩,
⟨5893,0x3647a6fcbb82ec1600a004881c00c0040,64,0xf581e5809887282630339069e170525d04ba8b830cf7159231689f714702e04133cb8090161c685a0cb3615e72bb059e8b16962e2c5658b0b150a12002e42b09cc96f31a7e269496a12b622f445f08bd95362dae5b40b6116bf29c65b0050e16b31a505ad49b38c22185846882c311660a9c4d945110c8e⟩,
⟨5896,0x34df9d1cbb892c2900da06c82781380710350180062005,19,0x2138b7d170404fa14205808ac9099e31689f70c7118340b342a716c22d7e30b06470d4a⟩,
⟨5897,0x1b50d91ebdb4de0fa07083601820be056028013809104381c40d405a0248100062019,41,0x132c17de43a8b47161e1c4c1250259162c2c543c781060a121c841400488094216f64c5c460884e15a22b60b82027d0a2e2be043382cd0a9c2888a8795612dae5b40b6016c22d7e35280658017⟩,
⟨3169,0x6d436460f907083241820b0050024410e060,4,0x18c2500c9a9939a⟩,
⟨5898,0x8003841b00c906082f81600a0048821c0c0040,5,0xc622bce58bcb170a12⟩,
⟨3169,0x1b50d91ebdb58fa6f07d03601820be056028013809104381c40d406002d0100062019,17,0xcf8129c36b0294970a0a1035f06308ac92e12219cb6116bf29c65b006470d4a⟩,
⟨5896,0x36a1b23d63e9bf3a397707d03681820be05e02b014009e04e024410e0710350180080031,19,0x2834b809134099e3184b84001710ce5584b6b96d02d845afca7196c0184430b05110c8e⟩,
⟨5873,0x3647a6fcbb82ec062021,39,0x1eb03cb131812842864509162a1b645c20b828c8e2de25ad469416b326ce28704d292b61fc6219c345136526d046882c3054e22fa45f08bd91662d825af4b548a22108c4da4b6003e1⟩,
⟨5893,0x1b7eda86c8f3761c0070830417c0bc058028008003a,7,0x1eb03cb13181284286450916b3⟩,
⟨5896,0x19bb03880e8062029,3,0x1e283990734⟩,
⟨5893,0x3647a6fcdd83841820bb03881a8062021,51,0x4dd49cd8d331b4205c80b88cd0199c48709168f561a2a39185648e011e3a3bc870f92740e505c20af396992bb05850b17162b2c585c144d292b610ce1a288d1117d22f845ec8b30a22108c5b406ae14e307c200606dc16ad2de23f8c68d96c0⟩,
⟨3169,0xd91eb1f4de0fa07083681820be056028013809104381c40d405a02000c4032005,25,0x84e2e08253813e850819f02b2462d13ee18343184166854e2ac25b5cb6816c22d7e538c6590a221a94346cb600c22⟩,
⟨5897,0x1ac907903841b40c105f02f01600a004c824410e040,3,0x2834b809134⟩,
⟨5899,0xd91eb2758f9ff0e003841820be05e02c015c0a002d010005c019,12,0xf8024542948d7c26304e709cd139b1b58286450916d0⟩,
⟨5900,0x1b23d64892c1820bb05c81c40d605a0188064028005,33,0xbc00a40125024f820c047a0a5c3a207c002361c342948d7c263049d09a98976134a4b50b6096bd2d524da4a8795362b6e5b5cb6807e00f421ee09b412b6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5901,0x6c8f4df9ba12587802000e1068033417607903581a00b00370108064028008,35,0x51986428925283e14804d58bef178015702ae84940b200830108868a0a9c5b04b5e96a926d25b3ca8795b72dae5b40b6116bf29c65b006590c22185e4d946c18508⟩,
⟨5902,0xd6484001c20da064830417c0b0050024410e040,4,0x2e144fb86590a22⟩,
⟨5903,0x1b23d37e6e81c20c105d82d816009104381e40e206b02c0100042014,45,0x170d04fa2bf0564970e202c38d048b10ad0f804c5c8d102cd0a9c45f4b6815d82c56579cb36162e2e161e843dc1368256c1f80268970929c65b009b28c2f2d845afcb6096bd2d524da48bd917c22cc288834512d4⟩,
⟨5904,0x6eaf4de0e106d030417c0b7058028012208703c81c40b405802000dc032005,15,0x14805e004a80928034857e0ac92e1c2458a8795b72dae5b08b5f8508⟩,
⟨5905,0x37afac9133092c1f407a03c81d80e205a02c0124032005,10,0x5e0004d0a402b6013e8afc059a1538ab095b7⟩,
⟨5899,0xd91e9bf37597607083041760b805802440f20710358160080021,60,0x294e52f473483b827dc2b24b8890161c6835bc85688a311825c40b87917d2dae5b4021100cf2d6200608d10d1f2c5e5878b15163d2c585760b1595e72c5c5c2c3d087b826d04ad83f004d12e1236e0b568fe329c65b009b28c2f2d845afcb6096bd2d524da48bd917c22cc288834512d4⟩,
⟨919,0x3647a6fcdd03841820bb0388160062021,61,0xbc002c401341370ad8094408f4069029709f004643a20ac9072e21889cd0d7c2e164da0a8795362ac25b5cb68042219641ee03f00d1f2e183184b6096bd2d524da48be92b6019e5ac48d104d12e1236e01f094e32d8045ec8be116626ca1a284338c2f00305ab4b788fe32d845afc5110846⟩,
⟨919,0x1b23d37e6e81c20c105d81c4062021,31,0x2188564939a0a2e14a41cb84d1185e4da0b6096bd2d524da4b848db82d5a5bc47f183e129c65b00b6116bf22f645f08b31365144421183450867⟩,
⟨919,0xd91e9bc1c20c105d81c4062021,3,0x5c146940397⟩,
⟨2146,0x6c8f4df9bb0fe07c03d010007d03e01a00cd06402f01600790380160014005,25,0x6cb1ad208f46d0827f0ea804649ba072819c8494c69e12e825d45c1867b96b51a5054d8adb96d72da05b0069f8ac9⟩,
⟨5893,0xd91e9bc3f81f00f404001f40f806803341900bc05801e40e006a02d0160032005,27,0x256c2578d691780368407f937419c8494c69e12e825d45c1867b8d1b2ac256dcb6016c22d7e34fc069150f2dae5b405648508⟩,
⟨3880,0x19ff12586d81e20e106082f81780b205802b8140096048821c06c02e,6,0x7940e261c8c22b898c07c0⟩,
⟨919,0x6c8f4de0e106082ec062021,77,0x6e70ebe3408b868f280f421f803dc170509640348284027d019e134461796b110c43168a380c1a2e04405871a16832cd8579cb4c95d82ce05850b3d161e159258b4b17162b2c5858a8b870a1221584e6469f83972e12269496a12b610ce1a289b2936823440b342a7117a22fa45f08bd91662a1e5b5cb6816c22d7e538cb6003e1003036e0b5696f11fc632c85110846⟩,
⟨1767,0xd91e9bf4859d107883841b40bb058028013c09c04881e40d4069,12,0x2dfa4fb83930cf70eee340896a12b62d845afc68d96c0⟩,
⟨2146,0x6c8f4df97608003841b40c905d82c014009c04881c00d4060,29,0x1702202c59ac71a163e2c785770af416842cfc38501dc0e6e1c404fb868212d4256c3570b6116bf29c65b002110db82d5a3f8c8560d3f⟩,
⟨5885,0xd91e9bf37424b08003c41d00e106c03341760b0050024410e07903501a0092005,25,0xd811b4c3684b7d1451283e14206358c8419061344b360e532d085a04b4292ea2e0c5b40a718cb2185e346cb6010ac⟩,
⟨5890,0x1b23d7b6b2432210007883a01b00d0058028013208804381e40e406a026812408e024,14,0x65e0a9a0d442fbc7498f411a664ba8b4215f02bce5794b6b96d0⟩,
⟨5890,0x6dfb647af6d4ee7472f010007403841b40d806002c0140099048822810e07903901c00d00580268124080005,22,0x5bd8de12e0409ac136027f02321c00b7c8e1e059a153851115612dae5b40b61042213d842b069f8161⟩,
⟨5885,0x3647a6f08003a01c20d806002ec1600a0048821c0f207002c0124080005,44,0xa4012c45e0141209582df4135826c01a4142013e84d12e04058459b16fd1fc60b348be918d2a1e5584adb96d72da03570b6016c22d7e30886178a18256c1b9c69f8a2113d816188b3054e23444da09b28a22⟩,
⟨5890,0x36a1b23d7b6a742000fa07483841b00bc05002440f207203501800b004902280a404e005,20,0x26ea5a646d096691ad231aca5a14b20d962cd85ea8cce197805840b101632b6e5b5cb6816c2⟩,
⟨5885,0x6c8f4de10007083601760790380160062021,58,0xaf8cbc08c60aec010826b2e040cc43d507880d9e08f413f875402321c0069e16fd134a0b348be917b2a6c5584b6b96d02d7e357000c0db82d5a3f8c68d96c0184430bc50c12b61592218865916f10dce34fc51089ec072e0f842c311660a9c46889b41365144421183450867⟩,
⟨5890,0x1bd7d6481a00b805a02c012408801700a0030010005,7,0x11445e006b3095800841359561⟩,
⟨5885,0x3647a6f08003841760790380160062021,99,0x524ca4a0c8525ce1284b3616832d0c588cb4e169b2d305a74360137517063684a130b7d0f7e35a458d87cf12b62304b83145628b012bc24a0cf2166c2f544f38cce197805800b0816202c65c082ae83270b205c1001d00d20a1009f406784d118e25bf43738d8325a80b342c3054e22fa45f08bd91662d6c543cab095b72dae5b406ae16c22d7e0060b568fe314425ac468d96c0184430bc50c12b6215834fc564886213d80e5c9b40cb22de20f848d11365144421183450867⟩,
⟨5890,0xda86c8f5eda9d08003c41d00e106c02c0140091030012408a005,13,0x168325d459aca108c6b166c2f54667016102c4058cb6110ac⟩,
⟨5893,0x36a1b23d6484001f20f107403841b00cf06002ec1600a0048821c0b0054024811c080005,24,0x1a413444bb0e53269e5a14975943019c8517854d04ac17aa279ca8796d72da030886178a18256c4d9451110ac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5890,0x1b50d91ea742000f907883a01c20d806002ec1600a0048821c0d00580248100010005,36,0x204440589750b711c685a0cb2695dc2bd059acb34166d190850aca258be52e0a39085558b7b04d609b08d115612dae5b40b6110ac2e0430886178a18256c4d946590a22⟩,
⟨5893,0x1b7ed64e90b37424b06c02ec1600a00380124020009,16,0x2df21c9826882a104fa4b5095b0fe326ca4da0166918d0b0c45982a711a2⟩,
⟨5885,0x1b23d3784001c20bb0380160062021,42,0x9a18e0024ea387c393075c2e045c146818d7c18b45bf4564886225a8219c345136523443570b6116bf29c610881f080181b705ab4b788fe31964286095b0a211a3627b01cb936814442118b600d3f⟩,
⟨1767,0xd91e9bc1c20bb0380160062021,46,0xb7c914a09a21c985f785080ea82ff04a70c000dce36986be149e293836b0b7e92d41fc6219c345118d0b0c45982a711a22b6e5b5cb6816c02d845afc21103e113d84da05108c22185e28601cb92b626ca28884230d3f⟩,
⟨5881,0x3647a6fcdd65d84960e105d82c014009103c81c00d4059,26,0x72983b81a081344564852915cc360c9b296c12d7a5aa49b48d5c2d845afca7196c0084436e0b568fe3185e42b069f8c1a⟩,
⟨1767,0x6c8f4de0e105d81c0062021,38,0x76093422d2244d472984d10a2e2b24840949c1a0635f0b7c8c1a0dce42b069f88670d144d946ae16c22d7e538cb6003e11b705ab4b788fe313d84da06178a18072e4ad85110846⟩,
⟨5885,0x6c8f4df9ba12583841760b0054828012208703c01c40d4005,33,0xb7b15a23784b8215e70a2e2be013e9616159213447000e2d2df049d468a8d7c18b43f8c9b282cd0a9c5584b6b96d01ab85b08b5f94e32d8032c86178e1f⟩,
⟨5890,0x69bc29006a03401680b00500248064014005,2,0xb82027d⟩,
⟨5893,0x6c8c1e40e106c03241600a90500244114087,2,0x9400e2d⟩,
⟨5899,0xd91e9bc0f207103501680b00490188064014005,13,0x84e129c5c0828415612dae5b4067c16c22d7e3528a7196c0⟩,
⟨5900,0xd91e9bc1c20d805d8160062021,82,0x58f931713002d3477f817117de05c8a538cce152c2a5c90e016a1eac2b447230b7b284c3c6cb0f15b91caa57ccaf815ee2a4a37c88978def1d600e18268970b23440b342a7117a22fa45f08b315612dae5b406ae04221964346c6110c2f26ca387c67c16fd143000604f616c22d7e352856497050e4c1cfc37389a525a828841cb92b626d028884230db82d5a5bc41f094e32d801a284338fe3⟩,
⟨5893,0x6c8f4de0e106c02ec062021,32,0x15d25c3056497052d845afca7196c0185e360cb7e87260e7e269496a0a210dce27b09b40a18072e4ad86dc00182d5a5bc47f183e1144421183450867⟩,
⟨919,0x3647a6f07082ec062021,36,0x2e162b2426893ee18e23068b8296fd0e4c1cfc3738c2f144227b050c03971964269496a12b610ce1a289b29368059a153851108462d845afc1f080181b705ab4b788fe3⟩,
⟨1767,0x6c8f4de0d905d81e40e205a02c0124062021,36,0x141a58bc50c09762cb813444b291182e16326057c0aee193a4ad8433868a059a15388be117b22cc288842315aa2dae5b4000c16ad2de23f8c64803972d845afc5830d83⟩,
⟨5885,0x6b241d00c105f02f01600a9050022010e040,5,0x16142c5838005069274⟩,
⟨5893,0xda86c8f5eda9d07d03c41d00e006d03641780b805802b01520a004e024410e0790340160092005,33,0x1370188e5c186d0845102c405ec5f1816d17aa512c86810dc08ca3cd872191181e3a596caf915e72d325760b0b16131c005b5cb680c902d842c1870f8d83⟩,
⟨1767,0x6c8f4de0d905d82a40f205a02c0124062021,45,0x17020ce613444b2912f12ec5c1457d0d1b13d82860b7e8d3c1a7e1b9c95b08670d144da08d102cd0a9c45f48be117b22cc5584b6b96d02d80006064803972d845afc70f8db82d5a5bc47f183e118444d945110846⟩,
⟨1767,0x3647a6f06c82ec15205a02c0124062021,31,0x164027184dc09a22860b7e929922a635f037392b610ce1a289b2917c22f64598511084629c65b0064803972d845afc70f8db82d5a5bc47f183e1⟩,
⟨5893,0x6b241d00d805d82c01520880438184080021,14,0x2c804e309b8134450c16fd2df04ad8345136522f845ec8b30a22⟩,
⟨1767,0x1b23d3782ec15205a02c0124062021,62,0x72114261e3c310c50681720af628605530aaa12ec25d046084d118002594488170202c03260577016a1af82b5064e9299252c34f068117050dce4ad8433868a23440b342a7117d22f845ec8b30a22108c5584ad515b72dae5b406ae14e32d80006064803972d845afc70f8db82d5a5bc47f183e1⟩,
⟨1767,0xd91e9bc1760a902c0124062021,36,0xafa2b5064c0d3c1a2a5bf469409e7185e2fd05ef06e710ce1a282a7117c22f6459851108462b225b5cb680d5c29c65b0064803972d845afc70f8db82d5a5bc47f183e1⟩,
⟨1767,0x6c8f4de0bb0548124062021,20,0x253235f0b828aea18341b9c70f8867108c538cb6003e11b705ab4b788fe319200e5cb6116bf⟩,
⟨5890,0xd91eb244960f207482ec1500720308164092031,8,0x2e10340c3940d28185e2ba857189a5⟩,
⟨5893,0x19bb05401c4074031,2,0xb840728⟩,
⟨5899,0x1760a80388184062021,9,0x59009c613702689705193a26945110846⟩,
⟨5900,0x337424b05d8184042019,3,0x164027184dc⟩,
⟨5901,0x34df9d105f02f01600ac0500270132091044021c0d606102f012408000e,11,0x2b401ac8b7b1c843c78506913413d82c4866b16bf⟩,
⟨5902,0x34de07903501a00c205a02480a404200a,4,0xce61d9c0f6027f⟩,
⟨5902,0x3647a6fce883e81e20e006d02f81780b005602a0138099048822010e07903501a00b40580248100042005,37,0x148a273c311cb830da108a205880bd8be302da2f54a2590d008ca3cd872196992be03c78b15962c141a44d0380170e1a361a28166854e14445b5cb6816c019205b08b5f8c22⟩,
⟨5901,0x3647a6fcdd03c41c00bb05802a012208804381e40d00580248100042005,34,0x5e0094a170819f85bd970d1c840df478f0a0d0ea844d038689ec2e1c1344b860c2f256c1a289b29368234445f48be117b22cc2888adb96d72da03240b6116bf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5890,0xd91e9bc1d20bb0440124062021,38,0x9c8ad50ce6012013f87540e5034a0b868d7c29905c086810867059a15388be916614442118b6b96d01ab8538cb6003e1003036e0b5696f11fc634fcb8586e719200e5cb6116bf⟩,
⟨5902,0x6f5f4de24b07d01e40d406102480a4042005,9,0x13915aa19cc024075415d409fc166854e⟩,
⟨5903,0xd91e9bf3760fa07883a01b40be05802b015009c048822010e0610248100042005,31,0x32f054b813502d42b4060d0b7b268a3908b470f1e2c5658b0b150a1226a64e746be170e0ef01ca050c0d280d142888ab096d72da05afc6ae0b06⟩,
⟨5904,0x1b23d37892c1f40da058026412208804381a80c205a02480a4042005,23,0x3cac7210df216f6454c89a8ad0176c35f00f6170e04fe1de034502cd0a9c5b5cb6816c22d7e538cb600b06⟩,
⟨5904,0xd91e9bf3740f107002ec1600a8048822010e06a0248100042005,26,0xb868afa1af8454c6f98a0d22681c00b88068a26ca4da08be917c22f64598a7196c015c630bc268970c19205b08b5f8a22⟩,
⟨5890,0x6c8f4de0bb0440124062021,43,0x5c343b08d7c22a637cc50691340e1a27b0b8804d115c65c30617970f2e044ad8433868a26ca4da08d1117d22f845ec8b30a22108c538cb6003e1003036e0b5696f11fc634fcb8586e719200e5cb6116bf⟩,
⟨5901,0x337424b05d82600c2021,2,0x268970c⟩,
⟨5903,0xdd5e9bc49622110e87e03e010007d03e41e40f107403681780b805902c015009c04c01a80d006102d0124010005,16,0x2432444498b92ea26a22b545db016e2e083088ab096d72d845afc60d1345⟩,
⟨1767,0x3647a6f05d8124062021,70,0x56a84a2009008f410604f8019e12f82f0856c0b905c3c60d13452d065a38b16962b2c5858a85091353273a340c6be170e0ef004643940a181a505c3470f02a82e0434fcb8586e7160c4ad8433868a26ca46882c3054e22f445f48be117b22cc2888423150f2a6c5b5cb680d5c29c65b001f080181b705ab4b788fe319200e5cb6116bf⟩,
⟨5890,0x6eaf4de24b08083c41820bb0350184062029,6,0x6d3062d273e4e783b40dac⟩,
⟨5899,0x6c8f4df9bb05d80c4052021,48,0x204240587b692ea1c683924b4195e72bb058f478f162d2c5c58acb160a122e04428c6820d3f2e102694433868a234445f08b30a222da03570a7196c019200e5cb6116bf1c402b2437383e11b705ab4b788fe31a50286095b0846⟩,
⟨5899,0x3647a6fcdd82ec062021,25,0x16fd25001ca0b858a18256c219c345117c22f6459851108462d845afca7196c01c402b2437383e11b705ab4b788fe3⟩,
⟨919,0x1b23d3782ec062021,28,0x1c26394c9fe10a31a7e2b1464e970d2e16388056486e719200e5c6dc16ad2de20f84a7196c22d805afc7f188670d144d945110846⟩,
⟨993,0xf207883841b40c906082f81600a0048821c0c0040,5,0x13ec2c545c285091399⟩,
⟨1767,0x2000f107403241820be05802b014009c048822010e040,17,0x1021202c3db49750e341c925a0caf395d82c7a3c78b16962e2c5658b050910a3⟩,
⟨5873,0xd91eb1f4dd9d112583a01c00be05902c011008704001fc0fa0790390168074019,15,0x5bbc3950d6f0ec825884ab09130a4c1420b5b15b72dae5b406948d69⟩,
⟨5899,0x1b23d3703c81e20e806482ec1600a004882200c0040,40,0x2c56283489f91341ca81344b788da61b4235f09cf939e273a36b03738c5807c226949b29368234445e88be117b22cc5b04b5e96a92da0287c9b48c2f2d6836e0b5692a1256c288896a0fe3⟩,
⟨5902,0x7903681920c105f02f01600a004c822010e040,5,0x113f1be658ac5069134⟩,
⟨5899,0xd9183c81d00c905d8220062021,34,0xb0a0f5d2c5839185068f2724e81ca83a00d3f2e165c341e3170e134a219c345136526d045f08bd91662d68287c9b48db82d5a4a841cb92b61444211896a0fe3⟩,
⟨5899,0x6c8c1e40e806482ec062021,16,0x7d61c941db0e272e1626949b40db82d5a4a841cb92b61444211896a0fe3⟩,
⟨5903,0x7602020f106c8320182098,3,0x44609ce9399⟩,
⟨5904,0x1b50d91eb234da1f008003c41d00c805802440b00450148074010005,14,0xa1092ea199c2cd409c0163007c2b20b6116bd2ac25b5cb680119⟩,
⟨5905,0x1b23cdd092c3820f207883a01b20c806082ec1700b004c024410e06a0148084010005,54,0xa310c85289640989039016243238d084f90ac19205c40b878d1b1aa21118010855c064e16401088c1a256c1a282a7136522f445f08bd91662d825af4b5493692a1e5b5cb68078102325c3406791a22d6213e026896592c585760b1595e72cd858b8b41962d⟩,
⟨5906,0x1c108003c41d00e106c030417c0bc05c02c01580a004e024410e060,11,0x40588130e341906427c85615d82c56579cb36162e⟩,
⟨5904,0x6c8c38210007903a01b00bb05c01800620290108064028008,63,0x164010897100a4c3240b890d1b1aa2008422303310f4c1e2c03087751af84d14433868a26ca4688166854e22f845ec8b316c12d7a5aa4a8795362dae5b406948a1f26d230bcb5a0db82e16046400c16ad1fc60ee81f592a1256c4b5069f874026d028884230397134a13e0b15162b2d1c58b0b41962d⟩,
⟨5906,0xd91e9b42020f106d032018206a0300168052019,14,0x94587750a5e36986be0c1c273e4e749cc8dac2d825af4b6804f8⟩,
⟨5907,0x1b23d3769b73a224b0e084001f40f207883a01900c105c82c01580a004e024410e029,24,0x123c52c06d09421212e405897592ea1c6842b83ba88bb262e35f098c13532da034a4aec162b2bce58b8b41962d⟩,
⟨5904,0x36461c107903a017609801880a4042008,37,0x17102e225c4c433868a22fa45986dc03ba07d6033c00c16ad25424ad896a0fe323445ac4b8904d12e1a34fc3a009a52e1630bcb5a0a1f1a520e5c9b416a926d24d945110846⟩,
⟨5905,0xd9183c81d00bb04480c4052021,34,0x50917102e241344b868e1e1a7e0ee83a003eb134a219c34513652d5245f08b30d2926d0287c9b48c2f2d6836e0b5692a1072e4ad8511084625a83f8cb8582a8⟩,
⟨5905,0x6c8c1e40e805d8224062021,16,0x78c389070f872a2e224da0b5a0db82d5a4a841cb92b61444211896a0fe3⟩,
⟨5907,0xd3703a01760b00548220080021,25,0xf271c8c0f187ae8eaa2c2857c0b160a0d24e81a289b4117c22f64598b5a0a1f26d236e0b5692a1256c288896a0fe3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5899,0x6c8c1e40e805d8260062021,30,0xb880a12052e5c48268970d0d144d94b54917c22cc34a450f9369185e5ad0b858d3f0e801c94b89971110ce4ad896a1368144421181cb89a5⟩,
⟨5899,0x36460f207402ec062021,63,0x2d589750e341230504859c10ae11764c5c7241464289243406be14261e6c3b0c60d16832bce57c0b0f0e421c8637ccb17962d2c5c58b0b150f27141a44d0b858d3f07741d001f587252e265c444d288670d144d949b4117a22fa45f08bd91662da0287c9b48db82d5a4a841cb92b61444211896a0fe3⟩,
⟨5904,0x6c8f4dc0f207883a41760b00500264122040,57,0x12c925de4ba09c00b561c682460a090b38215c22ec98b8e4828c45190a2490d01af8509879b0c1a2d06579caf814c52d3c59e8b0f0e421c8637ccb17962d2c5c58b0b150f27141a44d070f136526d045e88be917c22f64598b680a1f26d236e0b5692a1256c288896a0fe3⟩,
⟨5905,0x1a6d0f004001b00d0066832014008d030013408a005,6,0xb610c901590320c0b08b55⟩,
⟨5908,0x6c8c4ce07903501a00780380148090028008,9,0xcdf0880093836c08c1047a54d8b6b96d0⟩,
⟨5905,0x1b23d3689f84cc24b0fe07802000fa068032014008d03c81c80d406002280a404e005,15,0x35a43658da1183432f0a45171116ac05985aa9412167056dcb6b96d0⟩,
⟨5909,0x69bb3fa24b0db030417c0b20530258074036,3,0x22b898c0884⟩,
⟨5905,0x36460f205d80c4052021,92,0x1b422478a11938125d052eca5e8ce4049c5c547118f291c84509880b17111c6842b8b8a16832cd8579cb4c95d82d3c5878b16962e2c5658a850917121a36340c6820d510042111819887a60dc81e2c11e8061052e13e006784d12e1a5c4069f83ba0e8004641f589a510ce1a289b291a2059a15388bd117d22f84598b5b16c12d7a5aa4a9b16d72da034a49b40a1f26d25ac461796b4003036e0b5692a1072e4ad8511084625a83f8c681170b⟩,
⟨5906,0xdeb81d00e20680328134048005,3,0x1a745a68166⟩,
⟨2394,0x1b2307902ec062021,75,0x2b2028c96c212b4330865e171216704c5c7240cdf297a33c826894a71e6c487035a10d511985098b6c97151c8439187218f1e1c3e216c69f96142be04a44b0f162f2c5858a86be0a0d253249d0940072a2e223408b8589a510ce1a28b5491a222f445f48be117b22cc5ad8adb96d72da05ad06949368143e4da400c0db82d5a4a841cb92b61444211896a0fe3⟩,
⟨4753,0xd9187f01e60cd06082f00e80680328134048005,8,0x273c34fc6cf8da12e2405e4b6b96d0⟩,
⟨5899,0xd91ea734dc0e607202ec1600790348194080021,17,0x17131c4e1ca8564077d15e03408b54936926d036e0b5692a1256c288896a0fe3⟩,
⟨4753,0xd91e9b81e60cd05d82c00f20660268100048021,36,0x142458bc9cf169d1a7e3684948971202f25c2c66f868a22f845ec8b316d72da034a49b40a1f00305ab495092b625a83f8ca5b94c02d84538066316c12d7a5aa45111369⟩,
⟨5905,0xdd587f01f20f3066830417807c,3,0x4e806cf8da1⟩,
⟨4753,0xd9189f84cc0bb03300c4048021,48,0x10a25c346460d3f27344e749a80d0202f25c44b4c968e2c5658b050693531af84a44a090b3810ce1a289b4117d22f845ec8b316d72da05ad050f80182d5a4a841cb92b625a83f8ca6d14db198c2568b6096bd2d5228884231369⟩,
⟨2129,0x36460f907402ec062021,30,0x428970d191834fc9cd139d26a04da0b6096bd2d525b40b5a14da29b62568b47162c141a4d4c8bd88670d14287c1cb936922f845985110846⟩,
⟨5910,0x1b23cdd092c2020f90798304176021,10,0x64e970d191834fc9cd139d2d825af4b549369⟩,
⟨5911,0x6c8c4fe0bb03c0194062021,53,0xf1e1c840ee813d02a804d8058c5640c1a267e35d8b8b0d0210a25a38b160a0d26a635f0433868a23440b342a7117c22f64598b6096bd2d525584b6b96d02d68287c9b480181b705ab49508397256c288842312d41fc65368a6d96c229c025685be9426⟩,
⟨2577,0x3757a6ed36e7442000fa07983a419e0c806082f81700b005001e40e80680328100048005,26,0x9c09432123c36845088d3311761a7450b816324a64f7056416d7296e5300a6d14db2d8453806c1969e2c5459c0b160a12⟩,
⟨5912,0xd9186401d20cf06482ec062021,20,0xe5449f41f58d3f0774216c73609a510ce1a289b40db82d5a4a841cb92b61444211896a0fe3⟩,
⟨2577,0x6c8c2000e906782ec0f207403280c4048021,35,0x49d050892532e305aa49b4117d2da00060b5692a1256c4b507f18d832e165b08a7014c0296e2568b38162c2bce58b85090a1f072e4da4433868a22f845985110846⟩,
⟨5912,0xd91eb235361fc0f804001f40f4074033c1780b003681a00ca005,11,0x4ba8a0a8d3f166a335c0bc8da126ea34ccb6b96d0⟩,
⟨2577,0x364610006782ec0f207403280c4048021,53,0xe25078c3db47828e6c27ba2b2059a816302cc2a4c0af971814225a0caf396992c7a58b4b17162b2c582848345117d22f845ec8b316bd2d525b5cb6816b4143e4da400c0db82d5a4a8495b0a2225a83f8ca6d170b2d845380a6014b712b40e5c4230867⟩,
⟨5912,0x69bb3a20f303c8100074039,7,0x285c442072a11981d5051116b6⟩,
⟨2577,0x6c8c4fe0bb03300c4048021,43,0x1a7c6d08d3f27364e646460a8a10742f244ae094c2e3036b0508970b19be5c5ca1309a510ce56dcb6b96d01a524da050f8c22185e5ad01cb9365296e5300b6114e0198c2568b6096bd2d5228884231369⟩,
⟨5899,0x1b2305d82dc062021,38,0x78f0e1e222439201dd12142c3c0facb15962c2c541c945068a1726302694433868a26d046888bd117c22f6459850f93691b705ab49508397256c288842312d41fc652dca6d895a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5911,0xd91888417609901880a4048021,75,0x46e48a212c915904bbc462813116ac3068a090b38252238d07a094262d06579caf8169e2cf4598c7210e432c5a58b8b16162a1e3c283470f113410ce1a289b296a9234416182a7117c22f654d8b6b96d01a52287c9b480181b705ab47f1945d28d65300b6114e012b41d2c45d90ae1a7e1d008be916607740fac9b409a525420e5c95b0a22108c4b5098b970b⟩,
⟨2577,0x36460bb03300c4048021,4,0x2522284498b970b⟩,
⟨4753,0x6c8c17607901880a4048021,34,0xb8b84d12c560a5c509024f124c219c345117c22cc5b04b5e96a92a6c5b5cb680a1f26d2308861796b426ca256845d970b142234fc3a01368144421181cb89a5⟩,
⟨4753,0x36460bb01880a4048021,30,0x9fd88511af84a4456401311a7e1d004d296a926d254d8b6b96d000305ab495092b625a83f8cb6114e012b422ecb859368144421181cb8a11⟩,
⟨2129,0x36460f905d80c4048021,56,0x16f4390854b8f2702d4387c56c085b18342b2069f8d02269c4a0494a171610a245f4b5e96a92ac25b5cb6816b4003036e0b5692a1256c4b507f194da29b65b08a70095a262e5c2c508968e2c58283493a072a25224da08bd88670d14287c1cb936922f845985110846⟩,
⟨5911,0x36460f005d80c4048021,47,0x14d828684d11e6c4354b6c8e461c863c9c70f885b1a7e5b04b5e96a9184430bcb5a13651b705ab495092b625a83f8c4ad162b2be05850b160a0d24e81ca8948936822f6219c3450a1f072e4da48be1166144421186be0851⟩,
⟨5913,0x3757a6e13303cc1e20bb05802a4122079033810006e021,55,0x13442818f361ad243546cf96d9159040587230e4324fa38d07939713215c387c9b411a222fa56dcb6b8db82d5a4a8495b12d41fc65b08a7015f02c2858b0aec16992c56579cb170a0d24e845ec345117c22cc24986110c2f2d684d94b6096bd2d52288850f9369⟩,
⟨2129,0x1b2305d80c4048021,67,0x11e036e8882007205a84ad8ac8183449f468103dc05143aa475503ba078c5c64b8b891c2e3035f042896142be058b050692740e544a4450889a510ce1a288be117b22cc5b04b5e96a92a865584adb96d72da0287c9b48c22185e5ad09b280181b705ab495092b625a83f8cb6114e012b44c5c45d970b26d028884230397⟩,
⟨919,0xd9182ec062021,67,0x455c8dc971622245a38b4f16631b4c35f0b15962c2c54247448e0a0d0d6e49d03e686cf19801ca83c5811f02321aa035606b40d5a214445d970b29b65368a35945d12b40060b568a1f1a524a84b5a03972a865b5cb6809a525a84ad87f188670d144d949b411a20b0c15388be917c22f64598b6096bd2d5228884231369⟩,
⟨2129,0x34dc24b0d403041760b00548290140091,12,0x1c8c3c9cb6c8e1f26d036e0b5692a1256c4b507f19274⟩,
⟨2577,0x36440bb058010004a021,36,0x18e03ac4b8183c610a25850b160a0d24e81ca808c86b40d144d949b4117c22f64598a6f16c12d7a5aa4b5a0a1f26d200606dc16ad25425afcb6116c8256c288896a0fe3⟩,
⟨4753,0x6c884961c105d82a4120021,21,0xc701d625c0c1e3068a26ca5378b6096bd2d524da4b5a0db82d5a4a84b5f96c22d904ad896a0fe3⟩,
⟨4753,0x36440bb05802a4080021,74,0xab0002004dc0cf00b08acd1c682ce0856931704fa14586478e48019e1344b8694bd16f4509879b14a71c84390c5630d0224384354793971310a2387c94895e72c2857c0b0f162f2c5c58b0b150a0d24e81a289b411a2059a15388bd117d22f845ec8b314de2d825af4b548a1f26d25ac461796b4003036e0b5692a12d7e5b08b6412b614444b507f18a11⟩,
⟨5899,0xd91092c4601b609403a01820bb05c02c0140091044019c0c0029,28,0x2625c545640e461c86317879389a526ca45e88be11662d6c4da0b6096bd2d524da400c0db82d5a4a84b5f96c22d904ad896a0fe3⟩,
⟨5899,0xd91092c4601b607603a01cc0c105d82e01600a00380180052010,40,0xd92049c5641715076c388c713170b2a6c5b5c6718d3d1a1a427c64789a522f445f08bd91662d6c5b10a6f16c12d7a5aa49b48d2926d000606dc16ad1fc60ee895096bf2d845b2095b12d4⟩,
⟨5899,0x6c88496230112888436c0c105d82e01600a805281c0042010,26,0x7218f271e6c3878b86970b245652c490c921421aa1a289b416b41b705ab47f1872507744a84b5f96c22d904ad896a15f0⟩,
⟨5910,0xd91092c3820c105d82e01600a80520280132091,62,0x5f1844c1af62d08b6b8b382ab8558498b826c1c900588067146416f45098582027f17a851287210ac418e0481c60d0f271be637d870f1368059a15388bd117d22f845ec8b316c429bc5b04b5e96a926d2308461796b426ca00606dc16ad25423f8c39292b625a85afcb6116c82c3c58a8af8162c⟩,
⟨5911,0x5240e406a02480dc05202400a0030010005,8,0x196c04c40b1953500385580aae155b⟩,
⟨5913,0x6eab5e9ac711087803200e106082f01700b205802b01480a004e024410e07203801a80c0058027812406e0290120050010005,19,0x48186358bd4199a05880b1826c2e2e405819e0e341a3442b09cc875d2d8a34f4b6215d8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5913,0x1b2212588843c019006082ec1700b005202440e0060027812406e0290120084032014,42,0x108162064e2efc2c8049400740830a8796d72e321458345054e234445e88bd91661abc34a49b40c21185e5ad09b280181b705ab495096bf2d845b2095b12d41fc6323cb6096bd2d524da427c0297⟩,
⟨5914,0x36440bb05c02c014809104401c0080021,66,0x48b052f1a0e34f49ff970a27f231786440ac82e325c545bd0e461c86378479389a522f45ad8b6214de1a524da06108c2f26ca36e050887252c5658bcb0f162a2bce59b0b1704d1019e0060b5692a1256c4b507f191a22d62323cb869716141a45ec8be11662522287c34516b42d7e5b08b6416c12d7a5aa45111369⟩,
⟨5915,0x1bd7d916b1c0b404901c00dc04801900a0030010005,7,0x2efc24a016204180084a878516⟩,
⟨5916,0x369daf4d6388843c010007083341780b80590290140091030012408a005,7,0x48186358bd4199a05880b196c4⟩,
⟨5899,0xd9102ec1700b00380100042010,86,0x24a01a202620830aab15312a140070135971c1a344e643ae96c51a7a5b5cb8d9717202c0cf071a10a816f45c6428b0ac82e2a0ed87118e262e340a5c27c0c8f019e1344b8697162e1659b0af395d82c3c58bcb17162b2c5858a850689a50d1446888bd117c22f64598b5b0d5e2d825af4b548d2926d0287c9b496b1184230bcb5a13651b70006800c16ad1fc62844392929107744a84b5f96c22d904ad851112d4⟩,
⟨5913,0x1c80d406802c012408803801b80a404801900a0030010005,12,0x9280688098820c2aac54c4a85026b04d80070b8b801a⟩,
⟨5914,0xbb02480c404200d,47,0x54cca86006104221e2c2c80331064e0b342a70976019e0060b5692a11fc64688b5882970a2c5b04b5e96a9185e134489a16b416084d4cb85874007d61c9494892b625a826944338a1f2d7e5b08b64039726d24da05110846⟩,
⟨2577,0x5d8124062021,71,0x1af824606c917062a7c5d38cc8284c2df424a004e1210346859c0bbf1af65b140b0816202c65b5cb8c971b2e2e5c68582051622fa4598b620d5e2d825af4b548d29185e28444bb1353019e0060b5692a11fc64688b58931711764c6014b84d122685c2c3a003eb26d0269450f93692d681c9494888671444211895b12d42d7e5b08b640397⟩,
⟨919,0x2ec062021,52,0x122c14bc6838d3d2e140f846440ac81422323c45d84d12e1a4c609a991342e160ee83a003eb0e4a4a446dc0c212d5a30bc50f8d2925425ad0b5f96c229bc5b201cb96c42d825af48be13682d524d948b30a22108c1a284d292d4256c3f8c9b48867⟩,
⟨2118,0xda76c874dd9d110488142f013009401e40e405801d00dc06202900c8028010005,17,0x43b0f4c1b583c5895119b608f40308cc80742093c27c08290f020fac08c80cb⟩,
⟨2118,0x34dc24b05d81a80b004801b80c4052019,63,0x58bc50d0e1326a64fcc6bd884627fa0ed88518ac82d84346861094de2d9023246af96c51a7a5b40ada953a2a665b5ca86950c2a145424a8780e110ce0e5c9b282cd0a9c45f08bd91662d885b04b5e96a909f00a5c50f936910521e043a00c2f2d680ee81f59368134a00606dc16ad25424ad896a0fe3⟩,
⟨2249,0x6c8b4da24b07c83681820be058024410e05a02c8120080019,12,0x2e142b209cd108419645b082990c212d905b04b5e8c1a⟩,
⟨2249,0xd36892c1f20da06082f81780b0048821c0e005a02c8120080019,16,0x298a4d146bb168e2c5658b0b150a1a273a34fc46493531b065b04b5e8c1a⟩,
⟨2577,0x3647ac707c03241820be058024410e07002d0164080019,8,0x2e144e6484205260a5435f069f8c1a⟩,
⟨2249,0xd36892c1b40c105f02f016009104381c00d405a02c8120080019,16,0x7c2341c8420cb20a5e14c861094de14222b20b61052911925b10b6096bd⟩,
⟨2577,0x6f5b69dac7d3708142f013009403e81e20c105f02f017007902d016008003a01b00c40520190080028010005,27,0x4dd4a5a96991b4058ac6b48d6d199a28683658cd01b58066c4a8023d00c20e8443396c42d8c13e000d01192a545b406af96d7⟩,
⟨2118,0xd37092c17606a02400c4052019,63,0x58bc50d132f273a4fcc6bd8a1127fa2b20b610d1a18425378b6416c51a7a5b4098c15b52a7454ccb6b88842a1a5430a84950f108c03844648db800300ee8b568c2f0e800fac50f882925425ad04d292d4256c3f8c433839726ca0b342a7117d22f845ec8b316b626d05b10b6096bd2d524da43c08297⟩,
⟨2577,0x24b08c027813808a02c00a4040019,10,0x2d296ad08aa178400c02180450038427c0297⟩,
⟨5914,0x1a6fca4892c1920bb03500c4052019,40,0x210242109ce8d041a7e0ee450e0c8e0a525c20b7f88f20c6230b09b396ad134a219c8c696c12d7a5aa49b487810a743570a700a112a1e5b5cb6816c82d845afc2c311660a9c46881cb8fe3⟩,
⟨5916,0x1a6fcbb892c1920bb03500c4052019,45,0x168e268a58acb16162a14324e749a98d041a7e287064705292e1023c83188c2c26ce2694433936522f845ecb6096bd2d524da43c0853a1ab8538060d0a112a1e5b5cb6816c82d845afc2c311660a9c46881cb8fe3⟩,
⟨5917,0x1f20e807083681b00c105f02f0160040,8,0x2d1c4d14b15962c2c5428649cd1353⟩,
⟨5918,0x36a1a6fcbb092c1920bb043816808003601880a4032005,52,0x2c46228c1dc132c26320fa445e878814425c743d0833100422a28647140317de2f0029205291844269495b086726ca4da08be117b2d825af4b54936929c03068508858622cc15388d10fe30232085c06582972a1e5b5cb6816c82d845afc1cb84f8⟩,
⟨5919,0x22110e87e01f20f107403681b00c1,3,0x4d149ce9353⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3880,0x34de24b06482ec0d404001b00c4052019,69,0x3921e503238030852a0eee35f0b8f96902c7e58f0b1d96231c28384c8570d041a7e0ed81dd05e12e105bfcb5989e70ad830bc2e40bde2e3c269496a086726ca0b348bd117d22f845ec6ae0d1b2d805380a9b0c1a142216188b3054e234436e010b80cb096400e000c171a1fc6543cb6b96d02d905b08b5f839709f00a5cb8e08c1⟩,
⟨3880,0x1a6f125832417606a01b00c4052019,60,0x11484cb0b118bef2632384c2948c220f8042b861787a1076c0ee86820d3f11e41cc41f6073310883ca046089a525a84ad89b2936822f445f48be16c12d7a5aa49b487811ab8538060d0a110b0c45982a711a21b70085c06580182e343f8c14b950f2dae5b40b6416c22d7e0e5c27c171c⟩,
⟨749,0x1a6f125832417606a02080c4052019,74,0xa3417001c845a10b48167a166c3c60a4e163f2c7601e819e0c8e1c2c2fbc70a02ed0b7814902948c222146164061782c2076c0ee86820d3f11e41cc41f607331088269496a086726ca0b34b6096bd2d524da43c08d5c2d80538060d0a110b0c45982a711a21b70046410b80cb2e38124001c00182e343f8ca8796d72da05b20b6116bf072e13e014b8f28⟩,
⟨5888,0x1a6fcbb092c1f20f107403241760b004381680b205602000e006e02400c805c010005,39,0x2ce0a1313171c84129478c0e160d260ed81dd007a065001c82c8033c143000849f2171d151432385e00524256c3f8c2a7136522fa45f08bd91662dae5b40b6416c22d7e30680658490⟩,
⟨5888,0x69bf2ec24b07c83c41d00c905d821c08003701880a4032005,39,0x58bc70990a314340ed81dd139d26a65bfc4f38c2f17bc5c004d2886726ca45f08bd94e0183428442c311660a9c46887f181190070085c06582972a1e5b5cb6816c82d845afc1cb84f8⟩,
⟨5888,0x36a1a6fcbb092c1f20c905d821c08003701880a4032005,30,0x64705242e3a30bc39f97051a7e5c00a0189a510ce4d949b4117c22f61e0460d0a112a1e5b5cb6816c82d845afc2c311660a9c46881cb8fe3⟩,
⟨749,0x92c17606a02400c4052019,54,0x1f083921a7e0ee864717082dfe279c2950c2f0b902f786be05292e000bb42f084901e505c7010b8038019636e000c171a1422543cb6b96d029c05b2068d96c215925b00b5f8846052e13e04d28fe310ce0e5c9b291a20b0c15388be11662d825af4b549369⟩,
⟨2118,0x92c1e20e806c032417605b02000c4052018,21,0xe5420e812f86dc03ba0bc25ab4b7f89e70ad830b061785c817e82f784d28fe3234416188b3054e⟩,
⟨3668,0xcdde5d84960f207883841920bb0300100062029,14,0x1f0908407742860b7f89a5256c219c9b2917c22cc36e0b568fe3⟩,
⟨3880,0xe003841820be05e02c0132040,2,0x89a0a19⟩,
⟨5881,0x3647a6fcdd65d84960e105d82c013209103c81c00d4059,2,0x83a96f9⟩,
⟨3668,0x3647a6fcbb092c1920bb03c81c00d405902000c4052018,30,0x3c403e907d00ee8b7c8f282c5e384c71284d11ca836e0b5689a51fc6219c9b2936822f845ec8b314e32d804f906470c04108c4ff060d0d3f⟩,
⟨3668,0x1b23d37892c1920bb03c81c00d405902000c4052018,21,0x16f31d7a44a050e04cf1ca84f906470c04108c538c9fe16c010ce4d948d1058622cc153860d0d3f⟩,
⟨3880,0x1a6e12583601920bb02000c4052018,27,0x3d04af80e432c583c9c5068db8076c0ee81dd91342d5a13441f58a1f25425ad04d292d4256c3f8c9b4886726d045f08bd9166⟩,
⟨3668,0x6c8c4960c905d81e40d405902000c4052018,24,0x1b705c38b5683bb076c13449b3873f07da5c14a718e542d803ca04d28fe310ce4d949b4117c22f645983c08c1a⟩,
⟨3668,0x364624b05d81e40d40590240100062029,32,0x2e1230706dc0c0629c05b1c1dd03bb2d5a134461796c207d6287c95096b415902b2472a09a525a84ad87f1886726ca5aa49b4936822f845ec8b302ed⟩,
⟨5875,0x3647a6e12583e41b00bb02000c4052018,30,0x7a00e431be64e747938e1e141a36e069f83ba07764d4cb5684d10e800fac50f92a12d68269496a12b61fc64da4433936526d045f08bd9166⟩,
⟨5888,0xd91e9bc1f20e806d03601820be05e02c0132040,12,0x2d1c4d14b15962c2c5428689ce8d3f193a3238b8e9135⟩,
⟨5897,0x674418004001d00c4052011,3,0x1e201f483e8⟩,
⟨5914,0x5f010007d03601640aa03c,3,0x26c05ed8bd8⟩,
⟨5916,0x6bdb59223111087e03ec0fe07c83a01b00bc05902b0150099044021c0b4054,14,0xa5893131d24484c9a40f37217251788680bfd17aa2f0089a95f3⟩,
⟨5916,0x6c8f4df97612583e41e20e806c03241760b005402640b4010,54,0xa1092e928244b24a130e4203484c5c91f14ae265851a49a410dc1e6e3a4c783144417ca5c70a6b93452d085a40b43167a2c2257ccb1f963c2c76384c76910a30774389400d0db800305ab496a12b61fc645e88be917b22cc5b08b5f94e32d8044d46111365⟩,
⟨5918,0xd91e9bc4960f907403601920bb04c8100062029,17,0xa1c2e385c2469f8c2f0e7e2860b8009a5256c219c9b2936822f845ec8b30781⟩,
⟨3668,0x1b2312582ec0d40590240100062029,38,0xb178a1a1c264e7485193531a7e0ed81dd0db814305c20b7f96ad09a2133cb8f140329c6346c56496c02de635f072a09a5256c3f8c4339365234416182a7117c22f645981768c1a⟩,
⟨3668,0x12582ec0d40590240100062029,10,0x7940ac82d7e5b08b640e542d524da41768c1a⟩,
⟨3668,0x92c17606a02c8120062029,28,0x191c5be46020d7c2e38341069f94e02d905b081dd0ac91ab85afc2688c2f26ce20a447903ec1088395060d09a510ce4da03c082ed⟩,
⟨5875,0x364624b06c032417606a02080c4052018,32,0x191c41d45208e530eee384c6be10a31b705c70a7196c2076c0ee8b5693fc2d805afc2688c2f26ce34fc41488f207d821104d28fe310ce4d949b40781⟩,
⟨5881,0x1b23d3783c41d00da06c0324160099048821c102079,17,0x12ee1b4c36846500c9f191c41d4b420e532c7e384c76910a32da0538cb600e25⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5920,0xd91e9bf2ec24b07883a01b00c905d82641020790340100062029,50,0x98d90e81d244c5c9f38da61b42384cb4c961e1940327cb17962b2c54323850d06e422505c3889a023d2e1209e41dd16f91c4a04646dc00182d5a26947f1886726ca4da0166854e22f445f48be117b22cc54d8b6b96d029c65b003aa0dac⟩,
⟨5920,0x364624b07883a01b00c905d82640f206a02c00c4052018,43,0x434079b8bd51d2405ec98b93df27ce44a070a170e1c4a005cb1e95f01b6458b0b150a1a22682870b900dac129c30884230fe310ce4d948be917c22f64598b6b96d02d845afca7196c00ea81ddc79416f3⟩,
⟨5921,0x24b07903241760990388100062029,18,0x6dc170e2d5a0eec1db13670e7e0fb4b8289a51fc6219c9b2936822f845ec8b30781⟩,
⟨5920,0x6c8c4960d806482ec13206a02c00c4052018,11,0x35f0b8f17201a0834fcb908d5c29c65b0079416f3⟩,
⟨1767,0x364624b06c032417606a02c00c4052018,52,0x25dc36986d08ca0193e323884206e71b5825383bb87541af85c7cb4216902c7e58f0b1d8e14108c428c6820d3f076c0ee86dc0a182e105bfcb5684d1099e5c80a7196c22d803570b5f8f282de6269495b0fe310ce4d948d105860a9c45f08b316d0⟩,
⟨1767,0xd91892c1b00bb0350120062029,34,0x6f98e1e141a36e0a7003ba077644d0b5684d12d840fac50f882925425ad05640ac90dce269496a12b61fc6219c9b296a926d24da08be117b22cc1e041768e54⟩,
⟨2118,0xd91892c1900bb0350120062029,61,0x17b212e2f546d090d0193e36b079b16832be02538721962d2c581dd43aa0f271c3c28346dc0018157231c4b880c22229e538069f83ba077644d0b5684d1185e5b083a003eb143e20a495096b415902b244d292d4256c3f8c43393652d524da49b4117c22f645983c082ed1ca85b5cb6806e7⟩,
⟨5875,0x364624b06c83241760990240100062029,65,0x91e1b3e46e480b09261c685c543be95e72d325760b4f16632c3c5300a5b8e461c8658b8b15962a2e1c428c78f0a0d1b70308869f83ba077644d0b568c2f0e800fac50f92a12d68451089f0ab9227a3e3056289a525a84ad87f1886726ca46882c3054e22f445f48be117b22cc5ad89b416c12d7a5aa49b496d0⟩,
⟨5904,0xda86c8f59210007883a01b40d906803241820be05e02e01640b0054027013008804381a0080005,22,0xaf8cce152652d86b68f6d216a3c18864144b240e486469992ea2d0658f4b16962b2c582868b6b96d0⟩,
⟨5920,0xd9181fc0f206a03401840b0038,2,0x9458ca0⟩,
⟨5922,0xd9189984961f008003fc1f40f207883a01a00b0,3,0x52c0b7092eb⟩,
⟨5923,0x36a1b230ff04001fe0fa07903c41c80be03c81a00b0038,8,0x1ade4e044a894b0199c56dcb6b96d0⟩,
⟨5924,0x7f83ec10007f83e81f00ee073036417c0b6,4,0x262451889c0937f⟩,
⟨2118,0xd91892c17606a0240100062029,70,0x9059421275c5048a1314322e4852c4b91969e2d0c5a04b4017221b4c5c8098b931826b04894b8807770ea835f0b8113f01912428c68216c21a7e0ed81dd14df1ab85afc6dc001814305c20b7f96b52d685ab426884cf2de6269495b0fe310ce4d948d105860a9c45e88be917c22f64598b6096bd2d524da43c082ed1ca85b403738846⟩,
⟨1767,0x6c8c4960bb0350120062029,11,0x2b14268882911e4211837389a526ca4da03c082ed⟩,
⟨749,0x4960bb0350120062029,17,0xac41e50134441496b415905afcb6116c80dce0bb43c089a526ca5aa49b49368⟩,
⟨1767,0xe083c81920b805802a4114087,6,0xa538ef01f6a5850b17962c⟩,
⟨2118,0x6f5f5e9ac7ce883e01e40f007303901000720350080032014,9,0xcb519a433a42150d0d1a2e52aca5616c4⟩,
⟨3668,0x1bd7d7a6b1c10007d03c81c80e206a03301840b40580100064028005,14,0x5de0452095e32e402f096219a4109001d8d6908541420a8795b7⟩,
⟨3880,0x1bd7d91092c17608003e81c40d20650308160062014,21,0x5900c0017245df86470c8c11484258a8e072e5b04b5e96a926d230bcb5a16bf2d845b206591591⟩,
⟨3668,0x1bd7d91092c3900f8074032418c0bb048822010007d03881a80cc06102c00c4032014,33,0x10a01eda2cd454981790d3e3ca06618e5426d03578b6096bd2d524da46108c2f2d684d9400c16ad25425afcb6116c8256c4b507f182b22a1e0b342a70397⟩,
⟨3668,0xdebec884960f807803901920bb05482600fa06a0308160080031,65,0xbbf08a412bc5470952084810a82840cb41a0e3950b20105d1f5c58207738fb524f83c246790846072e4da02c3054e2d8835446af0c21185e4d9471384d1019e5ac4b5a11a2003032c85068dac14341b9c6dc16ad25424ad896a14de2d825af4b548fe310ce45ec93a0a1f26d25afcb6116c822f84598a8795b7⟩,
⟨3668,0xdd5ec884960ff06c83241760a904c01a8080031,62,0xf5005e2dde11488898bd42cb64818b0b161324f648707780e541b424e889cf89a5072e0b342a7117a2d6c4da07138c1a27e6308461784d1019e5ac4b5a11a2003032c8644136514341b9c6dc16ad25424ad896a14de2d825af4b548fe310ce45ec93a0a1f26d25afcb6116c822f84598a8796d7⟩,
⟨3880,0x1a6e12584601e40c905d82e01520580188064028008,24,0x115c3b987b084b21108082c0f509a510ce0e5c166854e22f445f08b316b626d0389c6dc16ad25424ad896a0fe3⟩,
⟨4371,0x6c8849616008c03641920bb05481fc0d404001b00c4032014,61,0x16401f5c3db46848baa176c345c323850817ea4ef42120bee28943a6025914642e2a22907730f61110823044d2839722f445f4b5b13681c4e30689f98c21185e5ad06590c8826ca36b050d06e71b705ab495092b625a85378b6096bd2d523f8c433917b24e8287c9b496bf2d845b208be1166⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨3668,0x6eaf64424b06c83241760a904c01a8080031,44,0x13800bc022885c20b202efc21300e6222601780298f281b4c3950ac8951c2a1e5b5c1cb94de185e306864416c12d7a5aa49b284d1019e5ac4b5a11a200305ab495092b625a83f8c93a0a1f26d25afcb6116c8⟩,
⟨4371,0xdebec884960bb03c81840b004401b8080032014,23,0x11442e10be30b202efc21300e62d825af4b549369185e5ad000c16ad25425afcb6116c8256c4b507f1950f⟩,
⟨4371,0x1bd7d91092c1920bb05c02a40f206102c00c4032014,35,0x22b87730f611108444c259005e08483ca0a8789a510ce0e5c8bd117c22cc5ad89b414de2d825af4b5493690030389c6dc16ad25425afcb6116c8256c4b507f18508⟩,
⟨5875,0x34dd9fd12583c81920be05c02c81600a904b021c074036,5,0x8ae1dcc3d844420e27⟩,
⟨1067,0x364424b08c032417607903501840b004001880a0032014,55,0xe6c215953b2b6a112c22785c217c616405df842601cc5bcc259005e04f0109079409a5072e0b342a7117a2d6c308461796b426ca00606d60a1a0dce36e0b5692a1256c4b50a6f16c12d7a5aa47f1886722f649d050f93690e545afcb6116c826d045f08b30508⟩,
⟨1067,0x364424b06c83241760980350100062028,66,0xb0a16081ec64174442042211880e6c67b09672b6a54e8a86950c08564a082840d1a1af65b1472a0dac143428343739274143e269443385860a9c45f08bd91662d6c5b10a6f0e271b701ca89b40c1a27e6308461784d1019e5ac4b5a11a200305ab495096bf2d845b2095b12d41fc632c864416c12d7a5aa49b49365⟩,
⟨2244,0x1a6e12583c81d00e006483001760b00548260122036,29,0x11101e3a5828aec16162c26390c7ae96f31dcc3d809358884134a46882c3054e22f445f08b316b626d0389c6dc16ad25424ad896a0fe3⟩,
⟨3668,0x364424b07403641920c005d82e016e0a904c02440e0031,57,0xd3d2dae428ca878f6d01cc4ef45f7144a28c839207248f1d22205828aec16402c2c584c7d70f5d1dcc3d841cb91a20b0c15388bd117c22cc308461780181c4e306826896b4118832c864413651c5e219ca6f16c12d7a5aa49b48db82d5a4a84b5f96c22d904ad896a0fe3⟩,
⟨3880,0x26612586a43200fa07403801920c005802b013c09c04c0244110087,16,0x16a638d07b690a028242ce072494261e3a39b0888163f2c145760b0b1613⟩,
⟨3668,0x1b2212583a01b20c906002ec1700a904c02440e0031,37,0x11101e3e582472314a2294a3d747780e731e504c5c72a0e2f10ce46882c3054e22fa4598a6f0e271b705ab495096bf2d845b2095b12d41fc632c864416c12d7a5aa49b49365⟩,
⟨4738,0x3901900c603a01ca0d006483181600ac04e024411c088,4,0x275c40587b68f18⟩,
⟨5890,0x4cc24b07d0344192091,4,0x2824509885010a1⟩,
⟨3639,0xd406401e40e807003401920c005802b015209e04e0260122087,14,0x94115d82c7a5288b0396082c0c444071b8e731c8c3bb07ae8e27⟩,
⟨5904,0x6b1c2320fc077833c180070030810406e020,6,0x69e94322dae18c8a8796c4⟩,
⟨5904,0x6c884961a807403641920bb0548260082031,91,0x35a46d00d7b021e036815881060b7817802c804262e2040fca130b4226e04644a031412166a2f50a2513c1275c4ef47b6963d2d325978a51164d2c825794af215e31c6e3bb07230f5d1ce60e5c16685860a9c45ecb6216c61c4e36e060d13f3184230bc06796b123440060b568fe30a0e1344b5a08c4196432209b294de2d825af4b54936910ce4d60b81131724d63950538084407740fe89b409a525425afcb6116c8256c4b508be9166⟩,
⟨1067,0x6c884960d905d81a8090031,46,0xaf38f282c2c5c4098b926b1ca80ee868403fa14e021102158cb219102b104d2886726ca46882c3054e22fa4598b620d511abc5378b6096bd1c4e36e0b5692a1256c4b507f1872a2d7e0bb49b40ac82d845b20b549369⟩,
⟨3668,0x92c3220fa07903a01b00c905802a4122087,6,0xb8113171dea3d80af28e27⟩,
⟨5904,0x26612586401f40f207403801920c005802b015209e04e0260122087,4,0x1c6e3ca0b810e27⟩,
⟨4371,0x364424b07403801b00c906002ec15209804881c00d4031,63,0x2fb89960d1701cc3920889950f1e3a5b5c8880d3e1a7a5828aec10a32c2c584c76f8f5d1dcc3d8493593172e2023102990c1b072e4da02c3054e22f445f0b6196c4184230bc9b28e271ca836e0a6f16c12d7a5aa49b4917d22cc219c26880cf2d625ad08d100182d5a4a84b5f96c22d904ad896a0fe3⟩,
⟨4371,0x1b2212583a01b00c905d82a413009103801a8082031,62,0x4ab15b71ad229682978ce32dae36846838d0d1a7a5088791920b275c49d49ac101624383bc078c14a22c7858ec7230e731de83eb8aee161721440ee0889850714e04688b620c21185e4d9471384221ca836e0b5692a1256c4b507f194de2d825af4b54936922fa459843384d12d685afcb6116c8⟩,
⟨5925,0x1e40e806d03601a00c905c02c0152087,9,0xef0294c3b9cb0b963f1dbe384c77a0e27⟩,
⟨2249,0x364424b07402ec13009103801a8090031,51,0x2d1059a8d3d0c8e193085010a3176c5c9460d8dac14322868ac786e72a7649d0464839b143e444c2688867072e4d948be117b22cc5b0ca6f16c12d7a2b20b5493690e540bb49b40c2f2d6836e0b5692a12d7e5b08b6412b625a83f8c2158422⟩,
⟨2249,0x1b2212583a017609103801a8090031,49,0x10d01bc8512887389282c2438e487410441ec63a487730f611d464c5c686970221465c9489784291192219c9b2917a22fa45f08b316c429bc5b04b5e8e271b705ab495092b625a83f8c39516bf05da4da056416c22d905aa49b4842b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2249,0xd91092c1d00bb04881a8090031,68,0x177e2e105a106470c985634a858424092a58487ae8ee60a0014c8065931711822cd45bd0dac2088130460d9702214042845db0a1a141a2864b9286e724e8287c42208c910ce0e5c8be917c22f64598b6194de2d825af46108c2f2d684d9400c0e271b705ab495092b625a83f8c39516bf05da4da056416c22d905aa49b4842b⟩,
⟨3641,0xd916b1c43a19806d036017c0b805b82c814c099047022010e037,7,0x512886809281e6e43a0749161e⟩,
⟨4327,0x3757b22d7a6a6c3f81ec0e406601f40f007403801b40d806b03441920bc05c02b013208804382000c2020,21,0xda126e02d209538b35277e4ec49d60f6e1d30311c79b864321a02fb8a2516c12d902ed8ac896d7⟩,
⟨3641,0x6c8b5e9a9b10e87f03d81c80cc03e81d00e006d03601a20c905f02f01700b2056029813208e044021c10007003080dc040006,9,0x1a41d263c188738d3d27ce4c5c71c96c1⟩,
⟨4183,0xd916b1c49623011088003f01c80cc06382020fa07403801b40d806883241780b80570278138099048023c110087,27,0x52689969328262e4dc086f944a282446449e093b521a043705be93e11c1e3db879b9057171c41007248e4329bc58c4b2f1699⟩,
⟨3641,0xd91092c35210107403801b00d106482ec1700a905082400e0020,79,0x16402ff00990c925644a8e0b422dae36845ea0b7d1a7a4dc08c88b3527624ef09f393c227824eb0a5113171dd63b9c7730e3920ae10a482e96a62d1e58fcb0515f22d3259d4b2f15dd2c2e5854b0b16132c244da08d105860a9c45e88be917c22f64598a6f0c21003400607138db82d5a3f8c1dd12a1256c4b505db0c1b185e5ad0b5f96c22d904d94b6196c12d7a5aa49b48dac⟩,
⟨1067,0x6c884960e805d81a8090031,49,0xd0d27ce52ac98b8ee71dcc3bc07ae8e391434283450c97250dce49d050f83fa0774216c46489a510ce0e5c9b2917d22f845ec8b316c429bc5b04b5e8e271b705ab495092b625a83f8c39516bf05da4da056416c22d905aa49b4842b⟩,
⟨1067,0x364424b05d81a8090031,51,0x21180658dac0982286850692742dae287c6a8085b108852b0b178d08250249f093d927d158c10ac00c0c212d5a30bc39512a12d682b20b5f8d512d843578a6f16c825a84ad87f18867072e4d949b4117c22f64598b6216c12d7a5aa49b482ed⟩,
⟨1285,0x69bb3a20f306482c01520a1048821c0f2040,4,0xa0a130445d8a17⟩,
⟨2118,0x6c8c4960e906482ec152031,48,0xa6c14342688f3621aa5b64b0a15f01c8c390cb15962c1e4e283428292741b70287c61116ad10b6211061793671af852a869f96b5250249f093d928024fa3e4894192d4256c3f8c433936526d045f08bd91662d825af4b549369⟩,
⟨2249,0x6c8f4df9ba12583e01920c105d828012208803881a80d0031,32,0x193032384a70c610a521420268970e256c219c9b291a222fa45f08bd91662d825af4b549369185e5b08b5f94e32d80211000c0db82d5a4d9c7f18d7c⟩,
⟨2249,0xd91892c1d20c905d81a8062028,32,0x12ca32602840c8e09a2421083a08c9076c0ee83800d7c07ce2110a018d3f1a365b08617936727f85b00b5f87280e4a211868109a525a84ad87f19368⟩,
⟨3641,0x1b23d6483c80f207103501840b4019,5,0x9651930142067c0d4a⟩,
⟨4183,0xfd07c83a01b00c105f02f0160040,6,0xb17969114344e549d01353⟩,
⟨4327,0x6f5f59224b07d038010007d03881840b40380100064028005,13,0xbaa0c8e230425700e61780114802f04240076543cac88524⟩,
⟨4327,0x1bd7d64e6e84960e005d82000fa0710308080032014,19,0x164030005c917cc19183238baa11821400873917d22cc564400c16ad26ce3f8c2920c2f⟩,
⟨4327,0xdebeb2737424b07002ec0fa0710308080032014,2,0x64c90e7⟩,
⟨4371,0x6c8c4960c905d82a014209103881a8062028,38,0x8738da120ae4fc06be0e39191c033c268908420e81c004220867072e4d949b411a222f845ec8b316d72da02324b588c2f2d845afca7196c00e4a4ad896a00182d5a4d9c3940fe3⟩,
⟨4736,0x1b50d91eb241f00e003e81c80d406102d0080032005,17,0xca095e33904b109560848327c6b485081af8543cadb96d72da036900658524⟩,
⟨4739,0x6c8f4de0f107403801b40d0064828413c09c044021c0fa06a02d0080032005,19,0x5c7c88816902c1658fcb1e163b1c2638509f81280191c3570b6116bf1a36538cb60053a⟩,
⟨5926,0x1b7eda86c8c4961f80f807b832018c07d03e41e20e807083601920b00570270122087,15,0x390879192c9295c5c88a5f931725d64ba899993f42938538c71010a3⟩,
⟨4739,0x6c8f4dfa43cdd092c1e20e806482ec14209103e81a8062019,60,0x20a16405e00497095e18d42120a3b14b414a46be17262d085a40b3d09bb0a0e58fcb1d8a212bb857a070a108407704fb894180cb25a8219c1cb9365234416182a7117d22cc5b04b5e96a926d2543caa815b72dae5b4061796c22d7e346ca7196c0003010887100db82d5a4d9c7f190a3⟩,
⟨4739,0x4960c905d82a014209103e81a8090031,58,0x45211310f8035bcb7109620c2030104dd8d69149625b4b118c8e144235f0709907507765c7056284d125063690433839726ca45e88be11662aa056dcb6b96d011921c983949368185e5b08b5f94e32d801c9495b12d4084438806dc16ad26ce1ca07f190a31a7e444c176842b⟩,
⟨5927,0x36a1b23d4e88743e00fe07e83c41d00e006d03601920b004f026410e07903b81a40b4005,17,0x12e52846438c0bd8e931e122f005f78ce417f833a86b796d72d8430886d316d0⟩,
⟨5927,0x92c1920bb054028413209103c81a8090031,70,0x79b8e92226243403e00bd50c202f8c4e009622e4e5b7c6d312ee2d0830104b68a412be658fcb1d8c8e1442384cb7c8ed220ea0eec56289a510ce0e5c2c3054e22fa4598aa815b72dae2324393072926d05b08b5f8d1b29c65b0039292b625a830886179365003010887100db82d5a4d9c3940fe3214634fc88982ed1b424a0cb68042b⟩,
⟨5928,0x34de24b0a603f41f40f207883a01c00da06c032417c0bc0508278138098048821c0e005a02200c405000c,28,0x188e0c589b91562166c34cc9ac1537212e4ba850d039b273c29c088816842d3258bcb05963f2c78384c70a08672d7e108871010a3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5929,0x353a22c0a605281fa0fa07883a01a00c105f02f016009102d011008000c,13,0xc47062c4dc859b0d3326b0425c9750a1a2d0858b8b4e139e⟩,
⟨5930,0x1b7ed91ea743e010007e83c41d00e006802c012207a03c81840b4005,12,0x17ee2f00650017b1a70369884b92eb25dc5b5cb6816c2⟩,
⟨5929,0x6dfb647a9dce883e81d00e006d03641a00be05e02a013809103e01e40e006102d011008003a01880a0018005,28,0x23225080a2b137526e44d6050d16992c5e5a04b42972a2cc25ca44c015b82ac44e78a9b87000736219cab716d7084434fc6d096d0⟩,
⟨5931,0xdebea7737424b07003301760790308104032017,13,0x4910b202f00083017b166c547061796c200305ab49b38fe3⟩,
⟨5932,0x7f01fa0fa07603641aa0bc,3,0x4dc0a2b1458⟩,
⟨5928,0x6c8c4960e006482ec1500a104c02440f80790350160062028,73,0x1430284c339059c095602f02f8c5ea972c25d2508cb9588c12dbe369897696832d325824b0391101496290453817292e5032384d2886726d016182a7117d22f845ec8b3156e2b6e2324b6116bf1a36538cb600725256c4b506110c2f26ca36e08518d3f2226368421200cf2d624688029805e00760e5ca8796d72da0142026880182d5a4d9c3940fe3⟩,
⟨5927,0x4960f806482ec1500a104881a8090031,65,0x8c128242394a130cf21c8452a478c0a5b296a40586d312ea2df64bb8b42163f14425770af40e14293a42101dc13ee2e5014a426897271af8219c9b291a222fa4598b6096bd2d524da4464872626d030bcb6116bf29c65b0039292b625a810887100db82d5a4d9c3940fe3214634fc88982ed1b424a0cb68042b⟩,
⟨4371,0x24b06482ec1500a104881a8090031,48,0x22205c989ca96842d2059e8b0595dc2c7e58ec7098e141c2c5c709f817271b424a0c8518d3f2226219c9b291a20b0c15388be91662da0232461796c22d7e346ca7196c00e4a4ad896a042b084438806dc16ad26ce1ca01768fe3⟩,
⟨4739,0xdbf6c8f53ba4312583f41e20e807003601920bb050024410e06a03081680b0031,40,0x11822ce0b6f8a41167435f0510864729ac4e786d61097171040585bd94261b4c38d073612ee2bb857a0b420e131cdc428c4d292b610ce0e5c9b291a222fa4598ac896d72da05b08a718e20⟩,
⟨4739,0x364624b07e83801b00c905d82a014009103500c4050019,29,0x10571af81c0071c88441a7e4a0c292086722f845ec8b308c90e4c4da061796c22d7e538cb600db82d5a4d9c3940fe3191c1c9495b12d4⟩,
⟨4739,0x1b2312583f41c00d806482ec1500a004881a8062028,22,0x7298e13214634fc64e84d12506219c9b288c929c65b007100db82d5a4d9c3940fe3191c1c9495b12d4⟩,
⟨5927,0x364627e12583e81c007f03c81a40c20580278104074020,10,0x59d0b380c8e23045c416df2b225b5cb680a4b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<93 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7800ec01d0039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006cb8b971b2e32006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xf401e403c007700ec01d403a007300e45ca4038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a6014802880502e08013c027004d0098012c02500490090011c02300450088010c0210041008000fc01f003d) else (if page<3 then 0x17402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c0214042008301040204040007f00fc01f403e007b else (if page<4 then 0x18c203e007b80f601ea03d007980f201e203c007780ee250003b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c30184030406000bf017c02f405e00bb else 0x26c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b02340464b890118022e045808a811402260444088010f021c0434086010b021404240840107020c0414b72010402060408080810001fe03f807e80fc01f603e807c8e61))) else (if page<8 then (if page<6 then 0x2ea05d00b9970602e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a0013f027c04f409e013b027404e409c0137 else (if page<7 then 0x36a06d00d981b2036206c00d781ae035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb16ec032a06500c98192032206400c7018d0318062c0c501890310061c0c301850308060c0c10181030005fc0bf017d02f85ca80bd817a02f205e00bb8176 else 0x3ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6)) else (if page<9 then 0x46808cc1190231046008bc117022d045808ac11502290450089c11302250448088cb8a02220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f6 else (if page<10 then 0x4e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235 else 0x5680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b0275)))) else (if page<17 then (if page<14 then (if page<12 then 0x5ec0bd417a02f305e40bc417802ef05dc0bb017582ea05d20ba017382e605ca0b9017182e205c20b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b5 else (if page<13 then 0x66c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f7 else 0x6ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337)) else (if page<15 then 0x76a0ed01d983b207625c701d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0396072a5c2c1ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc0377 else (if page<16 then 0x7e80fcc1f903f107e00fbc1f703ed07d80facb7f83ea2e120fa41f403e707cc0f941f203e307c40f801ef83de07ba0f701ed83da07b20f6041a03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6 else 0x86610c82188430085e10b8216842c0854439c2140c02084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc883907f00fdc1fb03f5))) else (if page<20 then (if page<18 then 0x8e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434 else (if page<19 then 0x96612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126424c0497092c5cac24a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a8474 else 0x9e413c427804ef09dc13b427604eb09d413a450884e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4)) else (if page<21 then 0xa6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e0a3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430b78850b0a14142428405070a0c141028185010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e85c30b8384f3 else (if page<22 then 0xae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc71c8532 else 0xb6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b90571))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xbe017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b1 else 0xc5e376031716da0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f1) else (if page<26 then 0xcca199033186620cc2211c33016d82dc05bd432f865e0cba4a44b89865c0cb6196832c86580cae19584ad03970caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f96e80c7c5b7831e863c0c7618e8b9386390c7018dc31b06350c6818cc3190630 else (if page<27 then 0xd401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c1e306860d0a1a10b8686832e061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde5bc8337066d0cd819ac33506690cd05bf83338666 else 0xdc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a1))) else (if page<31 then (if page<29 then 0xe3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee232494186f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037306e50dc81b8c37106e1 else (if page<30 then 0xeb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a2874405da1d0c3a1171e0e825c843a017080e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c883908720 else 0xf361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c)) else (if page<32 then 0xfb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c else (if page<33 then 0x1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc else 0x10b0215c42b085510a8214c429062d10a0213c427084d1098212c42508490856444c08916e51090211441b96ea093428c4422084310842104420083f107c20f44bd883c031e20ec41c0835106420c4418082f105c20b4416082b2e0a20a841488f21050209c4130825104820884108820103e207840e881c)))) else (if page<40 then (if page<37 then (if page<35 then 0x112622484488890111e2238446888c111622284448888110e221844288842e2a5bdcb7996ef2dd2220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c423086610ca2190431886110c0217c42f085d10b8216c42d0859 else (if page<36 then 0x11a0233c46708cd2dbe233046588ca1190231c46308c511865bc046108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150231045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250b718429 else 0x1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47888f02de823bcb6e08ee11da23b047588ea11d223a047388e611ca5b8892e88e411c6238876288e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d1)) else (if page<38 then 0x129425244a409472df425184a296fc1288250c4a10941128024fc49f093d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac4950929125024984928924124624884908920123e247848e891c1236246848c96f61230245c48b09151228244c48909111220243c487090d else (if page<39 then 0x130e26184c28984130626084c0898012fe25f84be897c2dcc25e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d65c604b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d2e4625704ad895912b04a2c4ab895612aa25504a9895212a25c804a8094f129c25344a6094b else 0x138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab2e3426a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988))) else (if page<43 then (if page<41 then 0x13fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c8b7e970e13e227c028289ef13dc27b44f603e12e1427ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd139830dc0d689cb139427244e409c7 else (if page<42 then 0x147828ec51d0a39147028dc51b0a35146828cc51916e71d9428c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d90572e3a286850c8a18142e285850a8a14142628485080a0f141c28345060a0b141428245040a072e0028185028a04140628085008a00 else 0x14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b2dba2928b768a491490291c5230a451488290c5210a41148028fc51f0a3d)) else (if page<44 then 0x15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b else (if page<45 then 0x15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb else 0x16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b else 0x17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b) else (if page<49 then 0x17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb else (if page<50 then 0x187030d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c101046303c6070c0d1818302c6050c091810301c3188833180c3014602083a180630046000bff17fc2ff45fe0bfb else 0x18f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a621886290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39))) else (if page<54 then (if page<52 then 0x197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c79 else (if page<53 then 0x19f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9 else 0x1a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf9)) else (if page<55 then 0x1aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a8b758d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d39 else (if page<56 then 0x1b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf97111b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b045be46c08d801afe35f86be8d7c1af635e86bc8d78 else 0x1be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c2810de21bc237806ef8dde1bba37706ed8dda1bb2375c7940dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db6)))) else (if page<63 then (if page<60 then (if page<58 then 0x1c6638c87188e300dce38bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df5 else (if page<59 then 0x1cde5b6441b0e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc0397c72f0e5d1cb8396cb930e5a1cb2396072b8e561caa249cb808e531ca43944b770e501c9e39387268e4c1c965c4071b8e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7038d871a8e34 else 0x1d5a3ab075596f81d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ca839c87388e70)) else (if page<61 then 0x2e4a3bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b247640ec71d8c3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae else (if page<62 then 0x1e5c3cb47960f2b1e543ca47938f261e4a3c907918f2225043c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec5b6c77a8ef41de63bc87788ef0 else 0x1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f))) else (if page<66 then (if page<64 then 0x1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f else (if page<65 then 0x1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf else 0x205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef)) else (if page<67 then 0x20de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f else (if page<68 then 0x215642a885490a8214e429885290a42e04428c85110a12140427c84f109d2138426c84d10992130425cb7d9096212a4250849909221224240847908e211a4230845908a211242208439086210a4210841908221022144840107f20fc41f483e107b20f441e483c107720ec41d483a171620e641c88389070 else 0x21d843ac87510e921d0439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac))))) else (if page<81 then (if page<75 then (if page<72 then (if page<70 then 0x225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152e1e445088911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed else (if page<71 then 0x22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d else 0x235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d)) else (if page<73 then 0x23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad else (if page<74 then 0x245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed else 0x24d80b80935926a24d249a0933926624ca4990931926224c2498092f925e24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d))) else (if page<78 then (if page<76 then 0x25604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c9491290251e4a38946928c25144a249441287250c3b789429284250249fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d else (if page<77 then 0x25dc4bb4976172225d64ba897492e825ce5b8497312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b1 else 0x265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c5098993122e484c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef)) else (if page<79 then 0x2e584db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e else (if page<80 then 0x27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca93942e3e4e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d else 0x27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac)))) else (if page<87 then (if page<84 then (if page<82 then 0x285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec else (if page<83 then 0x28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c else 0x295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c)) else (if page<85 then 0x29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac else (if page<86 then 0x2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec else 0x2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c))) else (if page<90 then (if page<88 then 0x2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c else (if page<89 then 0x2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac else 0x2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec)) else (if page<91 then 0x2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c else (if page<92 then 0x2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c else 0x2dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 44, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5932) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5848, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530) j)) : ∀ i<5932, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
