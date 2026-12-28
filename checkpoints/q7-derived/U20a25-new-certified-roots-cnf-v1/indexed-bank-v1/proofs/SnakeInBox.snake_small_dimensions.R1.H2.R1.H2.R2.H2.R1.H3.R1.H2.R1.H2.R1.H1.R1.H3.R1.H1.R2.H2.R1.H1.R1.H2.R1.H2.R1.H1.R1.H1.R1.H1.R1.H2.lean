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
    let pair : Nat × Nat := if page<93 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x19d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0907025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,521) else (0x3001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c040803015b018601cc31d712080601091202140c0b1503090f0716040609091c190203db2fb103a310542018070233a82a091007183c140a1703040d0d0230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010102a12b0c0210380a055811130b0302a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050601061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f06033485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f13291004210702318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f090810031503050d00,533)) else (if page<3 then (0x1e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040301af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201f008070315050201c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b0220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0042510030c060133a155081311033c07022f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021808050300,562) else (if page<4 then (0x5c5832f519071903120c040b0a1607101a0f18120233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac09760302021107032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c04140b012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c05050909032d31ba02bf01af11101c040807150b0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233fe07020e040501a708020707020f070301e0100b04380c050700,595) else (0x714040b0d050301e30d080720050232f003a641071424060331b87a064017050301b7280818040201c11e020401ef010801bd2001b608120807120e090201da071f030403050202021b060401d603050210080719080301c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a0180370a16221a070133d1611638040201bb140c24040236da25033504031b01eb44221a60031c0917210b0332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e14051400,592)))) else (if page<8 then (if page<6 then (0x5b2d34a30185080220070333f20c0702071101024809012d2d2e2d3284141101f807031e17780d022d34b2042054111f070235aa07010502041d070235a60b0107051c060233a34c030c1018060202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a0180083817050232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b337092106025a3195202009180f30080331b87a0640040431b8220e270307050207220a05309a019e22350307050c1f2f170a0c0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070204872ee903a728084f060333c6280f062208112b0801028f021d11020a0229080101805b150c03091728080130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f2024050c00,627) else (if page<7 then (0x33fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d21920070413060302e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d012d2d33c8072109070d0c07220e090c03200723120201c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c0501018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c0a02019f2f8502cf026227105c08015b018631ad01f0030c090810201f1701180755100102ba33bd14532450060133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0348050700,558) else (0x1c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602070300,366))) else (if page<9 then (0x32db01913f030707070504180a01318a01800d3339050234880180570a1817060131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233fa290503110715070333f701c31d251005037f05040107141c030405080b0201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020100f0504080700,641) else (if page<10 then (0x1b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a80402019720060232934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a0707050418080b00,531) else (0x33ef0f071208071917080230a403e102380710060201c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a080101f00807030213060236ef180f1107090f0702379c041701020c0602018e32211707050336fb1b0a1a04080707012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d031c0207060236cc4d1f0203040d0701083802022020020204a201036201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b02018a01b430e30401bd580f08403f0a0b032d33d901d9020510080741080a00,394))))) else (if page<17 then (if page<14 then (if page<12 then (0x31b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c41060401c13b020401c020020501cf1c02181c050430a201d101f946030e09070401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e060236ef1008070811060336ef1008071108060336ef10080712050401c01f080a07071f07013192740c052a11071911150a0b00,456) else (if page<13 then (0x180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e09130701103002022010020232c401e707030e0c10070132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b41040436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c410c080c0800,438) else (0x180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c04400d0400,406))) else (if page<15 then (0x2f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b050101b401f92eab02d20809100f0e0b080f3f4a0e012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a3019008283807190801019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e02400f0400,535) else (if page<16 then (0x1b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a03032eef03b3374004021030020230b801c00197030320200202200103101010030132e002ca0709111f48180901370b0232e002ca0709111f48180903350b0233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e05024001032008020201bd120e0a180503020602020401030201914d030a12020408090101bd12111f09050601018d33201807050311080030a302da40080199050132af01032eef038a20080189050131e601022f31b9018003012ec602be0a0707020f3f08022f851a0380081f7a060131ad3f0179100500,492) else (0x33a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603028e028f2eef02eb253e0c10410903019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d1019903032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b4006022020020233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e110400,474)))) else (if page<20 then (if page<18 then (0x32e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070132d93303d7280b0617070236e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d0309120309140800,438) else (if page<19 then (0x31dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c050901400103200103020404030102ba01e32eef02eb1411421820280a022d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a3201d1e0109160700,433) else (0x2f85048a02032eef03bb020402eb504f0303202002022018080301348859104e2120060231de2a1907210130200803318a018d330f080a17070202be2e32cb437a050331d8062a1907222f2216090202b37a0212322f090708016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c017092205790801308a01c02018031606022f8501ba01b91739016f0701121b53030101b52eef02f210694806012eef03b33d43040102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c442030012c1a290a0133cd1051030232a7383128040130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f037a020103180700,504))) else (if page<21 then (0x28e2f32f5306f05025a3386405004022d34ce020334817a20030233c60e3248081806022f33f10273040332f94d450303180802020233cf019e030332d451020434c6126e030333e7671f030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a030320010308010334ef01045b34ed020434c20601800110050230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b2507015c59019d2f8602e308220c02280107010204071820120232ac01b0103f03020221080133ae06126f040203b2524103024001020820020131d9052a190708105a080234ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108023298710b05205717070132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083808190400,457) else (if page<22 then (0x818020131df403a202005021509071902050e0b06090130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f8602d2061317190708100a6e0b012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e7018740190600,418) else (0x33c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f030608110b024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e10050131b7186806120c0601328804084f200506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c1b0600,471)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x35ad01840c171907060201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010202aa350201092b060301c03f146804020180601f060b31021d0800,482) else (0x2b0c021038481f05080301b5019d31d00f30030205071f0a26081b0205100235aa0404397f05040117090130a30195019e5d030f11112f170b160c0135f7630c10061d030a11090132e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f040432ee1031601f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a062307181f0b00,543)) else (if page<26 then (0x2eef03b3084f040232b80908460402404002022f850104432eac03ea03032eef03905a030330a3039a0848040331d9023b03033288010502043703032eef03bb020432880c2f0303202020030134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800103400818030134b1370203018a01020180010340100202020e0202040c0202080810030133ae220e560c020b21080002860180600f10063b070101b5328d01800f4011072039090130f30c2801c80f09030514060a0c28081f0910025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f05050706020180601f0309053007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080102e82eef02b337081e7a070232ac0180470830050232f003a740030421172108010180400b34031e060135ec10102638051c070135f760031c060b12070301b55b33e7600324100b031b0a0131a53302d11a6106100809090e070c0232ac01c708300302021a0801318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a070233b301ff2121361030050517200b00,524) else (if page<27 then (0x35ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020534a9087811040501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b060132b801037131b102032eef039023086f05016a010132b80103432eac03b303032eef039023370402712dfe03bb03032eef03902b0303328a082f030231e40718050c2d060231f0054a0a264006010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103432ead01b201f807380603200802020206020204043803010180010320100202020e0202040c0202080830030101b5432eac6b01e30c280188080231d702f21e7a04024331d9025b04022eef01052eac02f04303032eef039023030332b206020332860104329c01052eac03ad020457050232b20e0203328a084f20210500,420) else (0x100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425240700,353)))) else (if page<31 then (if page<29 then (0x31ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918080131fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040131d802e2200e51050331d802ce1d080f0e13080f2739090c0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e020430a901c030081f0a4d0c080301c0300f0302042807000180010103f05002013c1a9802023c1a9740270400,484) else (if page<30 then (0x33d7018601200402021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f21050201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a0702020e020101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f400502083802020390512217040233eb4002033010020201b430a402d211100f0e2259090333ae3050030302d9290e2228310f0702019d32e0020432ca010432914f37030302fa2130030333de4f07090402300808030130a402a301af0f2119060236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b40c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff102069280500,443) else (0x1fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf4020630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019e174430f602051f11092838260207030f02019d3191018040490702022c09000180010102be32f408285f050235b2721d03025b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030101b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f070135e301032d35b8020331d9018f020334a8080187030310010308010301e334dd02043485012020290500,444))) else (if page<32 then (0x81820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f0918202c0600,397) else (if page<33 then (0x33b301f00906031e060201f00f03021c050201f00f061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c07070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230a502ca3711182f06032709022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e0701019e30b208565f0625160911063f050c0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f20050331e117310f50080a070201b50c1e250507300700018001010e024003013c010110010302083803011001030220202f0400,555) else (0x31fa1710101840060110023e03011004020202023c03011008020202060202040438030132e002cf413b01240602019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f070131d7039051030303820e13071027221708011f067a030202ca20081e126806022fa002ba35030205175f08024040020234c3081d122a3e060202e82ef002ca21071e42070334c3081d123038060231db081d12313706024a01033392023b030333983702032f8a02c93014330503019d2f8603bb1f0403019d32b81018040332a9180a1504031030020234a228100e123014070331f201d429020c0c240702081d125018050234a2093769040334ac3505051748060334a240482117100601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070133c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c6010532911837300709060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100001f00f03020438060101ff0603073105015b33b301f00708031e20300900,463))))) else (if page<40 then (if page<37 then (if page<35 then (0x101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133c806061b211110362a090133f501fe01050c1016061c280a0101f807020401fe011110200501338b120e11070a5f070202b13f03070406010d1806130505070a10560b0207112703020507072209030a35030205051219470a0a01712fb203957c0402712fb2019501f5030c0c105c0902712fb2038d0c02070907120903712fb202d9290b06060207130f0b03712fb202d50e2a0c020721014d040c0102e831c9290e0b070e1b07140d2002360e00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010131d802e2200e1278060133be02047704012fa002ba3505050e096f08012ee902e73f18040531da350a0e090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae1837030230a302f04b030330a303902b1f04023592051a0302019d018831b0101840310700,510) else (if page<36 then (0x5c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070134a97b061008091707030901400102080102780602030133c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020070330fa0180053b031c041c09090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b0202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060130a302d90a081709050b0711075b0c0102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0a0c0201c0380728080502182006010512011107090201c038072e040301b7064208260206020e2a07050207210703019d31e9101a1510110151360a00,519) else (0x1f80711010f05025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a040232f3018311042305022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f3148040534ed3601060f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd018318040402e931c91108180503390717090b0301e332cf018078180e021708023485018006731e0c14070235a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a2906025c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe0111170811060230ff2d2101ff18042604260a070708300307100135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2004370700,559))) else (if page<38 then (0x1f80711070c1d06010199070f030401990707080120060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301f807140d0f11060133cd7c07071811080908015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c07040335ad018104113105010801030210020201f807050c013006012d35a4060807042f070132f102041e01710829080101b5339302280403090403080a0710061023100135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab09402910061221370c00,506) else (if page<39 then (0x5b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b080201b5712fb201d37a023e0c0207210107070f121707120133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003014040020238080201018002060301040101019d31de7a39060139070035af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f790f060335a3010608040435a3070305071206022d32a501fe010508010d2645110b0301f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080704045d33a90180080c640a0606040e0b0201ff030e030d050235a4060f02070906022c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070101f807050c111f060101f807030e131d380700,517) else (0x1fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303090c29060133ac04086503091325080101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d030701023b0200,499)))) else (if page<43 then (if page<41 then (0x2e338f0818040230f301f9261907050501993f050202180f5108011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e48090133e12703020c070918080318110803020c10071101470b01061220112a460601019d2fd502023801c003041f021e020711263a1001019d31de2a190708100a0e390a013c0e3138040132a7102831040101ff030204083006013291552b03010110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c040301ff03060810200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe0111150219060101fe0109051012113e0800,557) else (if page<42 then (0x34a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c060202e82ef002cf0b092d0b072907180b0334c30818050b0710120806090f09170e0101ff05030911050201a00f02070a16060103880c11030d13060135af018912030301ff090f0414050201fc03090315050335af019704050f0c060132f301831020040233d8510193041805022c5b32cf01ff1107071108022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03010411100306110707021703020c080201c03f020601df200302040870070131fb146c03013c0e020232fd4008690401030306082b0306070301c03f030204050301fd0f3005020218070201c03f030e04032d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a18050301fd3f0502110960070101c03f060308155b070101b432f6110e021703020c170a0202d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f09040557400a00,550) else (0x40404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c02020818020202e82ed41b02cb010e09101d0b071819170e021010020201b401b52eef02ca28100e0b0730090f200d0101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f17410700,454))) else (if page<44 then (0x338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c020218010308080202180103080404450400,350) else (if page<45 then (0x33f60f0203038c0708030333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f05021010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050200702081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e223f050132f91b2103031b10113f040235b70a4031040232f91b322e30480600,380) else (0x1002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d129087d06012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f06013201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d05022d35a8020331e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d701860120490600,483))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x2d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a08030e09071101091622080202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e06013806030f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030130881d02ce1304296f070101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100103040c0403012002024d0400,434) else (0x3970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a3046703022d31ab01f0010e0903354f090233f83e2f0302602002021b02d10189030331d501e0100f4101160703101010030104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01804e0300,338)) else (if page<49 then (0x1c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b180402540500,358) else (if page<50 then (0x2eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e0501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04022eac03902337040332f6070117022807180a260a0334d001045b34ce020433f6010433d47a1807015906002d2ec5018003012d5b34a22068040b12080101f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d570700,388) else (0x1e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101a91f060b33112c07011f090b042c12060231e920281001971009201803040e2b0d010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19100f080302e2071812170403080a09021f050c010e0a170111070a025b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030101b401f930f61f07110e0b10040b210c0335a90f314908060a0701045a1c030435ca6e080402046007000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c02025d0700,507)))) else (if page<54 then (if page<52 then (0x39b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110690501039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f0603083006020705050806052407021404060b070821070201c90711070908181840090131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d600a00,403) else (if page<53 then (0x33d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f080402640500,364) else (0x180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a30241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020103ac31d90180030231d101f80e1802200f310e090134b10106018934af09403106080701358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010108020e03010804020202020c030133cf050182030232fa2b5703020808080301100206030110040202020204690400,357))) else (if page<55 then (0x32ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c34080134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f3583067508050104020603012d33cc030e040f09070d0c07220e0d02040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc010101800101018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34ba40390401028e31c401e7180534060132eb0e12204908060101b732eb40490602700700,426) else (if page<56 then (0x39f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab020101800501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c9020201b432fe090e020f1917080a06080c0102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b201f80d1b2040780700,477) else (0x2f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f070302ca4603071001030b0803308d02d70a201005050a01b60a20030d060502ca0a160a0709050a080302d1121e300404281703070710070808031b01a21901961208170910040e0204070e0301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f020101870a0033e6010133b8010101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e0180603033506030111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30401860300,516))))) else (if page<63 then (if page<60 then (if page<58 then (0x1af18191004041c140c0309040f07030289083007080505070104010101cf0107019f291108071f060202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f070301c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023807110101870900,471) else (if page<59 then (0x1b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04191007030f052303050007190f2003041009061907090f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022e2d31d85308025e04019201080907090f19021212032d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f030431d02817030707170703328801cf11071921060402d908200305018d0401cb040d10060402e101070a0e020820070605308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca46030711030307031a1f05010805021001d010080a0706032e09031b01bb0196080a0817070a18019e0a081007091004030b0204070e02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b050201af1819100f0503200b05070305030708013801a81b04050330070301c020100f050501870700,522) else (0x2bd310205110709170a0e060402c938020533e10e022804051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e130602029e41070e040f060218070804110504050304030e1f06030a0e020807290707030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070201e019060533050230ff2d2101ff0306132604260a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301b709310e040301c00137030401ba0197080a100f190704018801b60a310707060301f10a0418040202ac03300f09150a01870800,474))) else (if page<61 then (0xa0e0208071108070331c401b60a1f12070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f1107170118070101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b040633d41322070405073011010707060301f107030410050201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405030a0e020807082107036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9310e09071201870700,471) else (if page<62 then (0x801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d100304019d2f86038a090802020c080401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab020208290605380401a4031507031604100a0404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201f709190f081806020804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c9071f0306019e01ce0801090e020f080402bd10020601d60a0e0208071907032001c01807051406032d32fb01df0305338701d0020501c31c1108072201870700,496) else (0x1e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a5071110040407140d2804030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3804041807080429050434a307070a1021170704029c3f030e1005040d0307030e30080708031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050901880900,569)))) else (if page<66 then (if page<64 then (0x2c91f1907040301cf2e02080205031c080102b82b0c091b050102b81138030402c9300205150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a06010804032103090f180802029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e0100807053c01880700,413) else (if page<65 then (0x1c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc02017004014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c060201cf0828080706060104010102018b020032ef010509090426060105280b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e02040289100807190503028918070514050301e130be02e8110404080403210c08071f080102e30e03021d050107062a1907031c018a0800,450) else (0x19f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d060101c020020501c11f1c030908018c0700,389))) else (if page<67 then (0x2ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e010908018e0a00,427) else (if page<68 then (0x1f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290070920050101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030131d802cb071107181910080230a301a301e7060b0705040f090140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101e007110f0a10050a080101c00f300302041f070201fb04030d040232af01034001032008020231d7018a0280060308080404070a0202060202040103019f302d03040301ae0201db120f01040801910900,400) else (0x10504180601110828090105090106090108092009024201b607031e1a07070302c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002b0250308043506010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310104001910400,422)))))) else (if page<81 then (if page<75 then (if page<72 then (if page<70 then (0x2c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a021e019001a8191f010314070902400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b01960900,393) else (if page<71 then (0x1c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d09011010020101c01f1907030d060102af281904060e0b01990800,378) else (0x200103040838030120010304100202020e0202080830030102b11c0308042c060103031e0403112707014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101fc03041e1f210601400102040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c0402019b0400,407))) else (if page<73 then (0x20e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c20030618070104111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e0110806050429070101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc03032538019d0600,455) else (if page<74 then (0x801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140101001a10400,352) else (0x2b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0370303019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030c030c180419060201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001a50200,407)))) else (if page<78 then (if page<76 then (0x32b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a0334050202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa02032d34a810030234aa010402b7010402a4070903025b34b202032d34b00203080103018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010310010302ba010402ab09020308200202021e0202041c020201f8070315040301ff030213182006010c030507150c031808012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c1001200e01a90800,434) else (if page<77 then (0x5b32b301f1020c050402aa010732b301f001020b050531bd1b5b01f00105080109090301f00f0306040301f00f05030401ff03020418050201f00f050517050201f00f030904031b5b01f00105090903150902060809010f0820070101ff05040118050301f00f090316021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b00900441a940202441a9302020e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c0401ad0300,406) else (0x80103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a11070701210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e0300709050102060801b1040001f00f03020438060101f10608050537060101f00f03021c2001b00700,406))) else (if page<79 then (0x1ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032001ba07003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b80900060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a0707022101b70900,492) else (if page<80 then (0x1e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101ff0301180c1901bc0700,419) else (0x20010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c02021801030808020218010308010304040401c50400,303))))) else (if page<87 then (if page<84 then (if page<82 then (0x208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab1107011001c90600,333) else (if page<83 then (0x1c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502ac010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c030120080801cf0400,307) else (0x2d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022001d70400,361))) else (if page<85 then (0x20404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b34bb0201e40400,309) else (if page<86 then (0x1e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400,284) else (0x1c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e602a70200,278)))) else (if page<90 then (if page<88 then (0x18e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c802cd0200,280) else (if page<89 then (0x18e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d01010199010101960101019102f70200,278) else (0x5f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101019103970200,251))) else (if page<91 then (0x4701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016303c10200,216) else (if page<92 then (0x152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c03e10200,224) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c9020001e101012d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200,204)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5932 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5932, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1609,0x6dfb647a9d12586401fa0fa07883a01c00cd06482c014009104381e40d206102c0104074020,22,0x7df10712d225378b7796d62a584cf899f8df00c923a4c5e0147a1d003df075d17242a6e39ac87b1477⟩,
⟨118,0x4960e006482ec15009103e01a8090031,77,0x147a29082df469588f01318244c0c10c281be0306899c933f277e5b60b76963b2c701924a3b84a215202a1003b006200ae43d801f04301b0c14542a08dc401a81374a220b0a18c41c5466a89dd111c19a09dd11f523a0473c8e711b92e46558cb05972b0e2c5c14b8b17131ac454dcb8a0745260a4c8c6350c77276e0060701170127721d203b3903410dc37acb92086f⟩,
⟨118,0x24b06482ec15009103e01a8090031,46,0x531886527de361866510e928e65afcb6c10672d245a4c7400e5f2c6058f087a83c2288433e403b0deb111c4edc8fa97240e2c1d189dd17162e2654dcb8a0745260a4c8c437842e1cd63808b8093b90e901d9c81a086e⟩,
⟨255,0xd91892c1c20bb054028012207103500c4050019,23,0x3fc3900865276e4ee88fa91d0239e46e4b8a97112dfa4eec3a29305264631dc00c0e022e024ee43a41034⟩,
⟨255,0xd91892c1c20c905d82a014009103e81a8062028,73,0xb88180a2df45448d18188226383270a7514fc14546f80a630a6e3710a7913ed1bec3aa464d0d8601fe5b60b67147a09ba5a4cb478eba1d40397cb18163c1fda43d41e1144219f2223833413b723ea47408dc97152e225bf49dd960b2c305cacb9207160e8c4ee86d18c772e2c5c4c6b115372e281d149829323085c39ac701170127721d2081a0dee⟩,
⟨1609,0xdd5eb2737424b07e02ec10006102080f0040019,19,0x12902cf864408600af028a053201a00b602ae95632b485cac63b80182e024ee481a0ab5⟩,
⟨1813,0xd3783c81d00da06803241600a004c824410e048,4,0x1cbc3a805850e6b⟩,
⟨1609,0x24b07883241760a804881a8090031,46,0x3248a9113e8298c9f396902d1e5b9072f8ebc288803cc26e871521ec223833413b72e481c583a313ba1b4631dcb8b17131ac454dcb8a00181cd63808b8093b90e9040d06f70cd501fe01d8437086f0e8a4c149918767⟩,
⟨118,0x12583241760a804881a8090031,27,0x10d806a04dd19c836183248cd501fe01d8437066823ea5cacb92086f2e0a5c58b898745260a4c8c00c170127721d203b39034⟩,
⟨255,0x3647ac907883a01b40c906082f81780b00500100072019,10,0xb7113e7288859fcb40167e1b88293828a89ae⟩,
⟨1609,0xd63e9bc1d00da06082f81780b002d0164080019,7,0x296c66a85370a643188b8b1713⟩,
⟨255,0x1b23d63e9bc1e20e806d03241820be05e02c013c09c048016808002000c8044014005,20,0x2d04597852d10ad27e2296ca220dc401fe14544d7003e0c920a0c2a495632e565c90b8b1713⟩,
⟨995,0x3757ac912584041f40f107003040f206102d0160040011,3,0x30141f203e3⟩,
⟨118,0x92c1920bb05401a8090031,68,0x22483e2060d0ee3030a4da4a19943b1cbc5910b41968014b40f8c6248cd51b8845ec5239187146039c058504dd01fe361839003f008080f1003b0e02003031a8b8095372e2c31dc9dc97142e261d203a289dd26464c1481a088e0cd04edc9dd11f505b016542ae91d0239e47388dc97152e225bf49dd972b2e481c584378767⟩,
⟨255,0xda86c8f593a6fcdd092c1d00c906082ec15207902c0100062011,31,0x361867203e3215a3354b2f0a5914b459a85188e7b1e8439c8701170118ee4ee481a088e0cd047d42ca855d23a0473c8e711b92e4854d0963842e⟩,
⟨996,0x7041e40c905c02c015208a,3,0x37f073d967e⟩,
⟨255,0x6d43647ac9d37892c1d00c906082ec15207902c0100062011,24,0x19aa0f8c43c0df027e44fcc6c3040a01fe277433411d02e4837d852d0a5907c854d081a12c7239c473c8dc888e⟩,
⟨255,0x36a1b23d64892c1d00c906082ec15207902c0100062011,22,0x1f18d8618ee102cb8400ff13ba19a09dd11d02e48296866b8a5907c854d081a12c7239c473c8dc888e⟩,
⟨2158,0x1b23d64e9b849610107c03801820bb05081a8040010,22,0x9f90deb1b0c03cc2a0801809ba5c041e28c7725e05c20991930520685c906b10d981b4e54d066b8dc4⟩,
⟨3226,0x1b23d64e6e849610107c03801820bb05081a8040010,19,0x4fc86f58d8601e6150400c04dd2e020f1463b93b920685c906b10d981b4e54d066b8dc4⟩,
⟨3753,0x6bdb59226612587202c00fa07403801b20c9048821c10007f02d01600a8020,11,0x2df4a3d0b811d98197432c9411187430686028cd7⟩,
⟨3753,0x37afac9d37e5d84cc24b0e403e81d00e006d034019208a04001fc0fa07402d0160040010,16,0x17d82df432c065d030430907548e5f1c0400601e003c42e02579466b8c6a⟩,
⟨5932,0x6c8f5939bb06482ec1600a904d82000f20740350160070036,8,0x1a062630455960b2e565c90a9a0da7⟩,
⟨3753,0x3593a6fcdd892c2020f107003241820bb05081e40d405a02c0120062010,41,0xe0207863cfc8628b0a09b61454b960ea9287636c04780deb1be0252c9f913f30cd04edc8e811e00b2a46e42ae91f52e565c9038b086f0ece37d8b4a1003206822386b10d981b4e54d09638076⟩,
⟨2158,0x6b2449610107c03801920c105d82840d405a02c0120062010,39,0x1ee83e808c11c040f00b808db709b631142a08ce4128634fc6c30ea913ba40d044711f50b2a15748e691cf2372582cb9597240e2c1d9c03b15341bec335c6e2086e2e0e32684378668⟩,
⟨255,0x6b244960f8064830417606a02c0120080031,31,0x19742c7858e10dc03fc334055d2bca5cacb9207160ece35886cc0da7149c37d852d0cd714b20f90a9a1034258e01d88e711cf237222386e2086f⟩,
⟨255,0x359224b07c03241820bb0350120080031,34,0x79f8e0217f65c0432d0c741896318807f8dc40cd04edc8fa85950aba5794b9597240e2c21bc3b38df614b4335c52c83e42a6840d09638076239c473c8dc888e⟩,
⟨2158,0x1ac912585801d00e006c03241760b805482000fe07d03881680b2031,26,0x32d8b8d179a2dec5e010f321e82fec1e217131e7e1028b840e0209ba5c042990c4d13ba40d04470668276e54d06720cd7⟩,
⟨3753,0x1ac90b004041c00d103f81f40b0020,7,0x30e861586590cbc2fec6fb0cd7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨255,0x1ac912583241820bb0350120080031,53,0x129f1c263ecc7d70fc31faa42b4b3216662cb45a507000dfc1c023cfc754886e19c821e06c30deb1be04fc452e144427ea03fc66b8a591bec296852703e4258e4c8c81a088e0cd04edc8fa85950aba473c8e711b92bca5cacb92071610de1d9c03b1534⟩,
⟨2158,0x12586402300f207403441920c005d82a40e206102e8160080031,32,0x14442e1c0758b7b11e043cc26e8e960788339020489dd111c19a08fa85950aba47408dc8a582e26298897893ba26464c1400c0e022e02297881a0cf9⟩,
⟨2158,0x1b2312587203400f207403601920c005d82e01520800308160080031,35,0x137477a02b6215e0f109b488f021ec3d186c3086e0cb02fec79f8668276e47d416c05950aba47408dc95632bca5cacb920a58260a33e473d088e1c045c0452f1034⟩,
⟨2158,0xda86c8f59224b07403241800bb05c02a410006102c0120080031,58,0x61a14b801d83a489b488f01edc3a581e20283007c14546e2116309ba5110585086e2cbc58b0b39166a2cce5998b4a0f421cf4400c447066823ea0b602ca855d239a47408e791b92ac65cacb92153414c44bc49dd132318d431dc52c1305276e00607390e022e02297881a0cf9⟩,
⟨2158,0x6b244960c905d82000d406102c0120080031,58,0x6d8898c2a1234aca8110061d8658e474b143b078836181418deb0a8200f80798dc426d2137496412bd230426b84370cf9111c19a08fa82d80b2a15748e811ce2372558cb05972b2e481c58437876700ec35886cc0da72a6831a863b8a58260a4edc00c0e022e02297807f9034⟩,
⟨3779,0xd91eb2737597612583a01c20d806482ec1720a904001a80b0031,48,0x188c4ce84c60f751a5654087480f362c6058f01e20d3f1e5c401472f0283130650e401f0dc426d2137496412bd230426b84470668276e47d416c055d23a046e4ab1960b2e565c906b10d981b4e54d063b80181ce43808b809034⟩,
⟨2158,0x359224b06482ec10006a02c0120080031,32,0x1b0c1024a1c03c21e7e400c7618cd019aa21b84ee888e276e1c58437876700ec35886cc0da72a68298897893ba264629609828e022e02297807f9034⟩,
⟨3779,0x6d43647a6fcbb092c1e40e807083601920c005d82e0152031,13,0xd86081250e01e10f3f2006277444713b727743808b809034⟩,
⟨3910,0xda86c8f593a6fcdd65d84960e806483001760a904081800b0031,55,0x37ac6c514761b0c4984958940220ce3da4a810e901e6c58c0b1e169307883cb872f0e5f050650e401f136909ba4af48c113aa24f026b87618dc41e8e334066a9305111c19a09db91f505b015748e811b92ac65cacb920d981b4e54d000c0e721c045c0481a0df6⟩,
⟨4785,0xd91eb2737597612583a01920c005d82e415208103501840b0031,43,0x58f0b6c8e96267e50ec1e20df01b0c0a0c6f58ce70a8200f80798dc426d2137496412bd230426b8982888e0cd047d416c05950aba47408dc95632e565c906b10d981b4e54d063b80181c045c0481a0cf9⟩,
⟨5932,0x359224b068032417606a02c0120080031,43,0x4cfc6f80d861bd6339c2a080f31b881374a220b0a1e7e19a09db972418ee0060701170119f25b6480192b11e8c21b852f0a580e2c1d9c437903400ec22386b10d981b4e54d053100ff25e24ee89919305⟩,
⟨5933,0x1b23d64892c1f40da06883241600a90488220102061,10,0xa220dba1b88337c9b48d8621ee43d8a9a0df6⟩,
⟨2158,0x1ac9125832417606a02c0120080031,52,0x1df82c2826e82b611e050ec6c30409215e0f10b96972c2cbc59a87a112b119f23d1843709dd111c19a09db91f505b016542ae91d02372558cb9597240e2c21bc3b38d621b30369ca9a0a6225e24ee89918a58260a39c8701170114bc03fc81a0076⟩,
⟨3148,0x36a1b23d64e9bf37424b07403001760b0054821c0c2059,21,0x10af2cbc3130b350d861e38339077e04dd1b8814c86258cf9276e47d42ca91b90aba54d063b8c62⟩,
⟨255,0xd64892c1920bb0350120080031,34,0x29b84dd259046087618cd5189831884370e022e0231dc52f0a5814c403fc81a088e25e24ee899193052e2a5c44b7e93bb0e2c21bc3b380761ac436606d39534⟩,
⟨2158,0x6b2737424b07c02ec130059,7,0x14dc26e8c772e2a5c44b7e93bb⟩,
⟨2648,0x1bab12587f032018c07d03d01e20e507083241780b004f027011c08803c816c082010,10,0x9e414f11eea37ac1e2058918e81574b0c172b⟩,
⟨3148,0x11086403180f407883a01ca0d006482c01580a404e024411c088,5,0x140224bc419c7ba8f69⟩,
⟨3779,0x6b2449611807c02ec13004101c00c4022005,9,0x283007c21b826e840513ba19a016c055d⟩,
⟨3910,0x1b2308083c41c207903901900b0041,3,0x29d4a788df6⟩,
⟨2648,0x6c8f59224b07403241760a90438180082031,63,0x372453a8deb1be0542499e133a1e8c14dc26d83c414b03b0c6260d252a0437109b496ee1d203cd8b4816302c784b2095e9182275449e04d70f451e5c3d1072f0f3f1ce4005c98291f50b2a15748e811ce23725c54b8896fd2776558cb9597241b30369ca9a10052870335c6c308652068223866813b7⟩,
⟨2648,0x3647ac912583a01920bb0548180082031,31,0x4a7c7098fb31f5c3e147ea83c3080a4ee4b3217012ccc5a507000e021bf8380452c0cd019ae27749919034111c4edc8f00595237215748fa9534⟩,
⟨4785,0x6d43647ac912583a01920bb0548218082031,39,0x371042e94441f0c4cec68a929f254254147098fb31f5c43d87ea83c3080a4ee4b3217012ccc5b64b4a0e001c0437f070089dd264640d044713b723c016548dc855d23ea54d06c30865⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨5932,0x359397712588c01a00c905d81a8090031,51,0x22ac47d8d151be0542499f933a1bd621a05420a900a2a03cc6e204db28882c286310e5e2db227744470668276e4740b920d8610ca33e452c00171ce44ac407f8d621b30369ca9a07160ece21bc03b13b925e04c149918c7423ea16548dc855d⟩,
⟨5933,0x1ac9cbb892c1920bb04881a8090031,27,0x3a5478e166b2c785cb087b1305111c47d42ca91b90aba2ad46c3086519f2296095880ff1ac436606d3953400ec1c583b3886f⟩,
⟨3505,0xd91eb272ee24b11883a01920bb05481a8082031,50,0x6d8898c2a1237ac5480867287634aca8100f31b884da462684db1e6c4b2095e89ae1e383ffc801966b2068223833411d0239c582cb9597241b0c219467c8a58002e4ac46b10d981b4e54d09781305264631a863a11f50b2a46e42ae93b7⟩,
⟨5934,0x32ee24b08c02ec13006101b808003e005,8,0x1c4313426d8c7423ea16548dc855d⟩,
⟨3505,0xd64e5dc4960c905d81a8090031,51,0x3bf0585172e215e17c0b2f05b42cd4043c7d98b7b26d223c0a19943b2e5836c4b96971325e04c8c982888e0cd04edc8fa85950aba47408dc95632ae05cacb920ab51b0c219467c8a58002e39c895880ff1ac436606d395340e2c1d9c4378076⟩,
⟨3836,0xd91eb241d00e006d03241760a904c821c082031,15,0x54ac9ce96e51b8837c073c886710d246088ca9034111c5c906c30865⟩,
⟨3911,0x6c8f5920e006d03601920bb054821c082031,10,0xa958f471b8837c04338869111c5c906c30865⟩,
⟨416,0x3647ac912584041a00c905d82a41300870350184082031,29,0x1a008ea31a868184dd18ee217443409dd111c19a08e811ce2372558cb05972b2e48369c432801a002e31885480dc428883d1c67c93b7⟩,
⟨1141,0x3647ac912587c01d00c905d82a412206a02d0104062019,45,0xe212c7223c0762100611f653f46f81509267e37ac0798a8413ba4c1481a066823ea16542ae91d023725c9055a80171ce431886e214441e8e4ce80d00efc19f24edc9588d621b30369ca9a0a5821ec3618432888e⟩,
⟨5932,0xb0038010006102d816004001b,3,0x19742c7858e⟩,
⟨416,0xd91eb244961f007403241760a904881a8082031,40,0x115623ec68a8df02a124cfc53a04dd08ea4ce84ee888e23a046e44d281a021ec36184328efc15085cb05480c622bca5cacb92055d0cd03710a220f47256235886cc0da72a6833e49db8a58⟩,
⟨255,0x6b244960c905d81a8090031,40,0x1d2a59acb1e16d9034043d81e20ec3134a3710a220f471df836c400b92b119f229606c30ab510ca03fc6b10d981b4e54d0982888e276e47d42ca91b90aba558cb9597240e2c21bc3b38076⟩,
⟨416,0x3647a6e12587c41d00e006482ec15208003c81a8082031,64,0x14ea21749e1920c2a5c52fc8390df029fa41c483389211ee63da44580e901d8a4feca0896ed200c5a44b7916b71ffe58c0b35963c20085b54b6b16d42db222389db91f50b2a15748e811cf239c46e4b850e721c045c0481a10f6078810189dd09dd25e04c149918d8610ca2660b05972b2e48318843389a5⟩,
⟨1141,0x7c01fe0f107603a01a00b0,3,0x549099c933a⟩,
⟨2141,0x1b23d37092c4621f007883a01920bb05802a412207903501840b0041,38,0x54588f21b6037aca3b8d7a08ea37c083389211ed222c07480ec51ffe58c0b35963c13ba47d4b8513ba2b485860b9597242e1039c8701170125e04c149919034156a43d84d28a90⟩,
⟨2219,0x3757a6e12587203881a807883b41d00d906482ec1600a904881e40c2041,29,0xa8b11e436c06f5947728125054a0888b01e863b144ee970a27745690b0c172b2e103808b8092f0260a4c8c81a0ab521ec26945480d7a⟩,
⟨2676,0x37af9ba06002ec0fa0790360184082037,7,0x2a2c4790db02b4858604d28a90⟩,
⟨3505,0xd9188843fc1f00ef03fc1fa0fa07883a01c00da06802f816009e,5,0x120c297e52c499e952c⟩,
⟨2219,0xd91e9b84961fe0f807783901c407f83c41d00d906482ec1600a904881e40c2041,35,0x22b06db8a7414fc37ac6d89667115635e823a89dd276e16542ae91cd23a0473c8dc970a2774582cb9597242e1039c8701170125e04c149919034156a43d867c8c62⟩,
⟨416,0xd91e9b84960e806482ec1520790350184082031,50,0x8c90e212cce39e8a978ec5257a22b047508f011f626386f808ab2dee5aecb4a168910ba06806310a90134a219c44713b723ea16542ae91cd23a0473c8dc970a2e4839c8701170120682ad46c30865078810189dd09dd25e04c149918cf9⟩,
⟨1270,0x6f5f37424b07c83cc1920bb054821c0c205802080c4032005,18,0x6f859f181c038827c84f6111c19a09dd17152e225bf49dd956318d431dc9db8e72⟩,
⟨1270,0x1bd7cdd092c1f20e806c83401920bb054824410e0610240104062005,23,0x3a54b330e7a293013d826e8b08287a50fc6311305206822389db96fd277647d42ca91b90aba2ad467c92c8⟩,
⟨416,0x125832417606a0308120082031,35,0x3cec7d60fbb1e7e13d89640dc4034022389db972b2e481c583b39708003039c87011701206801d887b03c4080c4ee84ee92f02e265c5807f930526463618432886f⟩,
⟨1270,0xf907403681b00d006482c0152087,6,0x79d8fac1f763cfc73912c8⟩,
⟨1273,0xd3683e41d00da06803241600a904381800b4048,6,0x6320b11288e13d8b8a9711⟩,
⟨2141,0x6d43647af4d37092c1e40e807003641920bb05c02a4082031,51,0x52e07490c331edc4da407591631d2c137431e165e232458b0b39166a2cce59987a10e7a111c19a09db91f50b2a15748e691d0239e46e4b8a97112dfa4eecab1972b2e485c2000c0e721c045c0481a0ab5078810189dd09dd25e04c149918c62⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2141,0x3647ac812583a01c00d906482ec15206a0300104070031,65,0x14021f7c2de8a7d10062d223d5c2e682bb2c7658e46078c330b3e3a5807580e226d2235826e92bd230421746b10d981940334c632088e0cd04edc8fa82d80b2a15748e811b92e2a5c44b7e93bb2ac65cacb920c772e1000607390e022e0240d055a90f6078810189dd09dd25e05c4cb8b1305264636184328c62⟩,
⟨2219,0x6c8c2000f207883a01c20da06c83241600a9048821c0e406a,12,0x282a540499d0f431d885b50b4796661ac451006cc10f6⟩,
⟨116,0x1b23d64092c1d00d906482ec15206a0300104070031,52,0xe830382cf80eb01c422b0a9788ab00ae00f86cf04dd10d850f8a1e119710ba31884470668239a473c8dc970a2e2a5c44b7e93bb2ac65cacb920c6a18ee5c209db80181ce43808b809034156a361843283c4080c4ee84ee92f02e265c589829323⟩,
⟨1299,0xd3767444960f807983a01920be05902c01520a1048821c074019,5,0x8ac0a2654bcb850e72⟩,
⟨116,0x92c1920bb0350120082031,55,0x3130a7d0e901e6c5a4cb4813aa24f03cb87a20f3f0a261374b169639218c3d1475a086700e826946e204f9034043d81e20d86080c21944ee888e276e5bf49dd93ba23ea47348e791b90e2c21bc3b38c772e1039c8701170125e05c4cb8b00ff260a4c8c81a0076⟩,
⟨416,0x3647a6e12583c81d00d806482ec1520910350180080031,69,0x125b1f56543093795011ea44c6497c93f514b8371029e843009425b4cb6696661ffe3eb86b100d41e6a143c6cc04cd212a0f149b488f01940319052d0a4e21e643d087b90f621ea0f9079f888e0cd04edc8fa91d0239e47388dc97152e225bf4ab1972b2e485c1463b9708003039c8701170125e04c149919034258e29849dd842e⟩,
⟨1273,0x1d00e106c03241820b00548244114087,2,0x86b0e78⟩,
⟨416,0x1b23d37092c1d00d806482ec1520910350180080031,15,0x334c0d017152e225bf427c8a6127763808b8092f0260a4c8c4471034⟩,
⟨1299,0x3647a6ece8892c1f40f307403681b00c906082f81780b0054824410e040,10,0x5168a4e1b885a0027b0f4521ee4da452b92c7⟩,
⟨416,0xd91eb204960e806c03241760a904881a8080031,49,0x65b179a2e346f80deb27ea29702890df6099a2de85df88f014b4293887990f421ee43d85fd83e41e7e144c0d004f9111c19a09db93ba23a0473c8e711b92e225bf4af2972b2e483808b8092f0260a4c8c81a12c714c24eecb899716⟩,
⟨1273,0x24b07903c41d00d806483041760b0054824010e040,36,0x22763b8c4ae10ad21225978b18966a2ccc3ec87a50f3527e24fcc9b488f014b42938a1d9438286a0f9079f932320684edc8fa85950aba47348e811cf239c46e473912c7⟩,
⟨416,0x6c8f59024b07403601920bb05481a8080031,43,0x256852d0dc42d0013d87a2943b26d222b052b952f09f2361844101a013ba22388e691d0239e47388dc970a27745c54b8896fd18d431dcb8413b71ce43808b8092f0260a4c8c81a12c714c24eecb899716⟩,
⟨1299,0x3757a6e12583cc1e20e806c83241760a90240100062011,63,0x37a44a314091be03d0c90616ed2d225a18b3416f22d6e59fcb40167e14b4256857f119709ba50ec15b13691158295ca97950b297e52c44ee888e0cd00b602ca855d239a47408e791ce23725c289dd17152e225bf4ab1960b2e5631a863b9708276e39c8701170125e04c149919034258e29849dd8c62⟩,
⟨1299,0xd91e9b84960e806c83241760a90480120080031,46,0xb2f10ad2cd43b8c7a508ad11d425186e20deb1be04fc49f913f314b2296852703e40a2636181e2088213ba22388fa85950aba47348e791ce23725c289dd160b2e565c90701170125e04c149919034258e29849dd8c62⟩,
⟨1305,0x6c8f58fa6ece8892c2020f107403801820be05902c011008702d0160074019,13,0x9980a2a14646e20deb1be04fc49f913f32c165cacb920df6⟩,
⟨2141,0x3647a6ecfe892c1e00e805f02c81600a9044021c1000790350160074019,6,0x6db88ac132814544a10d86⟩,
⟨2141,0x1b23d37092c1e40e806c83241760b005482440d4040,41,0x14f91e803b10a4d966b287a50fca218dc410ba14646fb04cd14b2296852703e413ba4edc8e691cf239c46e4b8513ba2e2a5c44b7e8c772e1039c8701170125e04c149919034258e29849dd8c62⟩,
⟨1350,0x1b23d3767444960f306483041600a9050824410e040,5,0x5461b88133486b0a2d⟩,
⟨116,0x4960c905d81a8090031,33,0x16681f5c5a007480a4e1ef2151842e851303404b1c53080741ce43808b8092f02e265c5807f80760e2c4c8c9829034277622389dd11cf239c46e43b3886f⟩,
⟨118,0xd91eb274dc24b07403641900c105d82a4122031,39,0x10d86c30deb22ce4fd052d116b2d025abc06a0cd72cd259a826683c521ac392c5188e6a085c223833411f5239e47388dc972b2e485c14b8400181c045c049781305264640d055a92c7⟩,
⟨255,0x3757a6d12586a41f40f106d03641900c105f02f01700b002d0120040011,14,0x1f18afe19ae459c52c8a5a2d025abcb34966a2e2c2c3455a8c62⟩,
⟨118,0x12583a01b20c105d81a8090031,54,0x45913f11b8823a828a81f4007c13741598f1c1c9603fc6c303c4110401d8631088e0cd04edc16c055d23a0473c8e711b92ac65cacb92086f18ee5c2000c0e022e024bc09829323206835886cc0da72a685c5858696fd27762ad4963874a161c01d03b393ba⟩,
⟨255,0x1b23d64e9b849610007403601820bb0548224062011,37,0x2b610dc22bc96b16722d0659f852d09dd111c19a09db82d80aba47348e791ce23725c289dd15632e565c90a9a0ab5258e39c473704dd1cde3808b8092f0260a4c8c81a1708⟩,
⟨255,0x1b23d64e9b84960e806c03041760a904802240d4031,27,0x37ac0798cd727e24fc89f680ff09ba39bc334172418ee5c2000c0e022e0240d06b10d981b4e54d01e212f0260a4c8c6c30882⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨255,0xd91eb274dc24b07403601820bb05482400d4031,35,0xf8c6258cd71b88296452d13e72d025b8cb3496672ccc392c07f8d86078822084470668276e47408e791ce23725c9063b97081c045c049781305264640d055a92c7⟩,
⟨118,0x92c1d00c105d81a8090031,55,0x10d86c30deb0a324fd064d0a5a0a625a0406a0cd72cd213341e290d61c9628c4735042e01fe01d89638ab513ba223833411f5239a473c8e711b92e2a5c44b95972410de1d283b393ba2e2c2c34b7e93bb2e0a31dcb8400181c045c049780b0e00e84c149919034⟩,
⟨255,0xd9184041f20d805d82a4082031,7,0x37c0434952b29e05c906c30865⟩,
⟨416,0xd91eb274dc24b08083a01b00bb05481a8082031,35,0x431874e886e136653c8a78910010ce371007f8df6111c4edc8e691cf23725c28b05972b2e485c20a9a0d8610ca39a81e2040627742774701170125e04c149919034⟩,
⟨694,0x3c81d00e106d03601a00b00548264122087,2,0x8630e9d⟩,
⟨1299,0x36fbac70bc05001fc0f807903000fe07902c010406e020,6,0x3268999121825644d28aa0⟩,
⟨1305,0x69bb3a20f107402f81640a904b024410e036,7,0x59c8b3308dd1d8a3cd495e88ea⟩,
⟨1350,0xd91ea774dc24b08003e01d00d805d82a4082031,57,0x16ed29bc5b54a3b90e916f637ac64705cd021c0aec602859f01d6038828c84be086021b806a04dd056c440043389a51b88223833413b723ea0b602ae91cd23a0473c8dc95632e565c90b828c772e1054d0b8b00181c045c0481a0d8610ca0f1020313ba13ba4bc09829323⟩,
⟨416,0x6c8f53ba6e12583a01b00bb05481a8082031,23,0x392c9ca92c80a8c068044713b71ac436606d395342e2c39a81e2040627742774701170125e04c149919034⟩,
⟨1350,0x92c1f20e805d81a8090031,48,0x1be167c60280e201d818f0b39166609ba335c7258b0816224b204470668276e558cb9597242e2c31dcb8400181cd40f1020309dd1c045c04978103418c40680531007625e24c8c982874a0ece4ee858696fd27762c3803a086f⟩,
⟨1299,0xdd5edf758e0fe07c03c818007902c010406e020,5,0x5131be05690b05972b⟩,
⟨1814,0xd91eb244421fe08003fc1f40f607883681b20be05e02e01640a9,8,0x293e496493794b62a084f4c9ea1534⟩,
⟨1814,0x3647ac911087f82000ff07d03c41b40d905f02f01700b2054826c0f2041,14,0x9e294ac1bd64760a4f8a7e297036dc38b160b2e565c9063116ed⟩,
⟨1814,0x3647ac912588843fc0f806c83001760b8054810406e031,24,0x122c335ca96086c0e2c144c33413b7239a47408e791ce23725c54b8896fd27765c8cb9215341b0c21946310dc4⟩,
⟨1596,0xd91eb274dc24b07c03a01b20c005d82e0152031,34,0x771863c0a3223a838b16f22ce4599cb330e4b111c19a08e691cf2372558cb9597241b0c219473503c4080c298897893ba13ba3808b8092f0260a4c8c81a0c62⟩,
⟨118,0x4960e805d81a8090031,68,0x2dea4f4c99f086c1bd6335c08700df296c52e06028c340b3e144c88100eb01c422c09b484dd257a460831e0dc40a8c31880d003c41b0c10184328a6200ec2774447066823a0473c8dc970a25e25c54b8897232ac65cacb92086f0e941d9c9dd15342e2c2c34b7e93bb18d431dcb8413b700305c049780b0e00e84c149919034⟩,
⟨416,0x6c8f5939ba12583c01b20c105d82e00f207103500dc062005,33,0x13d3296c52e061a00eb2de41374b3f0cb814b4337c6fb0df012842514447066823a0473c8e711b92ac65cacb920c6a18ee4edc6b10d981b4e54d04328c62⟩,
⟨1350,0x3647ac9cdd092c1820bb05b82a414c09804401e40e206a02c00d8062005,24,0x2d00235452c84be19ae10c028a854101a81374447066823ea473c8e711b92ac65cacb92170518ee54d043292c7⟩,
⟨416,0xd91eb274dc24b07803641760a903c81c40d4031,23,0x32e067205461e6a23a80d00c62276e4ee8b8400181cd42208701170125e04c149919034258e298443293bb⟩,
⟨1350,0xd91eb274dc24b05d82a40f2071035016006c031,26,0x45703c50a8c3cd4475088e239a473c8dc970a2e10006020589dd2774298443293bb1cd42208701170125e04c149919034⟩,
⟨1596,0x1babd64e9b84960f005d82c015209104081e40e2040,26,0x97d13c514aa49bc94010d22dda5b24b3410d62cfe5a006f58cd714b4362866f8df6260a47408e791ce23724b1c53093bb⟩,
⟨1350,0x1b23d64e9b84960f807802ec15207903881a80b0031,7,0x250c2a3063c11042194b92088e⟩,
⟨116,0x24b05d81a8090031,48,0x1c7c2938266886e01e415180d012c71cd42984441086525ca360c9740d5c00ec366070100181b4e54d0b808c772e2c1d289781708161a2c3803a15632e565c90437876726464c1481a088e0cd04edcb7e93bb2774473c8e711b9⟩,
⟨118,0x24b07482ec090031,29,0xe610dc13743b107651b0c1cb4694888d1ad819a06990d6e1ae82c3800c1701277235bc81a15632e565c90b8e17162e2635c003a13ba⟩,
⟨416,0x92c1760990388120062029,7,0x1d883b28d6e161c35c003a13ba⟩,
⟨1350,0x92c1760580240100062029,58,0x7c411241dc630689b48185287650cc72f16442d065a0052d03e319ae45ec1e28dc4230e28c03b20a29111c47408e791ce1adc31a863b801800ec46549db8e701c045c049dc8b0e1b0c068026e84f52ac65cacb920595237215748fa8668206835bcb8e17162e2635c003a13ba⟩,
⟨416,0x4960bb0540160090031,75,0x36dc4cc88e2185046107718c050fc830f04958db12db05bc8b5b8cd72d265a40b4790c62cee397c38a8e5e152c372887b0dc407880ee81fb87770a8c36180d00e70232a137427a872d2646223833413b723ea16542ae91cd23a0473c8dc88041ac835986b707c50fb84c1463b8b0e1c045c049dc8d6f2068558cb05972b2e485c70b8b17131ae001d09dd0076⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1186,0x4960bb02c0120082031,54,0xb2f91632db23ad80c3147721e60f105468a9609443b0c6e204300a28511006a04dd1e8e3bf067c8d8614b02ad4432888e0cd04edc8fa8595237215746b30d742e0a31dc58700181c045c049dc8d6f2068558cb9597242e385c58b898d7000e84ee803b01a0⟩,
⟨1269,0x6c8c2d010107883040cc0640308120050019,10,0x2a10dc41bd61c8c9f893f21b22582cb959724⟩,
⟨1078,0x4960bb04c0160090031,80,0xcb22d7c25e8872133211584bf8c2800c43014218003e187814546f80dc427ec4fd06f584361b0c13d4af4158d073e10b885680d409ba19a08fa85950aba1f704020d1d1a6435906b3170518ee0060ab195e52c165cacb92171c0f4a28c46fb0a5a19ae29641f20d6e239c473c8dc965e2cd4392c9638a2909445c58b898e721c045c049dc8d6f20682c386b80074277401d80d0088e⟩,
⟨416,0x24b05d8160090031,34,0x6c304f919c843148ca843619ae29641f212c7146228a42510e72034022389db91cf239c46e46b70b0e1c045c049dc8d6f20685c70b8b17131ae001d09dd0076⟩,
⟨1078,0x12583a01920bb05801ac0b2040,31,0x335c625917b1b8828c05238e7009ba192451493b7239e47388dc97152e225bf49dd8d6e18ee3808b8093b91ade40d0b8e17162e2635c09dd0c62⟩,
⟨1186,0x4960bb04c8180090031,31,0x431875003c41cbc1010a1c0a5819ae27749db8d6e18c436184328436034001d8447171c2e2c5c4c7380e022e024ee46b79034161c35c003a13ba⟩,
⟨954,0x24b05d8264090031,29,0x3ba0808371077e0c4b19f212884ee93b718ee3808b8093b91ade40d06310d8610ca10d80d00076161c2238b8e17162e2635c003a13ba⟩,
⟨116,0x12582ec090031,55,0x4508a5d14c01eae52a425f0c340076088415107a70e5a53c052c0cd70a64145043700d409ba0ee86c30ab510ca10d863101a000ec558cb9597242e38380800c171618d45c04587171318ee4ee4b828d701adc35bc40207dc00e8277481a088e0cd04edc9dd11f5⟩,
⟨118,0x1ac9cdd092c1760980248104040005,15,0x88828a02880a4a035026e8c772e0a47d416c055d2ac65cacb92171c⟩,
⟨416,0x8c01600920410100064014005,3,0xf828a0288⟩,
⟨954,0xda86b241f20f107403841b40d805802a4110087,6,0x7259395259053c0b8e1534⟩,
⟨1078,0xd91e6ec1f40f207883a01a00be05e02c00f205a02c0124082038,18,0x9e3950913265bd4b77933e1be037ac5500a9f1bec25ecb9217091a7c5c205a58d6f⟩,
⟨1186,0x35939bb12583e81e20e807083681b00be05e02c015209e04e026010e0580248104040010,23,0x17c0265057b0bae10d84d28dc40774440073503c409b606808dc82d80aba54d0ab1972b2e485c7000b9709⟩,
⟨1269,0x359224b07c027813809802c8124040005,13,0x5f0099415ec2eb80f1165c37102ae91b92ac65cacb92171c⟩,
⟨954,0x1ac9cdd892c1f40f107403841b40d805f02f01600a904f02701300870248104040010,10,0x29284db18e80f1073503ba09ea128800b9709⟩,
⟨954,0x1ac912583a01760980438180082031,43,0x17c0265057b0bae10d80bc04db134a34f80d00ca218c40ee8b898405109835bcb840076002e27744470668276e47d416c05950aba47408e791ce23722d2c03a15341b0c2194ab195b52e565c90b8e0cd7⟩,
⟨1186,0x1ac9cbb892c13c09c04c0228092041,14,0x2da05f0046407cc292828809b631d016c055d2ac65cacb92171c⟩,
⟨1078,0x6c8f3760fa07903c41d00d005f02f016007902d0160092041,2,0x21b09a5⟩,
⟨1078,0xd64e6ef34824b07d03c41d00be05e02c01580a904f027013009104381840b40580248104040005,45,0x13c60c7a23e46f588f00bb032385be82f928f40d147460e801edc458cb2f163b2dda58b0b3516671c964b206e2043621f62dec08785cb0994035055a95342ae05c4cb840e6a19f201a816c055d2ac65cacb92171c⟩,
⟨1269,0x3593a9d07d03e41d00e006002f01600ac0548278138098048821c0c2058024810404001f,26,0x9e30c8e1bd6195c5488df60c1a2c542f98bc01d183db88b1965e2c765bb4b16166a2cce392c96415e52e565c90b8e0e6a⟩,
⟨1078,0x6b2737624b07d03c41d00be05e02c01580a904f027013009104381840b40580248104040005,15,0x2a404cd89a51a7c371027a85f0086c2d2c55a971c1ade5c4cb840cf9⟩,
⟨1269,0x49609e04e02600b6018,6,0x2f804ca0af6175c2ae91b9⟩,
⟨118,0x359224b05d8260082031,37,0x436165013d403503ba0788360c202884c00ec380800c17010944558cb958d981b0c5c906d395342e3827749829034111c19a08fa82d80b2a15748e811cf239c46e403a0865⟩,
⟨954,0xd6384640f206a0308168092041,11,0x2cf8534955d2c125584b920da61ac25c64b959563⟩,
⟨1078,0xdeb6ea769db2110483a019a0b805482280c204901e00c405a02000e8050010005,13,0xffa24de37a868a05d802d82b6017c801f06741b1c447156b⟩,
⟨1078,0xdeb6b235379d110485001f40f907883001780a904882280c204902080e006202000e8050010005,31,0x5bbc9e4133e28ee54f06f78dea15242a446fb061e086c43ec5bd010f0b962238b8d156b2a645c909720d612e325cac6b817132e2c5c60b8a92c8⟩,
⟨1186,0x8003fc1fa0fa07a03c81e20e806682f0160091,5,0x16ef27904cf8a3b90fb⟩,
⟨1273,0xdeb6d3b591a9b0a403e81f20f105e02c015209104382040c20580248104010005,27,0x4a2cb3315152a243b1079b0d2a15e009e013a0b1302d42de8251153c1bde37a85490a911bec5c68a9917242e564b90b8c1715⟩,
⟨1350,0x1600a405181c0080030816009a049010007c010005,9,0x60f035a196413c0274162605a800d05f3⟩,
⟨1596,0x3f41f20f107403341800b705802a4122087,4,0x1e925b64875152a⟩,
⟨954,0x92c1760980308160082031,73,0xdea13e818f0219936911e02df45bd0546178417cc27c859f086c370c1dd0cf9111c47408e711b92e342ad463b83c4080c0a2028a0e0201a85c148fa955e2b525574ad915602b445584af0955f25c83610432884d13ba3584b8c972b2ac6068026e970800305c049781305264640d003a02d80aba19a06b817132e2c01d89dd17182e2a5c44b7e93bb⟩,
⟨1078,0xd484001f20f207403841b40b8,6,0x9cb96e3298659a4b339666⟩,
⟨1273,0x6d3b6420f907903c41c20da05802a4122087,8,0x24de53fc7968ec4086c4b20a7812e4⟩,
⟨1350,0x7f02000fd07d03c41ca0bc,2,0x9e39509⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨416,0x4960bb04c0160082031,71,0x36dc9ea09872a243450a8005462dea5bbc99f0def1bec29e853e0985167c370c27c910019ac0ee89720d612a6436106d317192e485824b9595612aba558c0d0088e0cd04edc16c055d23a0473c8e711b92e305c68b8a97112dfa4eec03a08651ae0213463b83c4080c4ee84ee851409ba5c2000c0e022e024bc0b89971600ec4c149919034⟩,
⟨118,0x24b05d8260082031,42,0x76214fd086c3edc96414f025c637106c3085b0a50149c2920c62034039a87010c6a07885c0426e8c77080c213497817082e265c5803b09dd26464c1481a088e276e4ee8b8a97112dfa4eec03a0865⟩,
⟨416,0x6a01d00e705802a4132087,3,0x3eb879b0e6f⟩,
⟨954,0x2000f9074039c1c20da05802a413208a,8,0x29784e4cb728e01034010d8a8a1182⟩,
⟨1273,0x496100078839c1760a903c0164082031,24,0x22000ad870103c42e02101897817132e2c5c706e203ba10b64b7c4ee9323260a40d044713b7277401d8a8a0c62⟩,
⟨1273,0x24b08003c41ce0bb03c0164082031,33,0x16e51d403c3888010c627284620a8e0cd71c042cb8b8e0b2607885c04b8b0c7727725c50b89884c0808213427c8c6213ba40d044713b7277401d003b1514⟩,
⟨1316,0x8003e41e40f107403841b40d80580264122087,7,0x5b947500f0e272844008631188⟩,
⟨1316,0x24b08003c41ce0bb05401e0082031,53,0x11e421d446246f58176293e449088696d72d6449a8b7196e12dca46a00bb8cd70a4846988c4151c2e563710b920e0200305c7063503c42e025c5863b93b92e285c4c4260404109a27749829034111c4edc9dd11f5239a47388dc807400ec5414a8a04f9⟩,
⟨1596,0xd484001f20f20740368170099,7,0x4e5c8d216e32cd659a4b339666⟩,
⟨954,0x49610007c83a01ce0bb05481e0082031,15,0x4ee443317012348380870081a00c780ee881a088e276e54508c10076⟩,
⟨1597,0x21d0f804001e20e807383601ae0b0053028413c099048822010e006,8,0x2676544c84a9136035e3d7477210c6⟩,
⟨1609,0x24b08003e01e20e706c02ec1600a904c82440f0041,60,0x1218241c5490d7f1be04cec547910226d23b8c7c411241866527831e8ca3218c230078113ba0b2a15748e811cf237254508c1161f2e56370cb8c17152e225bf49dd8c6918ee5c209db8e6a0034006079b16662c8c59a8b6b16681d883808b8092f02e265c58b8e0dc4260a4c8c81a12df⟩,
⟨1813,0x6b2049617c0a004001e20e705d82c015209103e81940c2041,37,0x8f211f22a2c4560d7a2a264ce899d90fb16f429b86918a9113ba47348e791b92e225bf49dd970a27742ad4b840e6a2dac59a07620e022e024bc0b899716260a4c8c81a12df⟩,
⟨1890,0x92c3e01b60c804001f40f1074039c1a00cc05f02e01640b00488230110087,8,0x28cc4da4a3d0e922908544c7b4933b⟩,
⟨954,0x12584001e20e705d81e0082031,75,0x37c07700a921dc617cc9b48bbf220443f43b1059f021e419c5bd10ea1bd61c543280cb70c925b58b1d962c2ce459a0b3516672ccc3b107350e0200300f10b80840625e05c20b8996182bca5690ab815632e2c5cacb8e0d0a1b8637101dd12df2304149027c89dd26464c1481a088e0cd04edc9dd11f5239a47408e791b92e305c54b8896fd277601d003b0d39⟩,
⟨1273,0x92c43a19807d03e01e20e706d034417c0b20548264122087,20,0x212a3b440d79124285a526089d8ee01ea03b8c9b491022a28006800b91821cde3cd8b3916da⟩,
⟨1316,0x1b607b02f81700b70590298132087,2,0x89d8ee3⟩,
⟨1609,0x1b22d4d89984960fa070036819c07903701680b0054024810404000e,14,0xae315e206c019645e48adb16342a405df8c0418c65c70b8b9715⟩,
⟨1813,0x1b23d63e7441fc0fc079030016c07903601980b004d0248104048020,9,0xd0811d41b0454b05132e565c90b918dcc⟩,
⟨1890,0x35379d112588843300fe07e03e81e40e006d035419c0bc05c02d81640ac04c825812208f04401e40dc06c0330124082020,23,0x1670b89857b0bae5c58324971c0e2a1b4c88494ac18c43e208920c2a0aba46e4b8a8ab516fa4da4a3d0386⟩,
⟨1273,0x92c2000f1074039c1760a9048821c082031,84,0x2bc2116432c0b871850034c3248c772e105c4c58d0a902e2c3358b8e07150da644248918c620c7a529ca4c0762218c3a341c30e801ed251dc5cd816a28cc2df49b4852428f435e8a4215122a2635fc99d133b09f24c1433413b7277416542ae91cd23a0473c8e711b92e2a5c44b7e93bb00e82ad4a8295141a7237301dd001a002e46087378f362cce59a4b3916662c765918b3516d62cd0068003b088e⟩,
⟨1597,0x9984962210ff07c02000f1074039c1760a902080dc062011,31,0x523c99e08670a261c58447066823a046e4b8a97112dfa4eec55a9514230401d8597007418ee10146e603ba2e465c90b8e17162e2610189dd09dd⟩,
⟨1609,0x67fc36c0be05c02c815c0a604c821c06c02e,3,0x237477187e4⟩,
⟨1597,0x92c2000f1074039c1760a90438104062011,48,0x26d2406031e85130c925c90b918b2e2e385c583e2971318ee10001fe8406080a27749919305206819a09dd11cd23a0473c8dc97152e225bf49dd8074156a5414a8a0dcc0774460879b16672ce45bc8b3316d62cd0068003b088e⟩,
⟨416,0x49610007883a01ce0bb054821c082031,38,0x6f809932e482cb8b8e0aa02e2c25ec69f17132e1235bc63a12f027720f1031e84f92de459980d01323260a22388fa85950aba47408e791b9169601d003b15052a2837304d283ba⟩,
⟨1273,0xd37e74415007f03c8168092041,18,0x6028c281882264862287830e5a25ec55009a5165c3730b05972b2e485c70b8b1713⟩,
⟨1186,0xd64892c2000ff07d03dc1e20e807383681780b0056027012208804381e40b0041,24,0x1ed2419c74616302c7851e8b6c9466267a128888114b31bd64da4a4f8a7e271252f86db95142c165cacb92171c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨416,0x24b08003c41d00e705d821c082031,43,0x40608c2136922044cecb6b96f527a81288a820df009f25c907348b2e2e380f10b8b0c7727725c4c4260404109a06804ee9305206822389db93ba23ea47348e811cf239c46e403a00762a0a54506e603ba⟩,
⟨416,0x12584001e20e807382ec082031,37,0x10c61f3032e066b8fd015085c581e18d3e2e2610144260d6f18e84bc09dc97012ccc59087010dfc034027749919305206822389db91e00b2a46e42ae91f5169601d003b03ba⟩,
⟨1186,0x1ac911883c41b40b004c824410e060,5,0xea02200431865c0cd7⟩,
⟨416,0x92c2000f107382ec082031,52,0x163419440a10c3b0e5a30146228a8412fe2a4067c84a22dee4f50b058df02e565c907010018165c5c7027c8c6a07885c04b8b0c7727725c4c4260404109a5444a8792df1a9206804d28dcc0774277481a088e0cd04edc9dd11d0239e46e403a0076⟩,
⟨954,0x6bdb59224b07d01e40d006102d0124082020,20,0x1634194450f0c3b0c9a3014622899d12fe2ad44d295a42c165cacb92171c165c373067c8a90⟩,
⟨1597,0xd64892c2000f105d824410e0790358168082031,29,0x11820e0a1cb03c18d4907741288b3596f10a8c2a5840207dc13ba223833413ba23a047388dc807400ec5c90a7e971c034054d063513b7⟩,
⟨1597,0x6b2449610007882ec12208703c8168082031,28,0xa8c37acb788a9f0944260c1dd0b371a1218f4447066823a047388dc8076134a5c9069294fd2e380680a9a0c6a276e2cb803a0dcc⟩,
⟨954,0x359397712583c41ca0bb03c8168082031,36,0x24b837ac66b8ffb153e0ee89378d83230425ec69f084c1ade4bc09dc89dd26464c1481a088e0cd047408e711b9169601d04328076134a5c90b8e0d981b4e54d063513b7⟩,
⟨1597,0x359224b08003c417608703c8168082031,31,0x2a7c6f589780a8c5bc47fd926f1b06460820203c4077418f44ee9034111c4ee88e811ce237201d04328076134a5c90a7e971c034036606d39534⟩,
⟨1597,0x1ac912584001e20bb04381e4082031,29,0x16f11ff615189378d83230437ac426058918ee18f4b0c172b1b3053f4b920da72a685c704ee9034111c15748e811ce2372219403b01a0⟩,
⟨1609,0x1b23d3767442f00fc07402f815209904382000f20740390190092041,8,0x1180253c6310b3714ea340c6b80e6f⟩,
⟨1609,0x3757ac7d37674449623008003e81e20e505f02f0152099048821c0f205a0248104062020,29,0xdf0266c440850e864e14fc2ca83248d9c13dc1f3830f0644153e27d06d80deb0a8c4b74692888e156a2694b6c96f12b48582cb0c172b⟩,
⟨1797,0x35edac707981e40b2049,3,0x303858f8b22⟩,
⟨1813,0xdd5ec8c1f80790390160092041,7,0x29d44bc8a9f1bd62694b05972b⟩,
⟨1609,0x1babd63e9bb3a224b11804001f40f1073036817c0bc059027013209104381e40b404902080e8062020,31,0x52189ea147a1be051984889369115c3bcc86311e41bd24f146f707150e0a54c8a97952e1b4452c4a7d8649111c5c286b8084d18d45ad8b7896f7⟩,
⟨694,0x6c8b58e0f107403681600a904c824410e060,5,0x2b6220032dc66b1532⟩,
⟨1609,0x24b11804001e20bb04381e4082031,68,0xc12167c4dc85d813e02a2c3e7061e0c8827d06d995a32c2658306f5160a2c0c5814b05899e15200ad82a30b4725c254006b095322e325c9032496f1111c19a09db91f5239a47408e791ce23725c6803a0ab500ec06806e609a5109a31dcb840d5f1ae05c60b8a97112dfa4eec1e204062774277497817132e2c18f49829323⟩,
⟨1814,0x36f9b2111883c41cc0b805802a411406a,5,0xffb24de4b90a800d61⟩,
⟨1890,0xd9169b849623107883a01cc0bb05802a413209104381e4092041,31,0x24c0458126f15203b147fd82b613ba4edcb85166b165431dcb840d621b30582cb958d970e2c46086b813ba2e3040d06d295322e2a5c44b7e93bb⟩,
⟨1890,0x6c8b4dc24b11883c41cc0bb05802a413209104381e4092041,32,0x1d4044008630cb719ac2a4053392dd1a921d88b05972b1b2e35886cc0c6916543694a9913b718ee5c2038b11821ae04ee8b8c17152e225bf49dd9034⟩,
⟨1892,0x11883c41c20b00548264122087,3,0x3a7888010c6⟩,
⟨1895,0x3647af6d63e9bb3fa24b079838017c0b0054826410e079035012408203a,6,0x48908b015203c606698705⟩,
⟨1597,0x12584001e20bb04381e4082031,37,0xf2d25ba49bca7e87670ec81d88b35864918d40f108c10c77080c21346b812f02e105c4cb8b063d13ba4c8c982888e276e473c8dc970a27745c54b8896fd277601d003b01a0⟩,
⟨1609,0x34dc24b11884001e20bb054821c082031,68,0xcb023c85488de52dc44e88a978b1a29fa32d88d28c6220ce3e207b488f922043b9c74808b026d249bc89492801f5c5794ad20f491ff84b8cb9587641abc5c641e20716080c35c0978170813ba4c8c9829034111c19a09db91f523a046e4b8513ba2e305c54b8896fd277601d055a81a00c7a591cb1e166b2c6046087378076⟩,
⟨1609,0x24b11884001e20bb054821c082031,12,0x1c964b74b8b14fe2e2619247379182111c01d80d0166b⟩,
⟨1186,0x12588c42000f105d821c082031,58,0x87d865f26743ba49360f88221a4490a4f8a9102ec37acb6b96920a8c5b8cb708dbd235046988c4151c2e5605dc5940cf91b885c902510e692e3831a81e2171618ee4ee4a7f17142e262130202084d0c92591c4ee888e0cd04edc9dd11cd23a047388dc807400ec068000b863d⟩,
⟨1609,0xd3787e02000f10730368132078,10,0x9cc11a6231054706e2171c2e2c53f8b8a1713⟩,
⟨1631,0x3757ac8d4de6e83e010007883a01ca0e006002ec0fa06102c010406e031,14,0x6f80bf21218196032208f211f2223833415a42bca5cac4fa0a91⟩,
⟨694,0x12584001e20e505d821c082031,53,0x114e115c1464460065f164a33e46f582b62e38370c6e2063c1e5a151896e926f2a1622388e691d0239e47388dc970a2e305c54b8896fd277601d055a96d92de231dcb8403c425e04c149918406230439bc42686492dca128831e81a0276e27749dd0076⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨694,0x92c2000f105d821c082031,25,0x13a225c654bca970d5e29f6540015b1182109a35c032496e5094418f44ee93b727745c60b8a97112dfa4eec03b01a0⟩,
⟨416,0x49610007882ec082031,22,0x1dd17160c9253f8b898c7425e05c04b728e021c020ad80d01323260a40d09db91f50b2a46e42ae8076⟩,
⟨694,0xd6483f01000790390168092041,2,0x4bc09a5⟩,
⟨954,0x4960f105d8218082031,54,0x8d300ff1b880ad8a9093392542440870993691f663eb8b8e0fd025c25c581e195331b465c4c202884c2e1231d097813b92cc85c04b3316d91c0038086fe0e0113ba4c8c9829034111c4edc8e811e00b2a46e42ae91f52e2a5c44b7e93bb00e801d86fb01a0⟩,
⟨1186,0x69bc4960f105d81e0082031,38,0x3288b1a187423c061a091502ec2ca06350878109837ac6f800ff19aa54a8a9591a629e046206e209dd0cd04edc8e811b900e82ad403b0df60340005c1dd172b2e485c70b8b1713⟩,
⟨1597,0x1a6fce884041e20da06002f81760b2058026410e0790380168092041,33,0x8c129704b947378c3414e613e461e07e40f8a33546f8092b1acc359040207dc29e254b04bd82b6165631a899193051bec368cb8a17242e385c58b8989a5⟩,
⟨1186,0x34de24b07882ec082031,29,0x86710d053c46f5884c0b1231dc31e84a22c305cacb92171c2e2c5c4c4ee888e0aba4edc9dd11cd239e46e403a0865156a01d80d003ba⟩,
⟨1597,0xd91892c1e20d905d81e4082031,42,0x28c8ee325ca23a86cc0767122426604360c62111c47348e791b92e145c54b8896fd277601d003b0df603400ee86b8084d078810189dd09dd25e04c149918c6a18ee5c2025113b7134a582cb959724⟩,
⟨1597,0x6c8c4960f105d81e4082031,33,0xb311366254c45714f129e44318433863d2c165cacb92088e239a473c8dc970a00e837d80d00d701cde213403b03ba078810189dd09dd25e012889829323⟩,
⟨1299,0x1b22d63e6e82f010107d03c41800bb03c81a80c205a024810406e020,27,0x27ac47909f4137237acb07952c1be25848acf0d000a265c6459f0b371ac224f4498897913ba5c606fb0dcc134a54c86d28b2a⟩,
⟨1631,0x1baadbde9bb3a217c0a003e01e40c005d82000fa06102080e006e031,8,0xf9c187854588f213e836cc3341708⟩,
⟨1814,0x12583c41b00bb03c810406e031,61,0x59f0c26172c50706441218255c6f7952c137037a832f95a32c265830b0c972b2c145818b02960b0a263358863094c111c19a09db91f523a046e4b8d007410ca2ad403b0df603400ee84268c772e10357c6b81718078810189dd09dd25e0128898293231b982694a99063d2e2a5c44b7e93bb⟩,
⟨1814,0x92c1e20d805d81e4082031,21,0xe4225c223a84600716111c473c8dc8e6f109a12884ee93ba00ec0ee8a99063d2e2a5c44b7e93bb⟩,
⟨1890,0x69bb3a20f207882f81640a904c824410e036,8,0x25c259dc28c88dd1dc63cd44751182⟩,
⟨1299,0x4960f105d81e4082031,60,0xb3e184c2e58a0e0c8824304ab8def2a5826e06f5065f2b46584cb0616192e565828b0316052c16144c3b10cb70e2c54c831e89a51b9819a09db91cd23a0473c8dc971a00e82ad403b0df603400ee84268c772e10357c6b817182e2a5c44b7e93bb078810189dd09dd25e012889829323⟩,
⟨1597,0x49617e0b0050023c0f107002ec0fe06102c010406e031,26,0x25e8b1a14180d2c32c83760fea184c3d7859f0fa4172c322090c13ba19a09dd11d0237201d055a8df603405c2025108f9⟩,
⟨1631,0xd91092c1e20d905d810406e031,44,0x5f203442cf833a0c02187832208f213e837aca960df00c7a587caf295a42aee55c0b958dc3196e21b08d28c620cd04edcb8c17152e225bf49dd8ab500ec37d80d0001707745c2042684a213ba4ee828988f9⟩,
⟨1814,0xdd5ec884960f105d810406e031,52,0x5f203442cf833a0c02187832208f213e837aca960df00c7a587caf295a42aee55c0b958668156a005c47c8cd62e2a5c4442d90c612980ee863b97081ae037d80d011f52dfa4eec9db8865111c01d81e2040625e04c14991884d094427749dd065f⟩,
⟨1892,0x1b2212585001e20bb02080f006e031,51,0xbe4068957011e4167c6f78de206741804486061e0c8819a0b8d0ab5002e23e466b10c61298197c1dd0c772e1035c04268df623ea4edc432888e00ec0f1020313ba13ba4bc02511305264654aca950dc30e2c144cb8c17152e225bf49dd81a0⟩,
⟨1892,0xd91092c2800f105d810406e031,44,0xc7a587caf295771bc437a84fa07642e34335842d90c612980ee863b97081ae037d88fa93b710ca223803b03c4080c4bc09829323109a12884ee93ba0cbe54aca950dc30e2c144cb8c17152e225bf49dd81a0⟩,
⟨1895,0x6bd358e17e0b0047821c0e004001fc0fa06102c012407c037010007c020006,9,0x34b032a129c4838c0f184819742f98613⟩,
⟨269,0xd91092c1e40f105d810406e031,80,0x1eb645209bf166a18662efc7da0ee31874325858a93690cba196008685d80b3e1d9c48615e32ad65528ab896191bd437bcad1159f2b3c56903b2152a2a5635846e18d5b2e321c5842d8cd6218c253032f8c691b4a5c704470668276e47d48e811b92e305c68b8a97112dfa4eec03a08651bec068000d00171ae031dcb840e6f109a01d81dd03c4080c4ee84ee92f009444c149918513⟩,
⟨255,0x6c8c4960f105d810406e031,26,0x31e8cb618c437c0b0f95e52b4855dc07f952b29e05cac6e21724276e5c54b8896fd277601d80d0084d094427749dd0513⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨255,0x4960f105d810406e031,7,0x434a9900ff2e2a5c44b7e93bb⟩,
⟨255,0x24b07882ec082031,26,0x78c10c60ec422b847500ff0788101842692f009440ee84ee9323260a22388e691cf23725c289dd17152e225bf49dd8076⟩,
⟨269,0x6d3b645ac7ce8892c2f00be05902c0152099048821c0e005a0248104074036,25,0xa691a9a35247d716692cee59d466b08dd218c3b8c79a88ae11d45c28b8c0d981b4a54c86b817132e2c5c708c10e69⟩,
⟨416,0x6d3b645ac7ce885e01e00790308168092041,2,0x5348b46⟩,
⟨954,0x1b4ed916b1c1f20da05f02dc1640b00548264110087,16,0x293c44909bf0f8822765918b39166a2ccc3ed07718f3523044ba4b8c11a5⟩,
⟨1186,0x1babd7a6b204961a907c83c81d00e006c02ec15209904b02200c2058028010406e020,42,0xa3b0b7a29f64f0c5c394bd1bd63064a4e92d911e4323889211300cb03e206fb16e32c8c5bb431e166b2cd259a8b3393b723a047388dc97152e225bf49dd8ab52b485794b9597082e265c588c108f9⟩,
⟨1186,0x4960e005d8258082031,57,0x11291f103ea472684a20cd04608634810d164e4ba48d28b1a26d20ee86a701a018ee5c20b05972b1b085c6073483c4080c3808b8092f0260a4c8c81a0d541ae054c842697132e2c5c704ee93ba00ec473c8e693b7111c01d08e811b919ac361807f88652e2a5c44b7e93bb⟩,
⟨954,0x24b07002ec082031,68,0x1be030e8a9f065925b237d8b7194b20c7859a4619949e1f5c3b9077384a216344da41dd11a525d235380d00b2719ac223833411cd23a0473c8dc971800e85794b05972b1b0835506b815322e2a5c44b7e93bb230421346348c772e104edc73483c4080c4ee84ee80761c045c0497817132e2c5c706c300ff10ca4c149919034⟩,
⟨255,0x12582ec082031,69,0x12fa27904f1493792801bd63e9c54f8e901b843db0b7696c91c9a5910b218df61e0438e84a610c60ca00ee80868e691c040f108c10d542e0231dc203084d1ae04bc0b8417132c16558cb8b172b2a645c706c28d841b0c03fc03b086513ba4c8c9829034111c19a09db93ba23ea47348e811cf239c46e4b8c17152e225bf49dd8074⟩,
⟨269,0x1b2307903c41d20a9,3,0x53f496f92dd⟩,
⟨954,0x1b7dd6384041f00f207883040b0037,3,0x252c6e11719⟩,
⟨1186,0x1ba90a483f00e806102c0154088014,5,0xc2408b037a8ad815b5⟩,
⟨1299,0x1b607b02f81700b705902a412c087,2,0x89d8f35⟩,
⟨1597,0x4960e005d81e40b2049,9,0x170818ee33545920b2f2e2a5c44b7e93bb⟩,
⟨1616,0x364424b05d82a0132031,33,0xf872252591086216801d1a29387bc8e69078a0f1070103f6230e5c043a50a6125e05c20b8997162e382774991930520684eec44713ba239e47388dc80ff⟩,
⟨1631,0x1b23d3784041e20e10350168092029,5,0x97b0ef03710a780df6⟩,
⟨1814,0xdd5ec8c49410107c80dc060020,4,0x1b0c18e84070a64⟩,
⟨1892,0x1bab080830416e079034010407e037,7,0x4fd84d08df0121c243047c8df6⟩,
⟨1895,0x34dc0c105d02c4122028,4,0xe88437c87190e7⟩,
⟨1959,0x1e60e00540260050021,9,0x171519a65c44351874c0e9453f8a8a150b⟩,
⟨2139,0xd9182000f206a0308124082037,2,0x5978912⟩,
⟨1441,0x334809c04c0240082021,5,0x3c409be0f5027385a1⟩,
⟨2141,0x6c8c1f808003c81c40d406802800e006e030,8,0x1a06254041a09a1133e582cb959724⟩,
⟨2150,0x7041e40e805f02dc1600a9050027c134087,9,0xe681f6641e8b3416542d065a00b3f0ee5⟩,
⟨2151,0xdd584041e20c104001e40d0037,3,0x254c9f993f2⟩,
⟨2152,0x34de0fc03581840ac041,7,0x2a446160deb2e485c70b8b1713⟩,
⟨2153,0x5c00f20710358124082030,2,0x54d082a⟩,
⟨2156,0x2000fd07903a01c20d006482f81780bb05b8280132087,11,0x48f0b5f135529a45910b210ed91e143b8c9ae1197⟩,
⟨2159,0xdebeb1c1f00f2078039810007003500dc060029,5,0x75a1a5435386aa1718⟩,
⟨2168,0x6601c20d505c0280132096,3,0x44108cd9124⟩,
⟨2189,0x1b230bc05c00fe0790388160060029,7,0x21086b18990132a1e743bc0d8b⟩,
⟨2219,0x375424a0ce03e01740b1054028013c099048822c10c008,34,0x31385cb2b40180426382640be25c106b090eb0e6435a8478171319b65c5854d0ce4134a5c706c217191b865c9044705492e305c54b888e1914c843b49f286a4⟩,
⟨2220,0x6b243f00f607382c4132095048822c0d4008,41,0x5cb0b6c189cb820a1e0e7626801348d26153434fc6e211aa224444c044706a426a85628ad2160b2e565c9066b88f911e0336c6720d8621da4f9453211b920523418a828d392e3836606d39534⟩,
⟨2221,0x35920f006c826411606a,11,0x25108d38c6219ae23c066d8ce41b0c5c708dc9029⟩,
⟨2220,0x1ac911283d817c0b8058826412c09104582180d4008,23,0x384889d88ac22544410456936919b633906c3171c20662a9c53210ed21be4f948dc90292c8859d0b3116e2⟩,
⟨2222,0x1b23d4e03c013208b03500c0052010,18,0x3bf82c1075c23c066d958a19c85cac6c3172405be29908dc90292e2a5c4470c8e7c⟩,
⟨2262,0x3645ac70f004001fe0d806a0340140060,5,0x14ba293c332c6640cd6⟩,
⟨2290,0x1baa0f083fc1c20d805b82c413209604a8244116008,19,0x4e0c45596e220fa594cb5f16c11cf840d080d0aa7155c299086f93e5237240a48981122⟩,
⟨2290,0xdd56c881fe0d8058826412c095048822c0c0008,28,0x270622acb72164f2c8c590c7c90f641fac2358479103426a82a9c53210df27ca44c08920cd62e2a5c4470c8e7c26d2336c8dc9029⟩,
⟨2299,0xdd56d382f00e106c8264116071,15,0x370c49291a718c42990b8c17152e22386473e08f019b633908dc9029⟩,
⟨2222,0xd4e02c4132095048822c0e206a,61,0x103529ae53486f5081629a81804a4f05f112ca453c8a608f211f637bc6b0861b2e325820ad0172b2b0e5618ac502c50efe0a281d7136911e0336c66b0ce405be1a909aa0aae2e345c54b888e190eee22b83990e7c21be43b4217088e2248172c2db11222e0843acb89903427ca29908dc9029⟩,
⟨2290,0x8003fc1fa0f6070836c17c08b,4,0x206a535ca6914d4⟩,
⟨2325,0x7841e80dc06c03541780b805902b0150094,6,0x93e926722244434b5f16c1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2380,0xd9103fc16209904b8244116060,85,0x7d7061001f809180000f5a172c2b401d006e216c45df847706963f58a418c9616f433286668cb2122a52b8a59949e11e437a840b06010be225948a7914c12c412f881906a426a82a9c5570aad15585c683bb970421d640d09b495712b085680ac308ae11f63584b8c96082b0e33586c2172b2b140b043bf8d6a0e645c4c86f82df075c5c58b8e042e11e0336c532088e21da4f948dc90292e2a5c4470c8e7c⟩,
⟨2219,0x6c881fe0b104c8244116060,58,0x70912a0227a53089c588ab20625b90b2796602ce45950b2316432c8444104a6103320684d505538aae15584da414508ae11f63584b8c96082b0e33586c2172b2b140b043bf8d6a0e645c4c86f82df075c5c58b8e042e11e0336c532088e21da4f948dc90292e2a5c4470c8e7c⟩,
⟨2219,0x36440b104c8244116060,60,0x19945af47eb164f240c16c42d985b61bd4172c40b061b121837bc45588fb1ac23610b8c96082b405cacac395862b140b043bf83ae11e0336c66b088e085c0b7c80c86a426a82a9c5568aac21da5c68b8a97111c3235a83bb87321cf8437c532170421d65c4cb8b171c20684f948dc9029⟩,
⟨2222,0xd4e04a01e008b01b80c0052010,13,0x77f05820eb816f8a64237240a4b8a97111c3239f06b51713⟩,
⟨2299,0x369dac709403c00d404902080c005200a,11,0x343c0f306c60000098812901340efe0a28b8c0777⟩,
⟨2380,0x36fbb4ed9105e01f00f004581840b4029,18,0x62509850f3433706e115322e2a5c4470c8e7c1ad45c4cb8b171c0eee29908dc9029⟩,
⟨2451,0xd9104001e00e106482e0140099048822c0c2029,30,0xa2b139b2330253089810ba2dc45910b1c8c781ec63d8887a8d542a6435a8b8997162e383614b8c160b2e56361067217152e22386473e0fd1⟩,
⟨2219,0x1b22058826412208b,34,0xa7788f013262c3447d88ae2b145cac6c20d5419c822ac3990d6a2e265c58a99171c111c10b816f9354154e2ab053210ed21be4f948dc90292e2a5c4470c8e7c⟩,
⟨2451,0xdd5e7401f20e106d836016209904582200e2029,28,0x271623c86f808170c3618042e585f10b623d9044706a426a82a9c5570aac27ca5690b95936911f223c066d8ce414c846e48149704⟩,
⟨2483,0x9401a007003701800a4014008,5,0x3ca04881310252⟩,
⟨2451,0x6eaf5939d007c836016209904582200e2029,32,0x293e453c8920f921f12591cb72880f1326335c31386010be23d909b495a42e56172c2d88aac2e082a9c9f288f911e0336c67206a4111c29908dc9029⟩,
⟨2605,0x34dc0b104c8244116029,41,0xdc41534264c31386010b9617c42d88f64056626ccb820798115a43ac6b5103405be1a905538aac2b484da447c8a642e2c22b8ac5172b2e4823c066d8ce41b0c22ac87693e5237240a4217088e⟩,
⟨2608,0x1a6f09404001e00b8050026412208b03881a8060029,28,0x196844907c910ba2c8858e8b1c8f6321ea0acc58709b305821e6045682df11f22990a9a0cd72e2c22b84780cdb237240a42170ce4⟩,
⟨2082,0x6c8f593a6f078032416209904582200d6029,21,0xdc40f44264c4111197111c4d505538aac27ca29908dc90292e48335c6720d861b30369ca9a0d69⟩,
⟨2451,0x9401c409204101b80c005200a,2,0x1608782⟩,
⟨2082,0xb104c8244116029,27,0x20887e88b0e132628c05169716115c223821702df26a82a9c5560a642b145cacb9208f019b633906c308ab21da4f948dc9029⟩,
⟨2605,0x4001e40e106c03241700a004c8244116060,10,0x65a11241f2442e8b22163a2c723d8c7e890f5⟩,
⟨2608,0xdd5edf75939d007903841b00b104c822c110071,43,0x527c8a791241f243e24b2396e511e4203c9c58dc21be02a6854e0627102e18042e585f10b623d9044706a426a82a9c5570aac27ca5c54b888e191cf85690b95936911f223c066d8ce414c846e48149704⟩,
⟨2609,0x375624a08003e41e40e106c03501a00a004081c40c0030,12,0x19965b00a5296e42dc237c04078a9c14c823c09b48cdb⟩,
⟨2631,0x1babce809282000f907a03c81c20d806a034017c0ba050027012c08e0388180060020,19,0x5b9483e93830be237c0300890c0c4e28c4ad2172b26d223e44780cdb0b9616d8b820a64⟩,
⟨2220,0xb104c825412208b,67,0x5958456102626fe17c46f806011218302c3138b1f12202a684a20dc4148e172c2db0fd822444490898088e1cf840683520aae2b48582cb95936911f223c066d9704161c28b45560aa714c84d501598fd6146022b439595372e285c58b898cd50e8840d0819103321be339039d88221b0c43b49f291b920525c90b9188ab⟩,
⟨2631,0x6c8f5939d007c03c01a80be05c028013209404581a8092030,32,0xc0216e82f884c7204a593cb2a16432c8444108a78c0b16562c7c4880a9a128837102a48a642c165cacb9208f026d2336c6720d86237240a4b8208ad⟩,
⟨2645,0x674033214005f02dc140099045820006e030,17,0x6270c02172c2f884c7204a593cb2a16432c84152435208f914c846e48149704⟩,
⟨2631,0x3647ac9ce804001e40f007083501a00be05c028013209404581a8092030,29,0x16e223165af840b8cc80c02527c2f88965229e45308820a551462291c9f295a42e565c909b488f911e0336c6720d8614c846e481488ad⟩,
⟨2648,0xce805002000f906c035417c0b805b8280132094045820006e030,19,0x131c2e596530c4e5b9430093920be225948a6110414aa152435208f914c846e48149704⟩,
⟨2648,0xdd5e7402000f907083601aa0d005f02e014009904a022c0e2030,17,0xcca2d8052b8b720deb101e2a6c52c0a642b485cac478136919b633908dc9029⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2082,0x58826412208b,56,0x122a3328a5714b3102e18042f8914c12c4441052a8a9a1b88296052388ac1fac28c05870a2d115a54dcb8b0cd52e285c4c39d87440e56208847c936911e0336cad20ce42e563618b9217231156437c8768aac155a2ab8553935427ca29908dc9032206840cc814888e⟩,
⟨2219,0x67404421e00ef06d833419008003841b00d506802f81780bb05c02dc1580a0048822010e060,18,0x8d705c129d648382f88e921d183a202db0f7423fc332c66514a9295a5c10b16135c⟩,
⟨2220,0x33a022911088743fc1fa0f707182000f007083741aa0d106703201820be05e02ec16e0ae05602a013208e044021c06e006,27,0x4f444b60dd51bbe06c88d6931728321704a8285f124cc3a1c2db117f291652b88ff14a9295a46104b997041dc65950b24135c⟩,
⟨2631,0x46022c07283701b00d505e02e0164094,4,0x24fa445488614b0⟩,
⟨2220,0xce804001f00e106c03541820be05e02dc1620a004c8250122037,48,0x285a06c82920ee01e7253ec52388ac21ea425c87e08ab19f425ccb4716bb2d825b4cb6f96eb2dee3fc887690df003400607718e3d1cd252c4a5696432c8a5918b39164826b8402cb210ed21c045c04b8117042308439c8718822⟩,
⟨2648,0x2290fb06d81f00e705f02dc164099047022010e006,7,0x50b40d905241dc03ce48c20ee3⟩,
⟨2675,0x7c03c81e00e006702a01000640300140060028,18,0x4200bcf2bfc340cb958d98177e1cbc6e20d862e48328066b8cd519ac5c54b88874c⟩,
⟨2676,0x67403901c60ce06401f00f007403981c00dd06a833818e0c105e02ec1500a004c824411808704001900a004101b80c0050005,24,0xbf417c48ff91bd0b6616d8087957016f45cacb8e0d841b0c33905398e81283252a4a5897042e2a5c443a61412⟩,
⟨2676,0x67404521fe0fb07703901c60ce06402000f807b83c01d00e607003741aa0d106082f81780bb05b82a014009904a024411c08c04382000c804101b80c0050005,18,0x81f11e723a04ee09e91424284643e453a01b2296a25b0a5494ad00343b8c7348bfb⟩,
⟨2701,0x22410e87b83b819c07803981c00dd06c035419e0cc065031817c0bc05d82c815c0a004d0264128091047023010e04e,9,0xbb126344ee08f3903e1d3046b4a5494ad⟩,
⟨2703,0x4481ee07f03c01cc0e006a833c1940c6057027811c04e,4,0x17624c68a5494ad⟩,
⟨2701,0x27e11208743fc1fc0f7077039419c08003d81e00ec07303801ba0d806a834419e0c605f02f01760b205702801320940488238118087,16,0x28f84f509e98a8f237a479c9e411d0151a516887c8bdd295a52c0a7b14b1⟩,
⟨2676,0xce803e01b00d5068830416e0b10500264128091040010406e028,80,0xcb01980af285c51b845cac2db0d851b0836188658ce4285c29cc5468f3a1e7644ec53a127e24d85048647110c148e52c069294f614b0417884b8bfb111c3fc0b7f09732d1c5a50b4d16aa2d6c5b4cb6f96f12dee3fc8876801a00303b8c71e8e69296252b4b2196452c8c5910b39135c201659087690e022e025c08b82118421ce438c41108ac155e2ab455717182e2a5c443a610df⟩,
⟨2701,0x1ac707802640c205c020807402800c,7,0x55c0b9582f91b08171467205cb⟩,
⟨2675,0x7c03c81e00e006703201500800320180060028,11,0x2c585868bbf2e2c36185398cd719ac5c54b88874c⟩,
⟨2675,0x23011603e01e00e507003601aa0d006702f01700b2054026412808804000dc060028,29,0x9311aa82cbc3978b0d2e26582cb8b0dc22e565c706c28d841b0c33905398fc024fc50488860a4729603494a5896942e305c54b88874c⟩,
⟨2703,0x12508c045822911086d833819a07c03901aa0be05e02ec16e0b105602a014009904a024410e006,21,0x5980ab646b88208e8820a253408bf918014b03b8093314fb295a52c48c216df2dd63b8c734935c⟩,
⟨3058,0x334418c07c03c01c00dd06a82b015009c04c82340c804101b80a0048005,27,0x2a604a80db01ac4340c6f5872f1b883618b920cd519ac3660546845228e003442e590670b6c52c447c8c8e2e2a5c443a60345⟩,
⟨3148,0x35360fc07c03c81e00e006601e80c005c,8,0x171836605bd0dc41940335c66b1715⟩,
⟨2675,0x67401f00d806a830416e0b10500264128091040010406e028,61,0xd840bf4339062605f11bbe3a608d6906523f447fc5f90f681d1829cc53a17152e221d30447097321da38f473494b1295a58b04560aaf1a4a323852386d3221852c054796482ce45914b21801a0030437c5570ab51fe03fc89ae100b2c84439c8718aad2c8c3b4870117012e045c104111184⟩,
⟨2676,0xd6383f01f00f2078039810007002e00dc060029,4,0x10de31f0b958d84⟩,
⟨3058,0x19e05f02ec14009f04e8258122087,3,0x41e874411bd⟩,
⟨3226,0x36420fc07903c013206102080dc06001f,6,0x6b28d971aaa36142fd0ce4⟩,
⟨3419,0xd9083e01e40f003801a809204101800a4048008,5,0x158a2e5609506aa8d4e⟩,
⟨3459,0x6c844ce21d0e406701f80f807903a01c00d806603101820bb05902c414009d04d025012208804001800b80410148090014005,25,0x9eb13e8370cb098dea2e565614ac5013b1ab60a286b90b0f2e2231307e0105e1bbe40f88d6888e155c2ab48769721⟩,
⟨3505,0x6eab6420fc07c038019808003881900c005c02080dc060029,16,0x14da36c0b0a0dea0eb21d6864b8d722e222df0b8a8ca119ac370cb921721⟩,
⟨3530,0x1fe0fb07b83bc1c80db04001f40f807803a01cc0e006c03541920c405f02dc1640ae04f0264122087,12,0x27a450b4292120d262e3efc79d0ecc295252b48c20e69⟩,
⟨3148,0x6c841f80f807903c01c00cc06402000e2064030017008203701800a404800a,15,0x34a05368cd618982de8b8a8b0f0d58264cb0c158a1bd65cac6d88cd7⟩,
⟨3148,0x67401f00d806a830416e0b105002741320940488200082037,73,0x158a05821e0cb958b0f1b28365cb8a8ca114e836146c30c4c1b9447406c18c9a0be22fc88fd11ff111c52c44b996942d765b4cb6f96f721da0b907718e692ca822b05578d252a0a3238a090a470da649f85399281221852c054796482ce45914b21801a0030437c5570ab51fe03fc89ae100b2c84439c8718aad2c8c3b4870117012e045c104111184⟩,
⟨3459,0x6c841f00f2078038018209904001a80c804902080dc0600290120074014005,26,0x24386e812a0325c0ce099f1220370c2db86702c10555cb95806b2b0e5610ac5013b0f0433906ad828a0a9223e455a801a⟩,
⟨3505,0xfe07d83b81c80db04001f00ec07403941c00dd06d03601920c405f02f01760b704e0264122087,12,0x278e4ee08f3942d0a4843cc7df8f3a1ea64610734935c⟩,
⟨3459,0x6c875340f807903c01c00c8060826410006402080dc0600290120074014005,4,0x1b0635c85879711⟩,
⟨2676,0xd916a6c1f00f007303801ba0d504c820008203701800a403a005,12,0x16f451c003f8a74151a339066b171c296232380689715⟩,
⟨2675,0x33a00f806c03541820b705882801320940488200082037,75,0x51c063e03211a06335cae1006200ae1d68672172b04a637106c3172414e8366022917151b0636c406885cb0b6c31309408a7324fc49b03699412191c443052394b02a0a349454788ac26b8402cb2416722c8c5914b2196421da40068701001805c85c04b811704111c52b4a5888f91fe05a50b5b16df2de23fc88c20822156a2ab85568aaf21da439c87190df⟩,
⟨2676,0x19d107c038010006403000dc060029,12,0xeb45cac6818dc42e4835c06500cd619aa5c54b88970b⟩,
⟨1833,0xce883801820b104c82440c8028,7,0x1ca46720d0819aa1d2839690df⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3148,0x67441f00f207283801820b104c8244100037,18,0x6b8171310de5c58b95971c1b0836186720a740e525414692888e21da5c54b88970b⟩,
⟨2676,0xce883e01e40f0072038013208003200dc060029,13,0x17132e2c35c0b8e0d541b0c339053a0d142e305c54b88970b⟩,
⟨3530,0x358e0f807802dc10007003280dc060029,6,0x3ab972b1a9c3610b8c0d1d⟩,
⟨2676,0xce883e01e40f0072038016e09904000dc060029,11,0x1d5cb958dc42e4833586720dca14e85c54b88970b⟩,
⟨2676,0x67441f00f2070030416e0b104c8244100037,12,0x1b0c5c70672171619aa5c4c3a50a741898223887690df⟩,
⟨3148,0x359210007803901c20d806a82f01700ac050026412208a04001940c0056,16,0x25ec32c89e214ae29665bc4b6696c118e03fc8602912418545c906c3171c⟩,
⟨3530,0x1a9d070834412208003881a00ca030,9,0xb7b105a43e85fd95fe2e565c90b8e1716⟩,
⟨3557,0x35921e008003fc1c20d806a0340140060,4,0x293e52e86640ccb⟩,
⟨3617,0x4620ff073836017c0b805b828013208a,6,0x8950ee01dc63fc87009677⟩,
⟨3530,0xce883e01e00e4070830416e0ac054026412208a04000dc060028,38,0x4f389fc295c32386260cca1bca5b047108dca26ec26046f8160b129c346447d172b12ac34986e20d862e4825d4684971c1a723588b8b14fe2e285c4c3a5072d230e431467d0973⟩,
⟨3713,0x1b23ce883e01e00b704000dc060029,15,0x21086b20d631a06267c3ab960b2bfc1d683cf972b1b883618b92076f⟩,
⟨3733,0xd916b1c3c00ff07083601a00cd0608280122060,3,0x32c846b13f0⟩,
⟨3734,0x8c41b00c905b828013208a,3,0x3c207009647⟩,
⟨3741,0xe4039c1c20d806483041760b704c8244110087,17,0x15111d2459c87c281b22c8a590800d0f5a1e143ce47718017230e43149ae136e⟩,
⟨3764,0x19ba11803c81c20d80648304162099048822010c060,15,0x32d089213541f2442e87cd16422e0237fc6fe0e021044461c86290f5⟩,
⟨3779,0x6a734da0f207203841b00c105d82dc1620990488180052009,13,0xe9d29f63ad0b4a0e96161a0a281598822218a5c201731713⟩,
⟨3836,0x6b1c1f00f003901a80d2029,4,0x1a9c1e683ca1718⟩,
⟨3864,0x3374230079039c1c20d806483041760b70588264122060,4,0x1d3a3ad07e89694⟩,
⟨3617,0xd9169b41f00e407083601820bb05b82c413209104001a806e029,47,0x3a5487d0b7a104e2c3478c16c11c4237bc4ab89a01a443450a800d612e32370c6c216082bf45cacac395862b1426cc761888e1044461c86297182e3433e84b9876f2a645c2017317132e2c5c709b70efc1b4a5c54b8890ed⟩,
⟨3530,0x67441f00e4070830416e0b104c8244100037,22,0x5320808276e2c348d091971c4235c087597132e2c5c707408dca111c208887690e321be5c54b88970b⟩,
⟨2056,0x36459d107803841b20bb054026406e030,11,0x299040413b7161a46848cb97152e225c2cb8b171c⟩,
⟨3617,0x6c8b58e2300b804001fe0fd07d03d01ca0e106c02f0140080038819c0c0030,9,0xbfb11ac20d8a570d7a278a4f1cb7896c1⟩,
⟨3617,0x6c8b58f9ba07c03941c20d806082ec16e0b104c824410006a02480dc05200a,43,0x38f07348e012c8e38849dc0def124c4d505320dea18ee31e06d80db51264253c6e18d842c1057e867e96192e56561cac315842b1426cc145088e10444314b8c171a19f425cc69293b00ede3bf06d290ed⟩,
⟨3733,0xd916b1c4421e00e404001ca0e106c03401920bc05c02c814009904b022010e060,10,0x7ab949e1f7a45fca0a127e1db23328664150b⟩,
⟨3733,0x69bb3a20f8070830416e0b104c8244100037,49,0x149e1eae44907de91092a10505093f03c2276e43b89aa0e952c863c2877196c12d283ad074b0fd121ea2c3471088082e2c5c70740935c27601d286b810eb05cc5c20447042e1044461c86290ed21be5c54b88970b19f425cca858dca⟩,
⟨3779,0xd64e90f37424b07e83c81c20c105f026412208a,7,0x37f0750967e29b248e88c390c5⟩,
⟨3764,0x66e81e40e106c03241820b104c824410c060,4,0x1d683f447008822⟩,
⟨3801,0xd37e6e81ca0e106082ec16209904882181000790350180082037,44,0x17f6379441414ae1af44f149e393b81be024984bd8b0e1d685bc4b608e01111c20888628da31b0c57f8b0f895612ea3588b8a0db5129e582cb9593ca134225406840d2511f45c90b8e0d3f21da5c58b89950b⟩,
⟨2309,0x69bf4879ba07283841820bb05b82c413209104001e40d4037,37,0xdf012184ee04828ecb2dda590cb210f921cd23b8c76c8a641d864db841110c519f425cc6c309561342254047d0db5129e3420692960b2e565c90b8e0d3f21da5c58b89950b⟩,
⟨2309,0x33a20f8070830416e0b104c8244100037,21,0x7ef0e1e1fe83e889be120a1d1839687481d023710b8e17162e263a546e5088e21da439c87190df⟩,
⟨3530,0x33a20f807803841820b705702b01500990488228102028,18,0x9bb0ec31be029906f58d8b153436286e20d862e4854d0b8e17162e261d183a50748⟩,
⟨3713,0xd91e7441f00f0070830416e0ae056028013208a04080dc060029,33,0x119f1f244edc77192f42c88402c6fe02b32cfe5a00b3f09b314a80b609bb055d279437c05320deb2b14362c54d0d8a0f3e5cac6e20d862e48461c6fb076f⟩,
⟨3733,0x6c8b58e24b08003841820bb05b82c4132091,18,0x71e0e692c883808b40170114a84edc8770ab51044461c86297132e2c5c709d8136e⟩,
⟨3779,0x358e1b607903c017c0b805b82c812c08704081e40d406802080dc060029,13,0x6ab1a545628770172b1be035506c20aa015345c600910017⟩,
⟨3801,0xd6383e01e40f006c02f81700b7059028013209104382040d406802080dc060029,18,0x7700df01a542a706b086ad1a9c370c6e10ec32ce459087c901221cd23b8c00b9718⟩,
⟨3864,0x3755ac707c03c0102041,4,0x1534370c6c21718⟩,
⟨2309,0x19d107c03841820b70588264122037,39,0xb04ac50b0d2e563ad0b840f181db2299074a8efc10104db89ae0d7021d60b98b8997161b4a54c8b8e0e811b9437d84828cfa111c20888c390c521da439c87190df2e2a5c44b858973⟩,
⟨3530,0xd916b1c1f00f00700264102041,7,0x37086c28a9019c83358a991718⟩,
⟨3530,0x6b1c1f00f00700264102041,4,0x153437106c30dca⟩,
⟨3713,0x36479d107c030416e0b104c8244102037,44,0x1e122c34701028a14a85c044d993b726ec4f28b8b10ee0e9443ac6f80deb19a6335c66a958a1a8623e86c58d8a19c85cac6e20d862e4822384111187218a437c6fb02d80aba29906e509052e2a5c44b8590ed⟩,
⟨3713,0x19d107c030416e0b104c8244102037,42,0x586828a1e1226cc7010a542b145c043b78efc276e4db89d8172b21dc1d286b810eb1b085c4c67217161b4a3358a99171c1d020b602ae8a641b9437d84470822230e431487690df2e2a5c44b858905⟩,
⟨2309,0xce883e01820b70588264122037,11,0x33906c30cd32a6429d0740890521da5c54b88970b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2676,0x36479d1070030416e0b104c8244100037,43,0x340c35f06ab00c4048800c170121dc4d506f5938427d25b94a2a0e9612aa2c3414509b30f2a1dbcb8b074a1ae00b986698ca019ae3354ac50ce42e563618b92088e1044431487690df2e2a5c44b858905⟩,
⟨3713,0xda76c8436c12807c82f81700b7059026410e06801b80c0052005,8,0x2710149069507030d5604ac3b78122⟩,
⟨3713,0x3645a6d12583e41c00c105d82dc16209904881a806e029,54,0xa4f118f270e4df88f3939a21e6399c7878b0d0efe352474093f42dc859c852a16b32c8e5918b210e3e1c8039047348e0200304694b8093b723ea43b855a888e1044461c86297182e265c58b8e13b026b84db86aa15322b145cac6c20ce419ac43b4b8a9711⟩,
⟨3713,0x1b22ce883801820b70588264122037,38,0xa7f938827305308b728e962330515858688fb26a82990740958a1aa85cac3a50d7021d60b986c2171319c85c5866b15322e3822384111187218a43b486f97182e2a5c44b858905⟩,
⟨2676,0xce883801820b70588264122037,35,0x5b9474b138423305150586828a13661e543b797160e9435c01730cd31940335c66a958a1bec3390b958a741b0c5c90740888e1044431487690df2e2a5c44b858905⟩,
⟨3713,0xd91e6e81f20f207083241820b70588264122060,9,0xe561e14515075a0fd1230e43149f711a7⟩,
⟨3908,0x1ac709403c00d404901b80c005200a,4,0x13661dfc145076f⟩,
⟨3911,0x6c8c2000f907903a01b00b70500264114088,5,0xe012dca3b8c9c20f8f⟩,
⟨3955,0xd91e9b81f20d806082dc1620910450218102037,10,0x40790ee2dca5c047008e02111c5c906c310ed⟩,
⟨3713,0x1b23d3769b42500f907903841820be05b82c413209104081a806e029,39,0x44f49c416e42ce434acb2316420e061ab07c9012b02443b8c00b8f73056635884d98d980f30369cb8b0b0d1d02361841110c519f425cc9f711a70ede5c207a202e62e2a5c44876888e⟩,
⟨3764,0x66e81f20f207083241820b70588264122060,11,0x3958a298f0a1d2c3ad07e88822230e43149f711a7⟩,
⟨3955,0x1b50d9184a02000f906c02f816e0a004c822010e07103400dc060029,15,0x44f49c416e42ce434acb2316420e061ab07c9012b02443b8c00b876f⟩,
⟨3713,0xd3769b42500f907903841820be05e02dc16209904881a806e029,42,0x4059122229829507c48f922cfc5908b808dfc1c043dcc15995a413663588b9587951b303a046c317241b4e5c70b8b0b0d1e8822384111187218a43b4b8a971127dc469c3b782e61d685c2067d0973⟩,
⟨3955,0x7e033010007c83841700b70500264110037,6,0x8d5113012ca3e247c911a7⟩,
⟨3961,0x2280fc04001f20f207083601a00b805b828012e037,5,0x13921968259467d0973⟩,
⟨4023,0xd916b1c1f20f2070830416e0b104c824410c037,22,0x9be149e226021e08820f7919903f587b996422dca5b046ff8dfc1c0220888c390c519f425cc9f711a7⟩,
⟨3713,0x34dd9d1079030416e0b104c824406e029,62,0x6658bfb192c20e84940d331a542a709c40def02fa3c14b5f16e42c8e5910b2316421f2439a477180171f6e2c343d00a642e2c358474a971c2e323610b9215fa2c325cacac315852b0856287408eb426dc4ec06b810eb2e1022388c390c521da5c60b8d17152e225c2c67d097327dc469c53a0905⟩,
⟨3733,0x4a00d004901b80c005200a,3,0xa284d9876f⟩,
⟨4023,0x34de10007c83c81c20b805b828013208a04400dc060029,16,0x1ee65b80b2102e01d2a2c38a2a0d491e8e469cac5172b2e485c70b8b1713⟩,
⟨3713,0x19d1079030416e0b104c824406e029,29,0xd080dd01b1816f026204a43a543c10b0e1fa20acc7db958a2e563618b92171c2e2c5c4c740876f111c20888c390c521da4fb853a0905⟩,
⟨4023,0x2a005000b,5,0x1305b60b6403682dc⟩,
⟨3961,0x6b241f20f2070830416e0b104c824410c037,22,0x9be149f226021e08820f7919903f587b996422dca5b046ff8dfc1c0220888c390c519f425cc9f711a7⟩,
⟨4091,0x3f01b608003e41ce0d805f02dc12c087,3,0x44f479c9388⟩,
⟨3713,0xce883c81820b70588264122037,58,0x6658bfb192c20a44940d331a563fec54e0df014a84ec078296be2d045b90808900b2ce4591cb2216462c8659087c90e691dc63de4b0f95fe2e563618b92171c1ac45c5858717142e263ad03a5072d0e903a044470822230e431487690e721c6437c67d097327dc469c53a0905⟩,
⟨2309,0x67441820b70588264122037,35,0x3a54581158a0f2a3a58b95874a2dca0b9c6c3171929fc4e7ca9995322a7235b8a8a150b1b443a048d393ee14e83730482888e1044461c86290ed21be5c54b88970b⟩,
⟨2676,0x67441e60c10588264122037,44,0x13f21af018607d91a061b8c356006200ae04ac09100182e0243b84d98cdb2b141e543b789dd19c85cac3a510eb05ce3618b8c94fe2a6654c8a9c8d6e2a28542c6d1088e104443b486f97152e225c2c9b48905⟩,
⟨3713,0x36a3b23d3767441820b104c824406e029,51,0x25486af13f01bd651506a48a5424743c3471f1197161a4404b8b0e691940369c7010d982e0235887a211cf23a04edc9d810ee1ae043ac4470822230e4314b8a97112e1629d0b91958a2e565c908dc8ab505b0157466d8ce41b0c43b49b48905⟩,
⟨3713,0x1b51d91e7441820b104c824406e029,42,0x3cf884227dc37d852a0ea11c045c048e793b9276053644df0d6b1ac8358c4e98d622e2c3354b8a17131d0222384111187218a439c8718a742bfc5cacb9211b9156a336c6720d8621da4da44829709⟩,
⟨3713,0xda8ec8f3a20c10588264122037,6,0xb8a0d620e941cb474090df⟩,
⟨3764,0x92c38010006082ec1700a0,5,0xa54239e4ec08dc8ab5⟩,
⟨3961,0x33a20ae05602a0076028,4,0xfde1c3c3fd07d1⟩,
⟨1833,0x1b23ce883981820b104c824406e028,36,0x1c043a84b808eb4277226f87bc971612ea5364b8987290e8c1d283a40822230e431487390e321be336c6720d8621da4da44828d2529fa36606d08e812e2a5c44b858a74⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1833,0xd91e7441cc0c10588264122037,45,0x13ee19aa370875a10ee09164034b3f1701038837f86fe00180000005c09102650f241ab03b787291a5622384111187218a439c87197152e225c2c53a17232b145cacb9202d80aba336c6720d8621da4da44828e81⟩,
⟨3489,0x4960fd07903841820bb0500264114088,9,0xe3e233e37f0b3f123a230e4edc8e791b9⟩,
⟨4120,0x36479d112583c81820bb050026411407103280dc060029,29,0x9f90d780c303ec87af19aa36846f586be00c4015c00002b30dca07944d986d40d8c1e543b78ce42b145cacb9202d80aba348468e89dd⟩,
⟨4120,0x6d436479d112583c81820bb054026412208a038819406e030,18,0x7508eb41c0425d4b8b170119aa5c4c9dc874a0e9040609db9187218a33906cc0d21⟩,
⟨4292,0x33a20ba05702b0150028,3,0x26f87bc8746⟩,
⟨1833,0x6c8f3a20c10588264122037,50,0x8dd112219903bbc85d119721ea2c387a210c412ea3354700164c2d785908875900f201640606cc0d1d1a423454a8287291d020b608dc855d19b65628672172b1b0c5c904470822230e431487690e721c6437cb8a97112e164da44828a74⟩,
⟨3713,0xdd5e9bb3a20fc05b01c40d006501d00c0052005,7,0x18813386be2b1437acb958122⟩,
⟨4120,0x69bb3a212807f03e016c08003c81c40ca03a01b80c0052005,18,0x4ab8def13401af009987d900c41ebc13381312e345c54b88970b0ede04883cf8d22⟩,
⟨3713,0x34dd9d107f03f01f00b604001c40ca03a01b80c0052005,17,0x9a012ae58206f795872b1440606910dc31d025c60b8d17152e225c2c3b7879f⟩,
⟨4120,0x3755ac707e03e01e408003881a80d006401b80c0052024,14,0x4a78db32c1037a8ac3875a0d58343c6b097191b865c686af9718⟩,
⟨3489,0x36459d112583c81e00c105d82d8140099045022010e07101b80c0052005,27,0x3428356895320303a043cf93f027dc37d875a0e3e1b4232dc66b0ce4230e5c60b8a97112e1635c0b8997162e3827749db8122⟩,
⟨3489,0x67444960c10588264122037,62,0x37a844c13401f4c0b40d221a1e1b8c02d80621a9c1aac35502671bec51586a48eb41e1a43dc71f0b0d16123d10b05958a2e5635506c20da11cd2048870100182e0247409db90ee237222384111187218a43b4b8c17152e225c2c9b4890514e80b986b809dd21d61dbc3a517132e2c5c7039490df⟩,
⟨3713,0xbc01e40ec0740340184082038,2,0x4d00a90⟩,
⟨4120,0x6eaf6fbac8ce889281e40e706482f016c09904882280d006501d00dc060029,40,0x2de038009e08e231b843a0437a947308982de86f58d1f0fac1f686bd030c00b6015c3e900000dc6079435502672e2a5c44b8582e62e265c583b78a6419b653bc9b4958a2c165cac7e886c6⟩,
⟨4120,0x6b233a224a08003c81e00d805e02e016c09904882280e406501d00dc060029,32,0x28583f0c9c816941c02388c77e0d49203053fc6928d852e3035507e890f5161a3d10ac5172b1b08339066d82e61ae05c4cb8a97112e2c5c2ca779369⟩,
⟨1833,0x33a20c10588264122037,48,0x1c023a90b72938e289437083ab0d0f1a2840605868f442c165628b958d541b0836144040ce429de336c9aa0a641b424ec04ee874a1ae043ac17317132e2c3694b8e072914e84da4482888e1044461c87690df2e305c54b88970b⟩,
⟨2056,0xce889281f20f005c02c4140099045019006c029,30,0xb72938e1d2c2c3447d8d141aa823a86b802e62e265628b8b172b2a645c706c20d86234e3390a778cdb26a8299044717182e2a5c44b8588f0⟩,
⟨2309,0xd9169b42500f907903c01b40be05c02dc1640a004c822010e06a01b00c0052005,21,0x12e0efe2c347e294981e761c0c9c3937e11ba2388b4916722c8a5908b8b0e412e385c54b888ee3⟩,
⟨2309,0x34da24b09403e41e40f006082ec16e0a004c822010e06a01b00c0052005,33,0xfc5161a52600970f3b0e064e1c9bf07952e2c23744710ca019ae5a48b3913ee2c8a590875a0f921c7c32d86720d86120a461cb8a971126b84db89db8ee3⟩,
⟨2676,0x358e0f907983c01820be05e02dc1640a004c821c080036,7,0x334c67213ee1b0c22c4a99152f⟩,
⟨2309,0x1a6ece8892c1f20c10588264122029,34,0x9f70eb419ac38f867211a51b085c90b95958a120a29d07348e0200305c049db936e26b84ec087708ea1ae043ac4470822230e431487697152e225c2c3948ab5⟩,
⟨2676,0x1ac912584001c20c105d826412208a,8,0x1bf83a84b3f0eb4276e461c8629534⟩,
⟨2056,0xce883e41820b104c82440c8029,28,0x1c8039a465f8e002d784034807900b14e84fb866a8d9019c83618a9a171c2e2c5c4c48291b9101020888c390c521da439c8718729⟩,
⟨3489,0x69bc4960ba05c02b81580a004c824411406803000e0060029,28,0x2374448865f0eef217443d48cb8b0e0514094809100171c005930b5e1642201e402c8dc82d80aba5628b9597242e385c58b898cd5⟩,
⟨4120,0x34df9d112583e01e00c105702b01320910450190060029,27,0x21086b20d631a0634e06f809a127e04fbc6fb0a741b423354aff07780f3e3390b958dc41b0c5c90b8e17161b465c4c8c390c5⟩,
⟨4306,0x1ac907f03f010007903501a00c8038,6,0x69c0df013425c90684971c⟩,
⟨4785,0x1b2307f03f010007903501a00c8038,6,0x6818d381b3637c04d09724⟩,
⟨4306,0x69b42020f807083681a00c105d82dc14009b04c822010e07903501a00c805a01b00c0052005,34,0x4c29608165a3584ac38b0d2e3204bc7d809a10e0650b46db88dd11a25b68b391642234238f0a9912b12e2c43489f813ef1bec461cb8a9711239a473c7718778⟩,
⟨4785,0x92c2000e106082ec16e0a004c822010e036,13,0xe3e234054bcb3f08b11d68461c55a93b0276e47348e791b9⟩,
⟨4836,0xce8892c1f00e106803041760b7050026411008703881a80c805a01b00c0052005,36,0x1f6050b446e88d1161a5b68b390b1d2c845c5841991a11c7854c8b8e0dc31b8843483cf91872e305c54b88970b11e04edc8e691d0239e46e47718cf91bec4fbc9f812b1⟩,
⟨4306,0x33a224b07c03c01c20c105d82dc13209104381a80c805a01b00c0052005,16,0x21a41e686a712e42562440486297182e2a5c44b8588f0276e47408dc8e69⟩,
⟨4836,0x358e0f007002000f207003501a00b4038,8,0x130a582c6aa172b189c54c86c20d86⟩,
⟨4837,0x1ac7078038017c0b805b82c814009904b022010007903501a00c805a01b00c0052005,18,0x7c9164618c459d84ca08dd0dfe1c0c097958a2e56340cb920ca019ac33909720778⟩,
⟨2225,0x12584001f00e006082ec16e0a004c822010e036,19,0x4490a1794b81c5c3c2471f16ad2c8854bcb4008b11d68461c55a93b0276e47348e791b9⟩,
⟨4841,0xd63892c1f00f007002640f006a,4,0x19c8328c6a71718⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨4120,0xce8892c1820b104c82440c8029,33,0x12e50f344ba46fb08b121a43b8c7348e0200305c048e791cd18ee43b84750d7021d65c2080c11b9111c20888c390c521da439c87197152e225c2c3948808⟩,
⟨4306,0x3645ac709403841b40be05c02dc1640a004c822010e07903400d8060029,8,0x11ba59c83819642025e38f07718017⟩,
⟨2056,0x67441820b104c82440c8029,53,0x149e229e44907c910ba2c8437f086911971fa231e0586899e11f64d7077e0d5411d435c087582e62e26582cac50a902e2c5cac6ca0da52a645c706c20d851b0c33903bb8aae29de336c5321018101022384111187218a43b4b8c17152e225c2c4780729⟩,
⟨4120,0xd6389281f00f007082f81700b7059028013208a03280d8060029,32,0x2cec380047290d20e060acc63c0db70da809a46250e812c1656283c48d2215205caca990d4e1b083618672077719b62990b8c08f01a4a3bf068e8d21⟩,
⟨4837,0x358e0f0070836817c0b805b82c8140099044021c0f207003400d8060029,5,0x158a2e5643486c20d86⟩,
⟨4918,0x6c8b58e0e4070836817c0bb05c02dc14009b04c822010e036,10,0x95108dd11a253d8b3916421c7854c89ae0ee3⟩,
⟨4837,0x1bd7d6383c01c20da05f02e016e0b2050026411008703e81e40d006501b00c0052005,6,0x3102690d7c4b94363158a⟩,
⟨4120,0x1a6ece883e01c20c10588264122029,34,0x6e212e51bd65cacb92133627de4ac47348e0200305c049db90ee237240604470822230e43146928efc1a3a348440417152e225c2c876935c26dc23a839490eb⟩,
⟨2225,0xd3767441f00c10588264122029,44,0x2ce4590846e8f921e723188a7e878819a6335867212e41bec22c47718e691c045c043bc0c7721dc4ba4a77901826dc4d7047510eb2e1020888c390c511e01ca46928d171df8347469088082e2a5c44b8590ed⟩,
⟨2225,0x67441f00c10588264122029,43,0x1af80310deb00004fbc16c01c714e8157436a02531b42335466d958a0ef03390b958dc41b0c5c90b8e17162e285c4c4588efc111c20888c390c521da439c87197152e225c2c47807291a4234743630808⟩,
⟨3191,0x69bc4cc0f907803901820ae056026412208a,22,0x7200e69197e3800b5e100d201e402c53a13ee2372335466d8d9019c83618b8e15142e2c53f8b8990c5⟩,
⟨2056,0x33a20c10588264122029,42,0x9c80e9627102c3469508fb2b143550b8b172b2a645c706c20d86234e3390a778cdb26a8299048288ea05cc31dc4588d1d1a2e3494404088e1044461c86290ed21ce438cb8c17152e225c2c4780729⟩,
⟨2225,0xce882a010007f03e81c40d006501d00c0050005,15,0x1c18402830f1084020868f06be025057f8b9597242e385c58b89874a⟩,
⟨1833,0x19d106082c4132091,57,0x6f00dbe282c5720bec28f42f083830b600fba2e144210d331a70342045888371a7e37c06f58dc400304fc09f793ee1bec5c048e80a74277246e466a8cdb2c3e57f8672172b1b0c5c90a9a171c2e2c5c4c8620f790e941cb43a4080811e01ca4447082221da439c87190df⟩,
⟨2056,0x92c1820b104c82440c0028,22,0x7ce91a22e2c590866a971320160ea0a6d13ba085c461c86290e721c639a470117012e045c103948822⟩,
⟨2225,0x6c8f4de21c08003841700b70500264110087038810406e030,16,0x123021a45a08dc418c42c387b98f921e145b80b2115fe2c165cacb920ee3⟩,
⟨2309,0x1b23d3783841b2099038810406e030,12,0x123021a45a08dc4161c469c8cb8c622bfc582cb959724⟩,
⟨2346,0x3647ac9d37892843a1fc07082ec16e09104381e40e206a03401900b6037,17,0x13b81be03b2ca86892612543454684161f2e565c906b10d982a68369c54d0a64⟩,
⟨2346,0x3647ac9d37892843a100078036017c0bc05d82e01580a004c824411408703c81a80d0049,30,0xa4c0f50189853f8692892a18f02cb8488153419ae59c89ae16ed2c863e4877193691cd2373048c08f019b63390b05972b2e482a685320d86⟩,
⟨2346,0x1b23d64e9bf3a024a10e84001e00d805f02f01760b8056028013209104501e40d4068,39,0x37c049494a5192c22ac66590f5161c24a8b05961f2e565c9053208f019ae59c8b2416b72c8658e8b2296be2c883e48771936919b633906c30e691c045c04b8117041ac43660a9a0da7⟩,
⟨2346,0x6c8f593a6fce809282000f005f02f01760b8056028013209104501a80d0030,43,0x2fec665883a192c34cc4940df01a56203c7828ffb1b8824a8aff161f2e565c90b3908b12c8e5b90b2316be2c883e484828cd711e02990771936919b633906c30e691c045c04b8117041ac43660a9a0da7⟩,
⟨2346,0x3647ac9d37e74049410007802f81780bb05c02b014009904882280d4030,23,0x37109c20d3f1a9224a8a9a16e42c8c3e484828cd711e02990771936919b633906c30e691c045c04b811704⟩,
⟨2156,0x3647ac9d3787e02000d805f02f01760b7050026410e07103581a4082030,16,0x10d82fec587083d152c21a46a18dc427083524aff172b2e4854d066b8ce4⟩,
⟨2156,0x1b23d64e9bf3a024a08003c017c0bc05c02b81580a004c8244114030,30,0x6e20a9a101e21084360d641ac624a8b7216461f24241480588b11cd257f8b95972414c823c0771936919b63808b8097022e08335c6720d86⟩,
⟨2309,0xda86c8c49410007c83c81c20be05c028013208804381c40d0030,30,0x5fd8ccb1074325869989281a5637c04078ffb1e0a5af8b7216722c8e5910b2316421f24469caff161f2e565c9053208f01dc64da466d8ce4⟩,
⟨2346,0xda86c8f5939d011087803bc1b60cd06402000d806802f81780bb05c02dc1580a0048822010e0790388180082037,11,0x37c04948de5192c22ac665960b2c3e5cacb920cd7⟩,
⟨2309,0x3647ac912503041760b104c82440d4068,65,0xdf0277020d49e38d2b29fa35e852c085d1072425c5fd892a2d7c58e8b7696da2d6e5920b3916442c8a590cb210f9218c42a6848c0dc4120a22388c390c521c6006800c0e692bfc582cb95972426a82ab855688f911e029907718e022e025c08b8207291044335c9ae136919b633906c310ed1ac43660a9a0da7⟩,
⟨2156,0x6c8f5920c10588264122028,37,0xf4715fe371059d0d3f1a922414397876710d8335c6d39534111c461c86290e721c639a470117012e045c1039488220e98437c9aa0aae155a29909b48cdb101033906c310ed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2309,0xd91e74049410007c836017c0bc05c02c814009904882280e2030,45,0x6270b6e172c2f405b622784488892096c22124e808c2927e2a182430a7e8df0101e3fec78296e42ce45950b2396462c8659087a38f921f2239a4ad2172b2e4823e44780a641dc64da466d8ce41c045c04b811704⟩,
⟨2346,0x1babcd1092833210007c83d01d80db05e02ec1700a404c81c406001f,20,0xc4e2a6c2db85cb1bd616d89d791722dda593cb2316432b485cac47c860111e0336c6720a64⟩,
⟨338,0x6dfb6479d012508742000f907b03d01e40e906d830417c0bc05d82641220870388160060005,34,0x8e991ac1be02a7031385b70b9616d874d092a24fc5438a7e8f390c0205482f416f22ce459508c397042ac65690b95972411f223c05320ee326b84da466d8ce4⟩,
⟨2346,0xfe07b02000fd07c83d01e00e906d82f01760ac,5,0x13c525f454189da93af⟩,
⟨2676,0x33a00fa06d82f81780bb05b824410e01e,6,0x8d89658239217a82f8935c⟩,
⟨3148,0x50010004101b80c003e01d,5,0x6270b6e180447c85cb⟩,
⟨338,0x6c8f3a024a08003e41e40f0074836c1b20c105f02f01760ac04c824410e0720350124060005,37,0x90a121837c06ef913814e817c46260d0302f42a6c6f5892a0b6c3a68b7616c82c840548a6514c9218a5c10ad2161f2e565c9053208f01dc64d709b48cdb19c836186310d98⟩,
⟨3191,0x6c8c4ce0fb06d82ec0e40710350124082005,14,0x4850d03121805e86f80d8f1bd64ed89da8ddf2c3e5cacb9208f0⟩,
⟨338,0x3647a9cd36e74049410007c83c01820be05e02ec15809904882280d4030,49,0x11d32de446c8b7016e50c404e2ca9e0df01bd62a7054d8c4c0b9616dc2db0a741f1831dc0a90b0d1940334c65b1198234e24148c390c5003039a4b8a97112b485cacb9208f911e029907718e022e025c08b82135c26d2336c6720d86⟩,
⟨3489,0x33a019e0ce05001b60c105f02f01760b204c8258122087040010406e030,11,0x534c8830f8c238644882db0c4c0bd04314b820e69⟩,
⟨3787,0x3647ac8d3683ec1f00c105d82dc16209904881a8082037,60,0x1be04ee0417085d133e2c505a08b0d1f603cec292095b29302de8539905120bc441489105b30b6c31302f88e9823a054c08c397112c1623e4b8b16721b42593cb2196542c843e486310943218a39a454d0dc41b0c43b49ae0ee3155a2ab8ad2172b2e483808b8097022e082088394888e⟩,
⟨3911,0x22108003f41f40e505e02e0164094,5,0x127f22124f1ca8696ed⟩,
⟨3955,0x1b23d4e69b72ec23007c03c81d00da06c02280e206a03481900c0010,9,0x3c219402c346818b3c1a605c54b888dc4⟩,
⟨4120,0x1b2304001e40e806a0340190070037,6,0x681894f133e582cb959724⟩,
⟨3955,0x1b23d4e69b42000fa07c03681820b705902c413209404881a8082037,42,0x7b98d49203036c06f58f471a4a53f47a8149814e6443c217118721c6437cb920ce4155c2ab447c96432c8c591cb3916421f2431884a18a9a1b8836188768ee3218a39a470117012e045c103948822⟩,
⟨4785,0x3647ac711088741e40e606d03501820be05b828013e096048821c1000710350180082037,16,0x1a0624a06500d251be03ac4a7e90802930587cb959724192c42047441654⟩,
⟨338,0x36460c10588264122028,67,0x254c79512f419a635149588a581d10156c89111241ee616608d68ecb1b42593cb6d16482ce45950b2296432c843e486310943153437100a9135c0e5e1d9cb89971610d83b8c9b488f0155a2ab866d935414c82020ad20ce42e563618b92088e218a43b4871801a003039a470117012e045c1039488222e2a5c443a610df⟩,
⟨2056,0x6c8b58f9d013383681820be05d826412a09104382000f2071035010406e030,43,0x2a649dc0d6112162540b8c8ddf19fa5cac8d6959e2b4834942e08c4c0c0253ec2f88f501d6216d8a4f11222248461cb8217182e3454c86d293b026b8591cb2a16722c90590871e13691cd2335867210c5⟩,
⟨2156,0x6c8b58e2210a084001f00e505e02ec1700b204a02000f20710350158082037,23,0x4ee06f78f47124c2a646020d6113002540b8c8d3d2c0e33f4b0c972b2b405678ad217182e34369447c8d25⟩,
⟨2262,0x3645ac70ff07b83c010007f83c01cc0d806b835017c0b70570280122060,7,0x4c5c9e890fc26fe52e846b0cd6⟩,
⟨2315,0x3591a9b07f03841be0d704001c40d0067026810406e030,13,0x9282c3237bcafc15fe10742e005e78bbf28fe3258b8d1715⟩,
⟨3787,0x49421d0f003841bc0d806b83041640b104c82440c0037,22,0x79d91440a48256c84b8ccb230e43147349354155c2990771936919b63808b8097022e081ca44111672⟩,
⟨2315,0x3591a9b07f03841be0d704001e40e2067026810406e030,2,0x4858d30⟩,
⟨2056,0x3e01b40c1058826412208003c81c406e028,78,0x5e88a0c1be02564b8c961a1ac233f8687890b177e51fc64b0ecb11ac2de885d85b6189821b0692860129f617c47a80eb1188452785398808111c461c87697182a64369439793b026a82ab85320cb726b81d9cb2396542ce45b38b7916422c9e590cb5f16441c784da466d87452e265c58b8e10e321ce39a466b0ce402a45c54b88874c21be3808b8097022e081ca441110c5⟩,
⟨2156,0x6d3843a1e00bf03601ae0c1058826412208003f81c406e028,33,0x928192c34a87658f50230e3808b8097022e081ca44111718155c299066b17152e221d309ae136919b633903a290e321ce437c3b397132e2c5c700a91672⟩,
⟨2315,0x3e01c20d806a830416e0b104c824406e028,17,0x8ac2248431439493b00ece4d505570a640e8a5c4cb8b171c02a4438c87390df⟩,
⟨2056,0x1f00da06082c413209104001c406e028,54,0x6f8086c2c3e3584b958d941b862020b8c15321b4a1cbc46b0f502ce4461c9ae0767293c242cb5f16442de45b38b210e3c1cd2335870117012e045c10394882226d2336c65b8ce4155c29909aa07452e265c58b8e10e302a45c54b88874c21be439c87690c5⟩,
⟨2056,0xf806d030416209904881c406e028,46,0x6f80f181538202046b0f50293c242cb5f16f22d9c59c8b22164226b838f09b48cdb196e33586721187218a43b47348e022e025c08b82072910445c54b88874c0ece4d505570a640e8a5c4cb8b171c02a4438c87390df⟩,
⟨2156,0x3757b22d6389283fc1ee0f006d82000f006c035c17c0bb05c02b8140096048821c102079,10,0x46b0ee026b837c09b48a901540372c53214a9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2262,0xd916b1f3a010007f83c01b00d705f02ec1700b70570280132091043810406e030,30,0x9ea13b8262e3268a4005f12292420079d8e920a4823589bf8ee026b85c60a9914a92c86591cb2a16722d9c5bc8b2116be2c883e487720e69⟩,
⟨2315,0xd90e7401fe0fb07903c01b00be05d8264122087030810406e030,5,0x5f119343a609dc11d0⟩,
⟨3955,0x21d07803bc1cc0c605b02b8150096048822010e006,6,0xd78e8c262e4a44b3016ce⟩,
⟨2262,0x1b22d63e74049410007f83c01b00d705f02ec1700ae054028013209104380dc060006,19,0x544c7b9942927a64f4848594ba29de336c9b488d62e3054c853216f22c843e487720e69⟩,
⟨4785,0xda76a734da1990bc039c1bc0d806b825811008704001e40ec038,16,0x161a2d1c73289a02a2234888a48d141eba5414b8c17152e22591cb491645⟩,
⟨4836,0x1b22d4d87802fc10006f03601620a0048823c10e08003f81d80ce03e,8,0x199633584ff8bbf1d18425cb8a971c⟩,
⟨4837,0x43a0fe07c03dc1cc0d7047022010e037,3,0x256c9b396da⟩,
⟨4785,0x3e01bc0d806b830416209904881c006e028,71,0x28305e80612177e2ca84988f5b161a451079192e50be242049720d2a256223e46ac0d981b4a582cb0f972b2ca821b0b5f16442de45b38b3916421f2439a47720d4e0e5e25646c297182a6424306f808d6155c4d503b3801a00303808b8097022e08208839490c5230e22386c210ed2e2a5c443a60a640e8a5c4cb8b171c02a4438c87390df⟩,
⟨4836,0x3645a6d0cc85f82f00df06c035c12c091044021c10007f03c81bc0ce03e,14,0x5978cd6161a51fc7100bbf17a0280ca9917152e225c58b8e0c96⟩,
⟨2156,0x1f00d806b830416209904881c006e028,68,0x161a39945a38d49134034886928d0f25c8283064b12b1121837c04ac88d610d85af8b4916f22d9c59c8b2216452c843e484471187218a006800c0e690ece4d5055708f914c81d1487190e71b0a3538b8c0d581b303694a99072f2e265c58b8e01522c16587cb958d8421da5c54b88874c21be3b9070117012e045c103948822⟩,
⟨2156,0xf806d035c1820b104c824406e028,30,0x4988dca16124674631086c14c81d1487190e71a9c5c606ac0d981b4a54c839797132e2c5c700a9160b2e56361040410ed2e2a5c443a610df⟩,
⟨4785,0xda76c8b4da17807c03c01b40d904c81e4082037,8,0x1262372858491a118c45c60b8a9711⟩,
⟨4836,0xda76c842f008003c8184092037,2,0x5978931⟩,
⟨4837,0x3757b7dd6383f81f00f204001e40d005902080dc060020,9,0x636121826806f8095911f25690b05972b⟩,
⟨4841,0x7f02000fd07d03841aa0bc,3,0x4f14a5714b3⟩,
⟨4837,0xf806d0304162099048820006e028,65,0x121d1b6e17c44d08c9a25d2242c9728695123a35241e10b0d25c853bc66d936914e622382170e022e025c08b82072927601d9c9aa0aae11f23614b7896f71fe44ac4b05972b1b0835606cc0da52a64353840417180e5e29903a297132e2c5c7087190e721da461c892149e10d85c54b88874c21be054841110c5⟩,
⟨2056,0x7c03681820b104c824406e028,39,0x22b09b48dca1b964b949589124293c21b0b05972b1ab035386c20808218a43b439497181b303694a9917152e221d3039793b00ece4d505570a640e8a5c4cb8b171c02a4438c87390df⟩,
⟨2156,0x4001fe0fd07d03c817c0bc05c02dc1640a004c8250110087,9,0x14fb1dc03d1cb3916472c8659087170ee3⟩,
⟨4785,0x375624a08003c81e00e106d82f81780bb05c02b8140099048821c102079,29,0x10fc262e33309e90ee02d805bc8b6716772de05bb0b7893c5226021b0a6914d4276c4d707718deb1be04da454f8a901540372c7348a64⟩,
⟨4837,0x358e24a08003e01e40f006d82f81780bb05c02b8140099048821c10206a,33,0x10fc262e33309e90ee02d805bc8b6716772de05bb0b7893c5226021b09ae0ee329a84da4a6913b51be0336c54e8a9c19c835389588f181b9439a4b8c0a64⟩,
⟨4918,0x3757b21ce8099c1f00f2078036c17c0bc05d828013209104382000e406a02080dc03c006,33,0xd0f1ac224286928d941a9c53e04a30a58121831886f596dc2ce837c074c13b51bbe595cb2b11381d10472453a05ea0be239a4b05961f2e563b8c9ae1369⟩,
⟨4918,0x1babd90e7404ce0f807903c01b60c105f02ec13209104382000e406a02080dc060006,20,0x220c593ca6996431f18470c71a11220b6c313099b135c1dc64da486297041cd24ec0ad2172b⟩,
⟨4924,0xdd583ec1b60bb04001e40b0037,3,0x25209db13b5⟩,
⟨5287,0xdd5edf769daf6d6383f81f00f206b03501000790308160082037,15,0x280c6878c3a1a4430284cc8913121825646f8171811f2582cb0f972b⟩,
⟨5933,0x5e026c0b604001e40d206702c00f8070037,5,0x6d611521bf44c60950⟩,
⟨2440,0x6dfb64217808003fc1f40f807803a01c20de06c032417c091044021c10007003501980b0038,11,0x5bc89e9968f1b6e3e144c40f5a1a4a34a86878d58⟩,
⟨2440,0xdd5ec8b4db9d012504001f00f006d830417c0bb04c824410e08003500dc060006,41,0xe98239217c4300972d13105350a53933c232e35245868985126231286ac0d4e1b0a3390a778cdb12e64cd8b0595972e5639a4b8c171f2e2c5c706cc0da52a645c54b8888f914c852b463c14b9⟩,
⟨5287,0x1bd6dd4e7401b60be05e02ec16e091043810407e037,5,0x13b614e837bc300890c⟩,
⟨5934,0x67402800fa06d830417c0bb05b8264122087040010406e030,9,0x5b618983e3053a17041cd24ec0771935c⟩,
⟨2541,0x3753b4ed90e7404ce17906d830417c0bb04c824410e080038810406e030,20,0x1a1e24284f689f41bde37a89db13b51bbe5cb8a5395a32c265864b0516062c0a582c9d81369⟩,
⟨2056,0x3e01820b104c824406e028,54,0xb608cc81d2c43d45868c621264247c4f6936919b633586b08ce42e3234f46e18d8413104b9463c0808111c461c86290ed1c04006800c17012e045c1039488222e305c68a9917152e221d3039793b00ece4d505570a640e8a5c4cb8b171c02a4438c87390df⟩,
⟨2440,0x3645ac708003e41b60be05e02ec1640a004c8258110060,11,0x46b4a698cbf195a5af89aa96442c843e488d38cd6⟩,
⟨5935,0x1bab07d836c17606102080dc060020,6,0x4860df00c584ed89da88f9⟩,
⟨5936,0x3645a9bce8099c2000f9078036c1820be05d826412208702080dc060005,37,0x11d32de446c8b7616f127d851c89c58b7a1be0043c54905b619345cb87c60a742e5e5690ab8172b0d38361067d0ce413104d707719369218a5c1073497182e3854c8b8a93b0⟩,
⟨5937,0xd90e7402000fa07c83c81e00e106d82f81780a004c8258122087030810406e030,12,0x278a5348a9e0c9a0bd05bb4b2a16432c843e4873491a7⟩,
⟨5937,0xd646a6f3a010007d03e41e40f0070836c1820be05d826412208a030810406e030,34,0x87d0b7a2478043c9aa85b622545b007fa8ff22de05bb0b7893ec29a432682f88ee22e62461c86280181c045c04b8117042e304ec08d395702e5636106721715⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5937,0xd916a6f3a024a08003e41e00db06082f8176099048822806e030,20,0xbe2326874c13b523a05cc48d394ef19b65cc000c0e022e025c08b8217182e3854c8b8a8a64⟩,
⟨5938,0x3757b21ce809283f41f807d83e41e40f007083681b00c105f02ec132091043818406e030,16,0x141c36dc309890c1524462c2f88df01baa3a604858dde23a02990b0f972b⟩,
⟨5939,0x3f81ec08003f41f40f907803a41780ac,5,0x12fa2a0c4f209e2953c⟩,
⟨5940,0x6b235379d012506781f80f207803601820be05d826412208703080dc060005,23,0x10e82e280d10b6c16606428bf21d303b884fa05f11bd6326886297041cd25c6053215702e5636106721715⟩,
⟨2315,0x1ac8d4de7404941fc0fc07b033c10007c83c81e00e906c030417c0bb056026412208703080dc060005,22,0x507061312182a482f88df01d30242c6ef11d01b6e5ccc9f517342c3e5cac6c20ce42e305c549d80a64⟩,
⟨2056,0x1820b104c824406e028,56,0x22485278884918524fc5430a7d8ffb26b83b8c9b48cdb12164e5cb7216ed2d9259c8b2a16472c8c590cb2111a51c825cc4404088e230e431487680181cd23808b8097022e081ca441115322e2a5c443a613b00ece4d505570a640e8a5c4cb8b171c02a4438c87390df⟩,
⟨5940,0x3645ac70cc84001f20f707283841b40bc05c02dc164099,10,0x8921109293c49f8a86137e272854c88d09643⟩,
⟨5941,0x1e80e403e01e00e907303941c20d806302a0122088,4,0x1f7a43d4a0a12a7⟩,
⟨5940,0x6c8b4db97612504001e00da05f02f01700b705902a014009904882280d4036,44,0x188a2cbc5a38b0d07845cd46e58d4e2e6853ec79d8f391b6e237446916c52d2459c8b2396452c84468471e042e1cd25c60b8b171c29de3b8c70117011ab036606d295322c165cac6c20ce419b623c0b8a9711⟩,
⟨2887,0x6c8b4da24a08003e01e00e106d830417c0bb05b82b8132091045021c0d4061,35,0x3b7c7c28e9d2c845a507850e96232e2c345a38d49133c26949728d4e230e431473497182e2c5c709d80a641dc635606cc0da52a64582cb958d8419c85c54b888c78⟩,
⟨338,0xc10588264122028,80,0x17742d745df810f13fe2a482db0d2a1e763a406db8609263437c08ba0ffb11ba23482f50f052dc8593c9aa96ce2d4259c8b2a16472c8c590cb210f92234e2d1cb9a161f2ae05cac6ac0d8419c84d7077194ef19b61c5c4780808155c4d5053213b00e5e1d143b397131b305c586d295322e380548b8c17152e221d308c390c521da439c87190df003039a470117012e045c103948822⟩,
⟨2056,0xa001fc0c204101e00e006001f,4,0xc4e182454905f4⟩,
⟨2887,0x37579d011806642000f0070836c1b00be05e02c815c0ac050026412208a0308104070030,30,0x87e123c262e47648e913d223584ed86f808080b9616d82f891741e4e593c9aa900b2ca8590cb210e022e025c08b8215a42e565b04b6996f7⟩,
⟨5937,0x3757b2212508c01f20e106d83601820b20588264122061,37,0x173121d823bc5868b0f0268514c6a48ee31e263e485a396e5111c431487690e721c600607348e022e025c08b82072910444d505570aad0eee29900a914d62e2c5c70ac5172b⟩,
⟨5937,0x1babd9109281f20e106d83601820b20588264122061,58,0x3d48374048a31301a4007e00ae321864102f0087416608d913b61be020202db85cb0be23b8c25f05b608e238d87c910101fea3fc8b239731111c461c86290e721c639a4701012200305c04b8117040e5220885570aad0eee29900a917102e265c58b8e15702aee5628ad2172b⟩,
⟨5940,0x6c8b58e26612503e41b60d806082c4132091,47,0x23bc4858b0d161e04d09ae0d49201659509cd96422de25b94b668ed41f123fc89b1112a2e625628b958d8419c853bc66d888e230e431487690e721c600607348e022e025c08b820729104405489aa0aae14c85358b8b171c⟩,
⟨2440,0x3645ac712503e41b60d806082c4132091,43,0x24a864d13982a182620a7d935c1ff617a8b7216ed2d92402cb3916542c8e5918b2196421f243b8c9b488f02e685c604471187218a43b487390e31cd23808b8097022e081ca44111354155c2ab453214d6⟩,
⟨108,0xd4d66884ce24a08003e41e00db06c030417c0bc05d82a013209104380c0052005,43,0x534c8d68cad197e33e80360e95161e16d8a298d4922e449f89cc150c29f63fec7590f052d7c5b90b2793552ce45950b2396442c8c590cb210f9226b83b8c9b488f0230e431417217012e0439a453214d6⟩,
⟨4466,0x3753b20d4d09984601b608003e41e40e106c02f81760b805b82801320870308104078030014807c014005,21,0xdef10105628024028a0d542c3c6a4938e27301c0ca7d88cf1ff63c14771897302441ddcb8896e5⟩,
⟨5940,0xd906a6849423007c83a41c20db03080dc0600290100074014005,18,0x13f8bf02b6601acac4158516523a541450b0f28a635243bb8a6418f053586b91711⟩,
⟨4466,0x1ba9da66c835359d0133092846019908003e41b60d805f02f01760b8059028013208804380c0052005,36,0x1bde2020ac500481d2a0a283c38b0f27383958b9a08ef22e4172c2fa05b60be245d0793964f26aa59c8b2a16432c840b90b8097022e081ddc53214d62e22336ca7796e5⟩,
⟨4466,0xdd4ed33641a9ace8099849423008003e41b60d805f02f01760b8059028013208804380c0052005,21,0x17340b6e23bc2f885b61dc63c4c71b04d81f2445c8b72854905c85c04b81170414c85c4466d94ef⟩,
⟨5942,0xda66c8353424a07c83a41c206102d00dc0600290100074014005,16,0x4fe2fc0ad9806b2b1056145948e9505142c3ca2c0d490eee29906b91711⟩,
⟨4466,0x364424a07c836c1b00c105902c4132091,62,0x13f8bf02b6601acac4158516523a541450787161e3e1478a173611de16dc2f88ee91dc616d871b0f921fea591c8b90d571aac3554b989187218a0b90734877718f05358a7797281ab4339066d806c21d82ab45570a6426a8054870100182e025c0841117040e52437c4470d722e225c544c410ed⟩,
⟨108,0x1b2212503e41b60d806082c4132091,47,0x3268b9a05f412544e6c2db05f12de25b94b66916d1d3023bc7f80ff2239a4d709b1112a22e453bc66d806c21d85c44b8a8988111c461c86290ed21c6437c17200181c045c04b8117040e5220880a91354155c2ab453214d6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨108,0x12503e41b60d806082c4132091,28,0x201659089ae0f8926d244a866d890519c83618036088e230e431487690e721c639a470117012e045c10394882226a82ab85568a64⟩,
⟨2309,0x34da0f007003200c004101b80c005200a,11,0x56284c9972b1b0c5c9066b1715161a5c44b8b0cd7⟩,
⟨2346,0xd91ebdb4d80f006d832008203a01b80c0052005,22,0x18687b000ae1b94129012b1a061e546cf1715161e1ab009d958a2e563618b9201220eee52b4a5c8d72⟩,
⟨2440,0x6d3b643ac60a403e417c0b805b82c812c091044021c0d006602c0124010005,14,0x74601b22cea2f04578113b04ee09d879c938802d834a8687801a⟩,
⟨3226,0x19d00fe050025210007e83e41e00e5070036c1820be05e02ec16e0a804c824410e06002080dc060020,11,0x4dd031f96f713ea46c8b9711d127d64ed4a6b135c⟩,
⟨4466,0xfa071033810407c0300148090040008,3,0x90454d89f4⟩,
⟨1599,0xce8050025210007c83c01ca0e006d830417c0bc05d82dc150099048821c0e2067030010406e0300148090040008,17,0x13790c7e4d54b7909f52dd85cb864d13b51bd445c8a6b135c294e5628b908cda⟩,
⟨1599,0x6b1b3a024a0bf05002000f907803801b60c105f02f01760a804c824410e07203881a80c005802480c0052005,36,0x121437bc6ef13b62e5c19f431f8d141a2e26206b08d972b66529cb9595882b14264c3c111871cd2048853214d611e03b8cb908cda26b84da4a77828a05c85c04b811704⟩,
⟨1599,0x12503e41b60c10588264122060,46,0x74a958a0f0c5cac6ac0d550c7e586cad0026805142c3c6cc17301942335849509dd21d835c84828cda19b2223887690df05c8006070117012e045c10394882202a44d505570aad14c85358631119811e053bc8d3806c⟩,
⟨2309,0xd90e9b33440f006d830417c0bb05b826412c088030812408203701800a4040005,24,0x1b30114c6ac00d10f0c16d84fa81341f180900ac5172f2e563554091077729ac33909ae0d7205140b90b809702⟩,
⟨2314,0x1bd7d3609281f20f2078030417c0b805b82c812c070030812406e0300148080010005,24,0x2cee5b9489d8620271654f06f8062c1aac355c38187871a922a4850b09f5048a04d0120158a02441ddc5320d72⟩,
⟨2346,0x37adba908003e41b60cf066830417c0bb05b82040c2041,10,0xb7693ec2de651c89b893b61bd437bc5488a92⟩,
⟨1927,0x19d013389282000f9078036c1900c105f02f0176099048821c0c205801800a4040005,47,0x37a89da89f42e5c189c4950b7c17822c4c58a827f2b665620ac28e950f0e355c6ab14a72e5624280241718120a5ca06ad028a1ae42c3cb88973026b8461c17217012e045c10734877714c831e0a6b08f01dc64da46c30ce4⟩,
⟨108,0x9281f20db06082c4132091,58,0x6a4862002682020ad2158a0b965cac2db11301b0817a874d0f872e2a5954b701642161a5c44806100b21d81e1cb8b171c1b0c1a70672063f1dc64da447814ef2330469c631006c111c461c86290ed21ce438c00c0e691c045c04b8117040e5220889aa0aae155a1ddc5320152⟩,
⟨1599,0x9401e409204101800a404800a,2,0x12a028a⟩,
⟨1927,0x1a6e05d02b815806b,6,0x3f687c6137a20103ee09d3⟩,
⟨2309,0x348024a0cc032415c0ac050026410e036,4,0x1e1453bc47388f0⟩,
⟨2314,0x6f5f69db21d3709281920c105d02b81580a004c822810e07903400e8060029013809002800a,21,0x9a01b961bd49b4844c08881f4869102ca1a1e1b943570905137a1ddc532164220165628b058787⟩,
⟨2346,0x6f5f69db2103c80ec07003701800a4048014,5,0xd221a1e1138357158a⟩,
⟨2314,0x34da24a07c03c81e00c105d02b81580a004c822810e07001800a4014005,32,0x1e1453bc47308f01254242802d825202563bf06aa0787161a18fcb89958a2e2c3708b958da52e3836146c20d8602441ddc532164220165c60b8a9711⟩,
⟨2346,0x358e0f8078038013206a0300160082037,3,0x250c66b0dca⟩,
⟨2440,0x6c8f58e1b607c03c81e00be05c02dc16409604381a80d005802080dc060029,3,0x3b0c6e20943⟩,
⟨2346,0x1a6d12506d81f00f2078036417c0b8059026410e07203501800600290100074014005,21,0xf182e5601acac50f44161a5c58b8e0988232e24a877e077714c85c54b8888f01dc64da466d8c62⟩,
⟨2225,0x9281b60c105d02c4132091,54,0xb8e08b12e2c3354b898787125411482db85cb0b6c44a82388f920bd43a687170ee326d223c066d8ce412145c54b3996552c845c44806100b21d822388c390c521da439c87182e41cd2380809100182e025c08b82072910444d50557077714c80548a6b006c⟩,
⟨2314,0x6c8b58e0f8078036415009903881ac08203701800a4014005,13,0x172b1e3056280a30993161a465c66b0ce41ae45c4cb8b171c⟩,
⟨2346,0x1ac712504001f00f006d82f81780bb05c02b8140099048821c102070,8,0x256237285320d841b843614b8c14d6⟩,
⟨2440,0xd63e74049410007c03c01b60c105f02f01760b7057026412208703801ac06e030,14,0xb97092a276a2a58ad20dc22e5636146c21187218a2990a6b1718⟩,
⟨2314,0x6c8b58e10007c03c01b60be05e02ec1640a8050026412c08803881ac08203701800a4014005,12,0x235a534c65f8cad2d7c4d54b2216421f2433584850ce4⟩,
⟨2314,0x358f9d012504001f00f006d830417c0bc05d82dc15c0a804c824410e06b01b80c0052005,21,0x8422bfc2a683d1172b1b885c90485098826b83b8c86282e42e025c08b820e6914c8358c6b20d74⟩,
⟨2314,0xd63e74049410007c03c01b60c105f02f01760ae054026412208a03580dc060029,40,0x278a5bb47fc16bd2d8248f087a9197161a5350a6913b50c7e24ac54b158a2e2c3708b95971c1b0a36106c30ce429de336c9b4890a1ae443141720e0202440060b8097022e082990a6b1718⟩,
⟨2440,0x1b22d63e7404940f8078036c1820be05d826412208704001c00d406801c00dc060006,13,0x99e19b6582c99b172b1a9c35506c20a6418f05358b8c0da5⟩,
⟨2440,0x1b22d63e74049410007c03c01b60c105f02ec13209104382000d403701800a4048006,29,0xcad29a65354b970c622b4024f435809ed1ac25c646e18ee3266c4da466b0cdb19c8262077e0da5218a39a43bb8a6418f05358b8c171a⟩,
⟨2314,0x6b1f3a024a08003e01e00db06082f81780bb05702a013209104500dc060029,26,0x99b099f19b6582c3ce8ce42e5637106c3172413104b944851718230e4314701001a02440060b8097022e081ddc53214d6⟩,
⟨2440,0x6c8c4940f8078030413206a01b80c0052005,15,0x4f4681899f19b61d68b058a9a0f3a3390b958dc41b0c5c903bb8a64⟩,
⟨2541,0x1ac613385f81bc0ca064825812208804382000fe07a03880f804e006,12,0x2d4606c45de90f41eac3a305e08bd11afe284c3810703⟩,
⟨2541,0xdd5eb1b3a024a08003e01e00db06082f8176099048821c10007101b80c0052005,39,0x32b48cb8cda266c114c02d824513da24304fa0df01bd63778a3113b6276a534ca6a972e218a006873481220eee53586b917111dc64da466d8ce42b48587c587813b2b145cac5321715⟩,
⟨2541,0xdd5eb1b3a024a08003e01e00db06082f81780bb04c824410e07101b80c0052005,38,0xb7611ad278a166064702f005f20cd02db113008e23e3043613b51be037ac54e0a9b13ea19f44f6958a2ae05cac8c390c52e0839a453214d613ba5c44b8a8ee326b84da466d8ce4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3226,0x37afbaad4d04001b60b7050026412208703881a008203a01b80c0052005,25,0x16be2c88332087a91971e14325c229830d0fa41ec002d80570dca2c3c129012b0d5804ecac501220eee35c8b888ce4⟩,
⟨3779,0x1e008003841b60d80648280122060,2,0x66410f5⟩,
⟨4466,0x6ea82000db06c032417c0b805b82c814c0a004c824411408703901a80cc060,19,0x54447318d2a1a4a336864b8ec30a4859c8b6096421d2c3e4873494ad1dc635846cb94d6⟩,
⟨199,0x1baa13384a02000f806d832417c0b80590280132091045021c0e406a03401980c003c01c00c0052005,15,0x31c6e18cda232e31888b90d611b2e53589b487030256016c1290122⟩,
⟨199,0x3755a9a13384a02000f806d82f81700b2050026412208a04381c408203a01b80c0052005,24,0x133e2a68b030dc3088e36a46cd00c70fa41ec002d86e50dee2c3c129012b0d5804ec091077719c81e586b91711⟩,
⟨4466,0x1bd6dd56c873a01780a003e01b60c105f02ec16e099048821c0e206802080e006e030,11,0x26804ab8db01bde37a89db13b52e5c2a686e19721⟩,
⟨3779,0x2000e106d832416e0a004c824410e060,5,0x16be2c883b0c8cb8f0a⟩,
⟨4785,0x100070836c1b00be05e02ec1640a004c8258110060,9,0x11ad29a632fc65696be26aa5910b210f92⟩,
⟨199,0x358d9d012504001f00f006d830417c0bc05d826412208a03880dc060029,71,0x5ac5af020605f22a6c4fa867d068a16d82388da11ed03a6871716532cb258f0b2396c119985204746147117822df058b0b1417f60a04958828a161e36a47618cda22e45820ad015b32ad65758ac395862b105614ac200c719341e584f6935c1dc64da466d8ce4230e431417200181cd23808b8097022e081ddc5320c7813ba35c8b889715⟩,
⟨518,0xdeb6ea73a01e10a004001c20db06082f81780bb05b826412208703c810406e030,20,0x278a53489db0dea1bde2a7c55011301b4238b8b7696532cb2591cb5e96c1218a39a4771935c⟩,
⟨2541,0x37adba9ce805001c20df06d830417c0bb05b826412208703c810406e030,5,0xaa02e5c37bca6a94d4⟩,
⟨518,0x36f7b20d6367402000f8078036c1820be05e02ec16e099048821c0c004101b80c0052005,37,0x16a16f80984a388ccc13da08185fd82811b8a56ccb9595882b0a5610ac5004802680a283c20b0f25623b0c66d10c505c85c04b8117041cd2048863c17112e2a5ca0771935c⟩,
⟨609,0x34d99d012503741b60c105f02ec16e099048821c10003701800a4040005,23,0xbe4ab583342b3e01acb9702e42e025c083bb89dd1ae432382e58a6401a216d87c614d326b83b8c7349704⟩,
⟨609,0x6def4d99d012503e01ba0db06082f81760b704c824410e06101b80c0052005,23,0xcd017c958a2ae05cac6e28a9004c203442e585b61f18534c64717041cd229904ee8ee326b81a7067d0973⟩,
⟨641,0x1babd36674049412808003701b60c105f02f01760b704c824410e06101b80c0052005,32,0x2de24f148d911300b3021b01780df00668034454905b60bf45cb87c60a742b4855c0b97972b230e4314b820e6914c853584ee8ee326b81a7067d0973⟩,
⟨609,0x34d99d012504a02000f8078036c1820be05e02ec16e099048821c0e006101b80c0052005,28,0x88e1f48b0307b01d02016c37286f70e04348813486d40f2034443570d571b8a355814081220eee2990a6b09dd12e609846ad0d72⟩,
⟨518,0x1b20d63674049410007c03c01b60c105f02f01760b704c824410e07001b80c0052005,24,0x1bd427d09da86272e5c2a406e295a0294e5cacac3158a04c21a7067d020612e61ddc53217281ab435c8b889715⟩,
⟨641,0x3753a6ccd104a41b60c105d82d813208802080f406e029,19,0x120c25f06e51f16470c3d80dea0b6c27c83e909f40b96229c3bb89dd26d25628ac89584⟩,
⟨2541,0x67404cc0fd06d82ec1320880438184082021,8,0x1f16472477105b60be217142fa1704⟩,
⟨2541,0x19d013309282520fd06d82ec13208804382000d403c01c00dc060005,17,0xee20be23e2c8e186010b6c189c03589ed05c85c04b81170414c8336cad01586⟩,
⟨2676,0xdd4e740494129070836c1820be05e02ec14009904382000d403f01c00dc060005,20,0x2c9e59548ba113523923b88a6a05b60be237bc0358601121819c017217012e045c10532158a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<93 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0x102020003f807e00fa01f003d807a00f201e003b807500e601c8038807000de01b80368d8300d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x182030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02100418082 else (if page<4 then 0x2060408080810001fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c6018a031006180c2 else 0x282050009f813e027a04f009d813a027204e009b8136026a04d00998132040c26201308131026004bc097012d025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010c021604280848108020e04180828104))) else (if page<8 then (if page<6 then 0x2fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc31dc0ae815c02b605680ac815802ae05580aa815402a605440a8014f029c05340a6014b029405240a40147028c242c53a09ed028a05100a18142 else (if page<7 then 0x37606e80dc81b8151e06dc7b98a58036c06d40da01b3036406c40d801af035c06b40d601ab035423580d481a8034e06980d281a4034606880d0819f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f else 0x3f407e40fc01f703ec07d44d981f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc)) else (if page<9 then 0x47608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e081410202030404080410001ff03fc07f40fe01fb else (if page<10 then 0x4f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130025f04bc097412e025b04b4096412c025704ac095412a0d5b04a609481288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c else 0x57a0af015d82ba05720ae015b82b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c141028004fe09f813e827c)))) else (if page<17 then (if page<14 then (if page<12 then 0x5ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b647db82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1871082c511f60b101618f441d2a0b084c982c10c7e0b0015f82be else (if page<13 then 0x66a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe151a0bf417e02fb05f40be417c02f7 else 0x6ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336)) else (if page<15 then 0x7680ecc1d903b107600ebc1d703ad07580eac1d503a9115c0ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c7838e071a0e301c5838a07120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb8376 else (if page<16 then 0x7ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83b907700edc1db03b5 else 0x86e10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041f083c107420e041b0834106420c0417082c105420a041308241044208040f081c1034206040b081410242040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f7))) else (if page<20 then (if page<18 then 0x8ee11d823a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc128822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438 else (if page<19 then 0x97012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c8478 else 0x9f413e027b84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409ea134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9)) else (if page<21 then 0xa7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a148c29105210a40147c28f051d0a38146c28d05180a2e145828a85140a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb else (if page<22 then 0xafa5cb02be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8a15102a185420a82150029f853e else 0xb7a16f02dd85ba0b7231302dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xbf817ec40405fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be else 0xc7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189838b06250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd) else (if page<26 then 0xb4219f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc619883d386610cc03aa432f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510c9e1938326864c0c96192832406470c8c191432206430c841904320063e else (if page<27 then 0xd7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a34346068b0d141a2434406870d0c1a1434206830d041a04340067f else 0xdfc1bf437e06fb0df41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf))) else (if page<31 then (if page<29 then 0xece1cfc0a9073e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e501c9c39307250e481c8c39107210e401c7c38f0f790e3a1c7038d871a0e321c6038b87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838207030e041c0438006ff else (if page<30 then 0xef41de43bc07770eec1dd43ba07730ee41dc43b802810ede1db83b6876c0ed61da83b487680ecc1d943b187610ec01d7c3af075d0eb822343ad890a018e21bc3ad07590eb01d5c76c875621a41d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a210c40e861d083a08740 else 0xf721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07991df81e603cb87960f2a1e503c987920f221e403c7894c0f1c1e343c6078b0f141e243c407860f0a1e103c187820f021e003bf877e0efa197c3be077b)) else (if page<32 then 0xff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba else (if page<33 then 0x106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310422080434881f103c207440e081b103420645a38818102e205840a881410262048408881014aa203cb99080e101a2030405880a1012201c42e8806100a20104018802100220003ff87fe0ffa1ff03fd87fa else 0x10f821ec43d087910ee21d843a887410e621c8438887000e803fc436886b00ec21a8432886410c62188430886010be217842e085a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a21104218842108228c4420083f107c20f441e083b107420e441c0837)))) else (if page<40 then (if page<37 then (if page<35 then 0x1182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116022bc45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088c1116194044508891110221c44308851108220c4410881110021fc43f087d else (if page<36 then 0x11fe23f847e88fc11f423e447c101811ee23d847a88f411e65cb447888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235446a08d311a4234446808cf119c233448288cc1196232846488c8118e23183b10519118a231046188c2 else 0x128024fc49f093d127824ec49d0939127024dc49b0935126824cc9720932126224c0497892e125a24b0539892b125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b89161228244c42d891212222440487890e121a24303b209091210241c4830904120624084808900)) else (if page<38 then 0x12f625e84bc8e8112f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b10961115825804af895e12ba25704ad895a12b225604ab895612aa25504a9886712a425444a8094f129c3b2c4a683ba129625284a48948128e4cf04a309451288250c4a10941 else (if page<39 then 0x137c26f44de09bb137426e44dc09b7136c26d44da09b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c909911320263c4c7098d1318262c4c50989130e26184c28984130626084c0898012fe25f84be897c else 0x13fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf))) else (if page<43 then (if page<41 then 0x148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428bc5170a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a00 else (if page<42 then 0x15022a0053f8a7e14fa29f053d8a7a14f229e053b8a761e8c29d45390a7110d029c05378a6e14da29b05358a6a09f20ad80d00a6914d01c545338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2295c52b0a5414a629485288a50149e29385268a4c149629285248a48148c29145220a43 else 0x15822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a3c605520dca15462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151c2a305458a8a15122a205438a86150a2a105418a82)) else (if page<44 then 0x16022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac2 else (if page<45 then 0x167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc8382863d16622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b02 else 0x17002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d185a28b4416862d085a08b40)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x17802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b81 else 0x180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc1) else (if page<49 then 0x1882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02 else (if page<50 then 0x190432046400c7f18fc31f463e0c7b18f431e463c0c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6210dc31846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346258c4a189231206238c46188a31106218c42 else 0x198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc5168cae195a32b06558caa19523b0c6540ca7194c22ac6528ca4194632886508ca0193e327864e8c9c1936326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83))) else (if page<54 then (if page<52 then 0x19fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc81bca331c6630cc51988330c6610cc1 else (if page<53 then 0x1a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d00 else 0x1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b0f0e35a86b48d681ace35986b28d641ac635886b08d601abe22b46af0d5d1ab835686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d40)) else (if page<55 then 0x1b7c36f46de0dbb0c9236e86dc8db81b6e36d86da8db41b6636c86d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236405180d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d82125436046c00d7f else (if page<56 then 0x1c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637246e40dc71b8c37146e20dc31b8437046e00dbf else 0x1c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b84360e2d1c5838ac7150e291c50389c7130e251c48388c74e8e221c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e01)))) else (if page<63 then (if page<60 then (if page<58 then 0x1cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e40 else (if page<59 then 0x1d883b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb31d643ac47580eaf1d5c3ab47560eab1d543aa07538ea61d4a3a907518ea21d423a8074f8e9e1d383a6c74d0db11d323a6074b8bf21d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e80 else 0x1e0a3c107818f021e023c0077f8efe1dfa3bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ffb1dc23b8076f8ede1dba144c76e0edb1db43b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307650ec91d903b1c7630ec5)) else (if page<61 then 0x9ec3d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e4821987918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c5c78b05241e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f06 else (if page<62 then 0x1f0e3e187c28f841f065cd47c10f811f003dfc7bf0f7d1ef83dec7bd0f781eee3dd87ba8f741ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f45 else 0x1f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f88))) else (if page<66 then (if page<64 then 0x200e4018802900420060f90801100120003ffc7ff0ffd1ff83fe87fc8ff81fee3a587fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc9 else (if page<65 then 0x208c4114822104320844104820103f207c40f481e103b207440e481c1037206c23c881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c1044406c80d1019202e405880a9014202640488089010201e4038806900c201640288049008 else 0x210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047)) else (if page<67 then 0x218e431886290c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087 else (if page<68 then 0x220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d121a0433c86710cd2198432c86510c90e5201b045890c8 else 0x2282450089f913e227a44f089d913a227244e089b9136226a44d0899913210f044c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a1113222444448880f47148e443c48a910e221a4430885910a221244208839106))))) else (if page<81 then (if page<75 then (if page<72 then (if page<70 then 0x230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a19142 else (if page<71 then 0x238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c3863c230c46148c21183 else 0x240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2)) else (if page<73 then 0x248048fc91f123d247848ec91d0eb4247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202 else (if page<74 then 0x250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241 else 0x25824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281))) else (if page<78 then (if page<76 then 0x26044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a173325e64bc897892f025de4bb897692ec25d64ba897412e725cc4b8c08692e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c2 else (if page<77 then 0x26864d089a09340267e4cf899e933b267411d499c9338266e4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c149821303 else 0x27064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a29344)) else (if page<79 then 0x27824ba49e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e8421b13a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c29384 else (if page<80 then 0x28004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c9279015189e393c6278a4f109e193c2 else 0x288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca011401)))) else (if page<87 then (if page<84 then (if page<82 then 0x290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441 else (if page<83 then 0x29825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481 else 0x2a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c2)) else (if page<85 then 0x2a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a819502 else (if page<86 then 0x2b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa19542 else 0x2b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac19582))) else (if page<90 then (if page<88 then 0x2c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c2 else (if page<89 then 0x2c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b019602 else 0x2d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b219642)) else (if page<91 then 0x2d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b419682 else (if page<92 then 0x2e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c2 else 0xb95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b819702))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 42, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5930) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5932, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank35111) j)) : ∀ i<5930, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
