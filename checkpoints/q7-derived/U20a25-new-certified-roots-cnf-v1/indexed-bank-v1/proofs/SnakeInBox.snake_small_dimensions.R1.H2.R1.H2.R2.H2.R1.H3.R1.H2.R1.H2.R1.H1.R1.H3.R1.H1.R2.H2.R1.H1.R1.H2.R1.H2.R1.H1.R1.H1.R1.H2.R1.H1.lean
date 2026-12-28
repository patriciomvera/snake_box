import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<93 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x19d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0907025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,521) else (0x202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101018733a2060210180728191c230a07070507100302a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050601061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f06033485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f13291004210702318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f090810031503050d00,500)) else (if page<3 then (0x1a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040301af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201f008070315050201c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b0220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0042510030c060133a155081311033c07022f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c05023808050300,571) else (if page<4 then (0x3384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac09760302021107032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c04140b012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233fe07020e020f380c050900,599) else (0x2d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060331b87a064017050301b7280818040201c11e020401ef010801bd2001b608120807120e090201da071f030403050202021b060401d603050210080719080301c01f0811040302850804032d050403860d01020712060711080a035a01f62f8602ca0808151a030201041e080a1739110431d902d2082f282f330704019c2f8602a2280808151a030201041e080a170f2a0707140231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d371280721172814050900,606)))) else (if page<8 then (if page<6 then (0x33f20c0702071101024809012d2d2e2d3284141101f807031e17780d022d34b2042054111f070235aa07010502041d070235a60b0107051c060233a34c030c1018060202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b337092106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070204872ee903a728084f060333c6280f0622081107022d01cb2f864e040c4e019e07070207111703030f13080a262a160303d92f8602a148061a0302011b071207162b0710042eea1c02a12c222022110107162e0401072b1001028f021d11020a0229080101805b150c03091728080130a502f16011013e060232f003e70718182024050800,658) else (if page<7 then (0x38b01070387010702ff40201008060107080002de0623100505031a0403086b1a0201a2140f17020104060504080705030a160202d21920070413060302ad0109201008061205090a03334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f00806014105015b01f72f8602ca010f18011903030a060807080a50072a140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c0501018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c0a02019f2f8502cf026227105c08015b018631ad01f0030c090810201f1701180755100102ba33bd14532450060133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a301850802200248050a00,594) else (0x1c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811060401c0300107071f0602018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d101070393402010080601070800,365))) else (if page<9 then (0x328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b0201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e050301c02011040a0504080800,625) else (if page<10 then (0x32d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30020634a9060201800621081108045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060131e628180f110304090315080b00,531) else (0x1c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a080101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d031c0207060236cc4d1f0203040d0701083802022020020204a201036201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e080a00,385))))) else (if page<17 then (if page<14 then (if page<12 then (0x1eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f06025b028d31c213040917060406180811162112100301b7091f080a0e06020187339f38018621050536ef1008070811060336ef10080711080603339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070101af30081107051a07013192740c052a11071911150a0133ef0f071208071917080230a403e1023807100f0a0800,473) else (if page<13 then (0x2010020232c401e707030e0c10070132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b41040436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c060234860191320339050333d75738051b2406035b651b1014050335ea01072d358d5b045c41060401c13b020401c020020501cf1c02181c050430a201d101f946030e090309080c0b00,462) else (0x19e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e091307011030100d0400,423))) else (if page<15 then (0x31f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200f0300,459) else (if page<16 then (0x19d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a03032eef03b3374004021030020230b801c00197030320200202200103101010030101e230fe02ca0709111f48180702380c0233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e05024001032008020201bd120e0a180503020602020401030201914d030a12020408090101bd12111f09050601018d33201807050311080030a302da40080199050132af01032eef038a20080189050131e601022f31b9018003012ec602be0a0707020f3f08022f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438100700,522) else (0x1e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d1019903032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b4006022020020233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100818110400,436)))) else (if page<20 then (if page<18 then (0x1c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070132d93303d7280b0617070236e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b05140b00,457) else (if page<19 then (0x1030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207160a00,434) else (0x348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c017092205790801308a01c02018031606022f8501ba01b91739016f0701121b53030101b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c442030012c1a290a0133cd1051030232a7383128040130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf290711116007012001020801020240170300,485))) else (if page<21 then (0x2d34ce020334817a20030233c60e3248081806022f33f10273040332f94d450303180802020233cf019e030332d451020434c6126e030333e7671f030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a030320010308010334ef010434c20601800110050230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108023298710b05205717070132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f030320200202201808190400,428) else (if page<22 then (0x1509071902050e0b0609010180601f060338060230fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405040190600,416) else (0x6003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e10050131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a2020061b0700,460)))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then (0x1091b1d030913070132ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010202aa350201092b060301c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a021d0900,487) else (0x35f7630c10061d030a11090132e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f040432ee1031601f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da221d0309131f0700,521)) else (if page<26 then (0x328804084f040232b80908460402404002022f850104432eac03ea03032eef03905a030330a3039a0848040331d9023b03033288010502043703032eef03bb020432880c2f0303202020030134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800103400818030134b1370203018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f4011072039090132e95f210f52022507025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f05050706020180601f0309053007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac0180470830050232f003a740030421172108010180400b34031e060135ec10102638051c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a070233b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517201200,512) else (if page<27 then (0x36da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020534a9087811040501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b060132b801037131b102032eef039023086f05016a010132b80103432eac03b303032eef039023370402712dfe03bb03032eef03902b0303328a082f030231e40718050c2d060231f0054a0a264006010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103432ead01b201f807380603200802020206020204043803010180010320100202020e0202040c0202080830030101b5432eac6b01e30c280188080231d702f21e7a04024331d9025b04022eef01052eac02f04303032eef039023030332b206020332860104329c01052eac03ad020457050232b20e0203328a01042eef03b3084f20210600,419) else (0x80102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045032120240800,360)))) else (if page<31 then (if page<29 then (0x33ad070920040231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a9702021040270300,463) else (if page<30 then (0x2e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f21050201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a070202bd01ca30f94e1a06051d114704060c02020e020101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432ca010432914f37030302fa2130030333de4f07090402300808030133ab0801f106081928070230a402a301af0f2119060201f72f8602ca0808151a0302010d060f080753100301f62f8602ca0808151a030201220807193a0f03029033cf06020a66100633090336d70106038d01065001a8071230050336a03707142e050333cf0602181a0601051207080a0617022710045001af1206200a0707025b339f47071c060105120711010e1132060711014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b4010532970c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff102069280500,503) else (0x329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf4020630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010102be32f408285f050235b2721d03025b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c03012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f07012d35b8020331d9018f020334a8080187030310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f290900,436))) else (if page<32 then (0x1fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a2c0500,405) else (if page<33 then (0x1f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c07070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf060a20070201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e0701019e30b208565f0625160911063f050c0e012f86028a019f08191f29070203db2fa001970199100f06031a020a04020c07080729200914021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a0802018a02d12f86500201fd0207020f070217030322080a262a140235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c2f0200,577) else (0x2023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f0802039023570302404002024a01033392023b030333983702032f8a02c93014330503019d2f8603bb1f0403019d32b81018040332a9180a1504031030020231f201d429020c0c24070234a2093769040334ac3505051748060334a240482117100601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070133c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c6010532911837300709060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100001f00f03020438060101ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e07021820300900,456))))) else (if page<40 then (if page<37 then (if page<35 then (0xe2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133c806061b211110362a090133f501fe01050c1016061c280a0101f807020401fe011110200501338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb203957c0402712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18040531da350a0e090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae1837030230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e030110043c310400,473) else (if page<36 then (0x5c33c6211f51171e070204010235a4020b0135050336d703041e1f01040701400102080102780602030135a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b0202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb38071704042ff601b201cf1b020c060432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b7064208260251360800,515) else (0x1b530bd1302ab0940291006120a0201f80711010f05025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050231d82003140a0611070503113f0c0235ad01850e2a04022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f3148040534ed3601060f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e021708023485018006731e0c14070235a3070f0918050335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2004370700,558))) else (if page<38 then (0x33ef070f10110502019d07030c12050301f807140d0f11060101ff03020c0720060233cd7c07071811080908015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308010302200202041c0202101060030131d0081709031403020506110705035a0f01348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f07012d3d01ff030601160f011808310c0232f102041e01710829080101b633c60906013069070235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f1221370800,502) else (if page<39 then (0x338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b07090133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003014040020238080201018002060301040101019d31de7a39060139070035af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f02070906022c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d06010199070f030401990707080120060201f82eeb1b02d17a0708171111380b00,491) else (0x1fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060133ac04086503091325080101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00,503)))) else (if page<43 then (if page<41 then (0x2a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f5108011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e480901061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03010110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c040301ff03060810200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe0111150219060101fe0109051012113e0800,555) else (if page<42 then (0x318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070101ff05030911050201a00f02070a16060132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc03090315050335af019704050f0c060132f301831020040233d851019304180502019e32a929061f050333cd7c07071805032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03010411100306110707021703020c080201c03f020601df20030204087007013c0e020232fd400869040101c03f030204050301fd0f3005020218070201c03f030e04032d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a18050301fd3f0502110960070101c03f060308155b070102d3328f100810050233cb01032f6f32af0303019d5a2fdd01f90859400700,526) else (0x180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040201e333cf086f040233d41064030233cf081047184006015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c120818410700,421))) else (if page<44 then (0x35b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c0202180103080804450400,357) else (if page<45 then (0x33f60f0203038c0708030333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f05022f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050200702081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e223f050132f91b2103031b10113f30480600,379) else (0x2001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d129087d06012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f06013201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d701860120490600,481))))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then (0x33cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a08030e09071101091622080202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e06013806030f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030130881d02ce1304296f070101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100103040c044d0400,433) else (0x39e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703101010030104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f801804e0300,329)) else (if page<49 then (0x6022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a3180402540500,365) else (if page<50 then (0x180010320010301f92f8503ce1c04032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e0501349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04022eac03902337040334d001045b34ce020433f6010433d47a1807015906002d2ec5018003012d5b34a22068040b12080101f807030e1005012f2ec1047c040232f3710b071d045807000180570200,380) else (0x31e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19100f08031f0612121707060402e2071812170403080a09021f050c010e0a170111070a025b319702c80e113806042faf4102281c0a01901f09030512020103010b0c0f090127160134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb025d0400,528)))) else (if page<54 then (if page<52 then (0x39b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110690501039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e0904043008020705050806052407021404060b070821070201c90711070908181840090131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b0429033d600900,402) else (if page<53 then (0x33d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f080402640500,364) else (0x2040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020333b40c0241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010108020e03010804020202020c030133cf050182030232fa2b5703020808080301100206030110040202020204690400,360))) else (if page<55 then (0x31cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c34080130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d701800301028e31c401e7180534060130fd02ca0808151d0201030a0e07080a0611100132eb0e12204908060101b732eb4049060270070001806f0200,444) else (if page<56 then (0x3a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab020101800501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab01f80d1b2040780700,459) else (0x2f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11702050102030834020401051207050c0d022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f070302ca4603071001030b0803308d02d70a201005050a01b60a20030d060502ca0a160a0709050a080302d1121e30040401e106090f0806041e08042817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f020101870a0033e6010133b8010101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e0180603033506030111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a70401860300,517))))) else (if page<63 then (if page<60 then (if page<58 then (0x1af18191004041c140c0309040f07030289083007080505070104010101cf0107019f291108071f060202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f070301c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023807110101870900,471) else (if page<59 then (0x1c001370304018801b60a310707060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04191007030f05230305190f2003041009061907090f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f030431d02817030707170703328801cf11071921060402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a040403061a141201b6080c0403050303020f05060201041b140402ca46030711030307031a1f05010805021001d010080a0706032e070a0201e0031b0102070603038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b050201af1819100f0503200b050703050307080101c020100f050501870700,518) else (0x2b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a072108020711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301b709310e180a01870700,462))) else (if page<61 then (0x110e0208071906032001c01807051406032d32fb01df0305338701d0020501c31c02050a0e0208071108070331c401b60a1f12070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f1107170118070101c020020501d7091e030401cf0a2a070707090105130a0102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405030a0e020807082107036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a201370717071201870900,478) else (if page<62 then (0x1e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c907181819071807022001d0080703010409121e170b02019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201f709190f081806020804030d0b04110f080201b728080a040302b1070831040402b8081021090e060202bd10080719072201870800,513) else (0x328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3804041807080429050434a307070a1021170704029c3f030e1005040d0307030e30080708031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f03020c01880700,556)))) else (if page<66 then (if page<64 then (0x2e3070908040202be1e02040289100807190503028918070514050301e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050302d90f1217040330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a06010804032103090f180802029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700,406) else (if page<65 then (0x2b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020002bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb3709081f018a0600,446) else (0x2af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5300c030918018c0700,392))) else (if page<67 then (0x32af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2300e010918018e0700,406) else (if page<68 then (0x1cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290070920050101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030131d802cb0711071819100f090140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101e007110f0a10050a080101c00f300302041f07023290010402d11e1a10040302ef1a070918050201fb04030d0801910600,398) else (0xb02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002b0250308043506010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c040301ed1804031904060604140a0102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c0201c03030601940700,442)))))) else (if page<81 then (if page<75 then (if page<72 then (if page<70 then (0x1010020101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a0402040e3001960b00,380) else (if page<71 then (0x1fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d01990a00,375) else (0x33e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e0403112707014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101fc03041e1f210601400102040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc0309034103090702019b0b00,410))) else (if page<73 then (0x40100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f060318060104111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e0110806050429070101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e019d0400,453) else (if page<74 then (0x5001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c01a10400,350) else (0x32ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0370303019d329007030302e30205090805015001a8070a07013707022e308d02c91f19050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01a50200,416)))) else (if page<78 then (if page<76 then (0x3919910208360502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010310010302ba010402ab09020308200202021e0202041c020201f8070315040301ff030213182006010c030507150c031808012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b007071a210e01a90700,435) else (if page<77 then (0x2060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070101ff05040118050301f00f090316021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b00900441a940202441a9302020e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920208360401ad0700,410) else (0x1f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a11070701210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e030070901b10600,407))) else (if page<79 then (0x1ff040d0b0520060101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032001ba07003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b80900060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a102101b70800,489) else (if page<80 then (0x40404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c092001bc0700,415) else (0x2ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c02021801030808020218010308040401c50400,308))))) else (if page<87 then (if page<84 then (if page<82 then (0x2001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af1107011001c90600,332) else (if page<83 then (0x5201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c01cf0400,314) else (0x2d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1001d80600,353))) else (if page<85 then (0x2020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b34bd0201e40400,315) else (if page<86 then (0x1ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d02000290010102880101028402890200,278) else (0x1cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed02a70200,278)))) else (if page<90 then (if page<88 then (0x196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a02cd0200,280) else (if page<89 then (0x19a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019902f70200,278) else (0x6701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200,247))) else (if page<91 then (0x4f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b03c10200,216) else (if page<92 then (0x2d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e90200,226) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c9020001e101012d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f70200,194)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5930 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5930, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨324,0x1a6cce809282520f8078036c1820be05e02ec16c0a004c822010e07001b80c0052005,37,0x46002e2034068889330ef21a6834b062b028a36c46f481440ee8372c6ab8dc61aac5818acf17292b0e5614ac215832b105c083be0a5e18ea5350b930d5a1ae6336ca769365⟩,
⟨325,0xce803841b60be05e02ec1400990438184082021,12,0x2c9a594c8b89133244a471c76e85b70be6171c2fb1702⟩,
⟨1908,0x1b2009403e01e004902080c0052005,2,0x99078a⟩,
⟨1930,0x1b7bd3604a01f008003901a00c205a02080f807403701800a4040005,15,0x2ff04c189381b8c5814b94959e2b38568831587d80f6c1b98093077c⟩,
⟨5930,0x1c20db06c02f01760b8050027413208a,3,0x3f9c8b8911f⟩,
⟨1930,0x69b02500f807903c010007203801840b404101f00f007403701800a4040005,14,0x68887960d5e355c6e30d562e525688315878a023a1df06ad0d73⟩,
⟨5931,0x1b7b13309281f0081010007402800c,10,0xab71729060437186418dcb19b653b42e68a5e⟩,
⟨303,0x3641ac6ce809282000f8078036c1820be05e02ec13209104500dc060029,38,0x74b11c70be618103c5172b067c03382e685b72e5446545868774028a0510a768cdb26ca04bc6d51185217a00607348e012dfe5c00b810a5e18ea53504ef0d5a0ebe35ccb879713⟩,
⟨324,0x1a6cce8099849414009404701b60c905f02f01760b8050026412208a03c80dc060029,21,0xe960be616682dd02f9067c03382db972a232a05146e594ed19b6006070096ff2e005c0852f09de⟩,
⟨301,0x33a024a08003e01e00db06082f81780bb05702a013209104500dc060029,40,0x898016c691026d0f2c343c6ac0d9a193a3298096936502882c3435782c32b445620ab717291a9c3554097875f025c35ccb8797130ec0461485e82ed1c02047400c16ff2e005c0852f14d4⟩,
⟨303,0xdd5e9033a024a08003c01b60c905f02f01640ae056028013209104500e006c030,12,0x104259148ca88cd1c025bfcb80170214bc336ca7688f0⟩,
⟨303,0x3643a40ce8092825010007c03c01b60be05e02c815c0ac050026412208a03500d8060029,27,0x31204c487a11aa85c4c586812f2c120b0c6e597291a9c3554176811d00305bfcb8017020ef8297863a94d41b0e339066d88f0⟩,
⟨303,0x1a6cce8092825010007c03c01b60be05e02ec1700ae056028013209104500d8060029,27,0x3ea079b08d02ce059008779195119a2c34b8987742e2c04bc9ac08ef1ae65c3400c0e691c025bfcb80170214bc5350a7688f0⟩,
⟨324,0x6b1c1f00f207802000e006a02d0160070029,11,0x26243cf8d541b4c361c6e18d862e2c5824b948d85⟩,
⟨303,0xce8092825010007c03c01b60be05e02ec1700ae056028013209104500d8060029,38,0x4108fee1e084d6045c0144232a2c2c62402c31b8636186c18d852e2c5c4cb87812f05da380408e80182dfe5c00b81077c14bc31d4a6a14ed2e1c5c44b8a171a1b0e339066d88f0⟩,
⟨324,0x34d824a08003e01e00db064830417c0bc05d82b8158099048822810e036,20,0x1f503b644680e212ce05a48b200fee119a43bc8ca9185217a39a4a6a14ed11e05c3476f08ef⟩,
⟨325,0x1b4c0bc02000f206802c015c092038,4,0x18763444621897d⟩,
⟨301,0x4940db06082c4132091,49,0xb2d028a30104c187ab161a05106e58d571b8c35586aa8d5a1ae65c3cb898d852c0c5ca4ac29588025e339066d88f0025a430486114d418ea22448c290bd21ce438486e90d91c025bfcb8017022186404c9a80aac15561df052f073d⟩,
⟨303,0xd7901e40b2049,3,0x303858e8b20⟩,
⟨324,0xda66bc82f008003c81a0092038,5,0xc26181c26540a2812f⟩,
⟨1887,0x1bd6dd4ed33641a6ccd109282f014808e04001e40be05e02ec1700a004c822010e08003c81a00b005602480e0010005,22,0x2db911f061c38b49da935819b602006f708ef11e009e86f48d3812a22bb46d88d11188626544be8a5e⟩,
⟨1888,0xd90674033c14007083681820b704c8254122087040010406e030,8,0xbe616e875705b7293e447c8909702⟩,
⟨1887,0x3753b4cd9069b04940f8079030416209904882000f2049,59,0x34b04a80f491b6a527c88189290ec059c0b2916412c803e289ac0ede26ca23c066d0cdb165a31803af8c3718cc05108c290bd1cd238049a80aac15561df009690e6051a1e24ac415692b0656c4ac3159e2b085818ac282c314bc047400c10130e7a0bb4b7f97002e04430c4489280⟩,
⟨600,0x34d824a07c030416209904881e40e0049,59,0x2538a52149f2d784484b2116412c8038b47c513b523424d6076f0de91bdc33689b288f015362a705460dcb0ebe355c12c0d992a6c36b06ac17282e5256201618891230a42f47348e01023a0060809935015582aac52f012d21cc0a3417696ff2e005c08861873d2e4c35686b990e7⟩,
⟨600,0x1a6c12503e01820b104c82440e0049,18,0xac407742e5235386e302581ab4224487380182dfe5c00b8110c320261cf452f0d73⟩,
⟨1887,0x6f5b753b2012503041640b104c8244102071,35,0x2538a52149f22fa37b86f48a98152e46145558a5e11e054d094016402c825910b5e16421f14468466d012d1dbc4d9466d8ce4217a39a470096ff2e005c088619013⟩,
⟨1887,0x37adb2012505f82800f806082c816209904881e00e206a,43,0x37b849314a4192634b04a70f49293e24a43b0075f1ac037246e30891230a2ab052f08f02e5254d0b2096522ce05900b5e16421f14468466d012d1dbc4d9466d8ce4217a39a470096ff2e005c088619013⟩,
⟨1887,0x6f5b64024a10285e02800f806082c816209904881c40d4068,43,0x349467e94f912a03d246da949f220624a43b00a960ebe59c0b2916452c8259007c511a119b44a00a9a0daa1122461485e8e6915582aac52f012d11e0585c76f136519b6339070096ff2e005c088619013⟩,
⟨1888,0x1bd6da76c8449417e07903841b00d406082c816209904882000e205b,31,0x37b849214a41a5425387a49497230a2ab052f012d11e05c7cb2096702c805af0b210f8a1dbc4d9466d8ce4217a39a470096ff2e005c088619013⟩,
⟨1888,0xdeb6d3b64224a0bf03e01e40e106c03041640b104c82440e205b,16,0x12c644843b010bd21864d405560aab11e04d9466d8ce4152c3710b948a5e⟩,
⟨2081,0x3e01b00d506082dc1620990488200082037,4,0x1252448485e90c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨108,0x1a9a12503e01e40c806082c4132091,76,0x2218447c9da8de90b6e37b86d8806c124825406928d2a29f23d24a4b88210ec059c0b2296412c802ff07c50b1d18c0248c6b08d991122461485e90e705da39a408e935015582aac09696171dbc3804b8f890e11e0268454b0dc40ebe4d609b28cdb19c84398b0315852b3c5610ac107881ae65ca4ac4013904b05c3c00c16ff2e005c088619013161a1df052f073d⟩,
⟨108,0xd4d09281f00c806082c4132091,77,0x8a50892123c6f48704033a19c0978913a0b7401acb2096400b6e3e2888f847a18c01b0c48d14bd295e01b04870a961b885c7c3af8d622e504d6076f16062b3c5554b94936511e05614ac215832b04562066d81390f10339012c0b0d112215288c290bd21ce437486c82ed003439a4700811d00305bfcb8017022186404c9a80aac15561df052f073d025a35cc873170f⟩,
⟨600,0x364424a08003cc1e00d806482a014009c04c824410e060,8,0x194a3e1466a15121cd23b789b28cdb⟩,
⟨1887,0x4941e80e403e01e00e607283841b00c906302a014009c04c824410e060,5,0xf7a194a39a49b28cdb⟩,
⟨1888,0x100079038819c0c005902b012007003701800a4048018,9,0x98409ac5818ae895852b0c254435687a4⟩,
⟨1888,0xb704001e40e407103501900c005902b012008203701800a4048018,8,0x184c135835815d119fa34043b0077c⟩,
⟨600,0x364424a11804001f00f006d03601a80c905f02e01640a8050027013209104382000e206a02c80c0052024,29,0xd0f1ac21ab86cb0cda0ec032743af8d2529f23d407a48c40293809602a50a5e169423c0b4916c52ce059007c50ede26ca336c6720e69⟩,
⟨1887,0x6c881f00f007002dc10007103501900c005902b012008203701800a4048018,7,0x574468084d80d5c1d8064e8cda⟩,
⟨600,0x364597612504001f00f006d03601a80c905f02f01700b205602a014009904882281000710350164060029,33,0xf7a07981d7c69294f91ea03d24620149c2214447c12c054a086e047400c0a5e169423c0b2216922d8a3fb8b3816401f143b789b28cdb19c839a470096ff⟩,
⟨1887,0x32ec23007c03c01cc0e106d03601ae0c90540244114088,10,0x7bd14f907983d40a5e84371c025bfcb4916c5⟩,
⟨2253,0x197608003e01e00e106d03601a80c906082f81760b7054026412208a,18,0x79b0fbd1f0a44e8a4b875f1c424614b200f8a1dbc39a470096ff2d0e5a487f710bd⟩,
⟨2345,0x36f612907c02000e406a032016006e029,8,0xef23718b030cfd2e525614ac11588⟩,
⟨600,0x65d849410007c03c01b40d806a03241820be05e02ec1580a804c824411408003881a8060029,41,0xc431b2c580c6b0870319fa343c09306ad12523494a7c8f4929381e686af8cd4193a336846682582ce059007f70f8a230a42f4734811d0ef8297809708f000303b7870096ff26b04d9466d8ce4⟩,
⟨600,0x32ec24a08003e01e00da06a03241820be05e02ec1580a804c824411408003881a8060029,15,0x302861b8c2118c233608cb9195231e096009708f019b6339000c16ff⟩,
⟨600,0x1a9a12503e01820b104c8244100071,25,0x118e10420960448901321ce437486c97002e04430c39e935015582aac52f012d1ae64398b87806c11e04d9466d8ce4⟩,
⟨3237,0x36440da06c8324132060,9,0xc0a186e30846308cd8232e46548c7118f⟩,
⟨1710,0x6c8b2ec10007c03c81e00da06a03241820be05d82dc15009904882280f006a03000dc060029,23,0x35846950d960d5c3d2464e8cda293823348c2811d00304d607f716702c803e286528ede217a39a470096ff⟩,
⟨600,0xd4d09281f00c10588264122071,63,0x47f474c0a9924fa49ac66d117c2808258c88581bb22421ab8b2696462ce05bbcb6e96b42d245910b2196412c802c047f70f8a194a2a5812c13581dbc04b89b288f019b633904489185217a439c86e90d9003400607348e012dfe5c00b8110c320261cf49a80aac155629780968d7321cc5c3c5a5006c⟩,
⟨3238,0x6a684940f807003601aa0c10588264122037,56,0x1bd447f454d8e981a9c355493e926b250045f0a02110b037620849ac136529da439c86e90d9003400609a80aac155629780968d7321cc5c3c0360258295e3f9cb4916b42dba5bbc7f496412c865910b3816462c803e0489091851cd23804b7f97002e04430c80990bd⟩,
⟨3459,0x6dec4cc24a0fe04001f00e106a82f0176081,10,0x9df13b51bd437bc6e30a8d151c372c52f0cdb⟩,
⟨3629,0x69b03900f807803601aa0d0064822010e07803801a008203a01b80c0052005,28,0x16f650003ee0fb4062c1f607a987b61a2234b037300570d58049812b0d572b103658b948daa2e2c37186a7011d0ef835686b994af⟩,
⟨3736,0x6eaf6419a211606701c20d505e02ec1700a004c82440da06102b010405a00c,15,0x37a88be87de23962dec88010b423f816dc18712802e2c4484ab71729⟩,
⟨3736,0xdd5e9b334422c0ce03c01c20d505e02ec1700a004c824410007903801a00c204101b80c0052005,29,0x6f912f818ac69106961a1e246c74c03160fb035603db0d9a0dcc015c49c09a1024c09583ae96092b445620b94811d0ef835cc4ef14af⟩,
⟨4289,0x1bd7da669b0100079034018408203a01b80c0052005,16,0x8a81bd83ec097c0f6c3488373005b1a22049812b075d2c12562008e877c⟩,
⟨4290,0x6f5b753b4c11087f839017808003a41b00d5068032417c0bc05d82e0148094044021c0f20660308104070037,15,0x4f4c9ad0dee22062564a09097c1f683488a87950d1ea634446960d49⟩,
⟨4290,0xdeb6ea76981fe0e405e02000e907083601aa0d006482f81780bb05c0290140099044021c1000790308104070037,12,0x1e0c37a4a020db11a2c254068b90c22c823e048908d49⟩,
⟨2403,0x353424a07c03601aa0c10588264122037,70,0x9887dc0f6c2dec37314001f6834887a98d111a58049835795852c0c43088608d57250035586aa8d851d3038b46c18cdb1a924d941e6096321de32984488437023a00609a80aac15561df052f073d025a2778873006c2e4c356812c0d732e1e439ca578fe72d245bbcb7a8fe92c883e0489091851cd23804b7f97002e04430c80990bd⟩,
⟨443,0x1a9a12503e01b00d506082c4132091,45,0xf7a07983cd871081bb29da234047788f012c65918b3816442c865904b2016c52d243e047f38fe9224252bc21b9185217a439c86e90d9003400607348e012dfe5c00b8110c320262ab05558a5e025a4398b87806c⟩,
⟨2403,0x34d997612504001f00f006d03601a80c906082f81760a804c8244114036,4,0x119a53b447788f0⟩,
⟨1930,0xd3609281f00f207802000e006101d00dc06002900f8074014005,15,0x55a4223159d0f1401ac2dd0d730c0817d822c00ce0ef8173452f011d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3238,0x69b33a026612507201f00f007483841b40d806a03241780b805602a014009904a024411407001d00dc060029,38,0x6f78dc6151c372c3c505b70be6529085a0f271e3a5020a8795031f681d7c7a8149c22145910b2096402d0e3e047f38fe905da00607348e012dfe5c00b810a5e1ab435cc8778cdb⟩,
⟨3459,0x1a6c07c03c01b40d403c01c00c204101d00dc05201d,11,0xcf818715882adc3100b94949f1b8c35386ad0d73⟩,
⟨1930,0x69b33a024a07c03c81e00e106d03501920a60500264122087038018407403701800a403a005,14,0xa4e16451d063ba874385f30f140bb4b7f97002e042a306c18a5e⟩,
⟨768,0x69b33a026612507202000f807803a41c20da06c03501920bc05c02b01500a004c824411407001d00dc060029,36,0x1dba17cc7c295120b741e28180898312700c00382033e024c01ac5460d8308b0171c2e685b7223e11e86530d4905da39a4700811d00305bfcb8017020ef829786b98cdb⟩,
⟨768,0xd3667404941c808003e01e00e106d03601a80c906082f81780bb05602a013209104501c0060029,40,0x5f20cf82e3859a2b1055b82db91ab2e52447c23d16402e501b0c7c50d581dc854d89ae952e1efa3c241801185217a39a4700811d00305bfc52f0d7313bc258c8778cdb26ca2334b801702⟩,
⟨768,0x69b33a024a08003e01e00e106d03601a80c906082f81780bb05602a013209104501c0060029,21,0x5c4292e17cc76f85b7224e3ba87c50fec1fd25914b4696920600461485e8e691c025bfcb801702⟩,
⟨1731,0x1c80e204001e60f006d03601a80c905f02e016e0a80500264110087,9,0xf3622743ef47c29512297a3b78b200f02⟩,
⟨1710,0x1b4ecbb04001f00f207803801b40d4064830417c0bb05b82a013209104501c00d406403000dc060029,11,0x562035797291a1e35543570cda023a0060b7f8d87⟩,
⟨830,0x34d997612504001f00f207803981c00da06a03241820be05d82a013209104501c00c805601b80c005201d,26,0xab4030e19fa34a819f06af00d62a306c185c70d5c35606cd0458019c1734176811d00305bfc3be0a5e1ae627789b294ed⟩,
⟨1886,0x11084a02000f807903c01cc0e507003381780bb05c02c814009d04c82440f2070035018408203701800a404801f,22,0x645865a22002df830811ce16f62f0085d110c0ebc578c2fe17291aac355c69606af1518593488f85f6⟩,
⟨1930,0x11083e01e00e505e02e016409403c01c00d406102080dc06001f,7,0x542c88185fc250037186a70d5a⟩,
⟨1886,0x44210007c03c81e00e6072838019c0bc05d82e01640a004e8264122070035018408203701800a404801f,22,0x4a8079919fa27e46d5062b1aaa5818acf17292b0a5610ac115880ebc2a303c505f60ef8349488f8604⟩,
⟨443,0xd4d09281f00d806082c4132091,58,0x6ac0d9a0d5c32743af05f31d2816dc19f0d2529f23d246200e1f292e1b0cb3816522c825900b4916871e043fb89ac0ede26ca53b41800963037622448c290bd21ba43647348e01023a1cf400c16ff2e005c08861901326a02ab05558a5e025a35cc873170f00d8361c12c10e7⟩,
⟨768,0x6c841e40f004001e40e006a02c00e006e029,7,0x35606cd077a13345824b948d55⟩,
⟨108,0x6a684940f806082c4132091,35,0x34383ae813b2e525ca06ac153606002a304780d4e29da32948ca119518c006ec6ac8d8704b001b06b9970f1122439c00c16ff2e005c0886190130ef8297839e812d⟩,
⟨443,0x358e24a07c03c01b40d90648264060029,19,0x2130afe0d641ac61e90b94894211e037146c39722154053b4a4e9195231c463c52f0c60⟩,
⟨600,0xd6389281f00f006d036418209903880c0052005,15,0x2130afe0d641ac62a583d21729025c3714b9108f0196c336c6720a5e⟩,
⟨443,0x6b1c4940f807803681b20c104c80c0052005,23,0x35cc585830011e0050055014ed2e28370cb94919f196c54c0b8d0d861b0a361c12c01bb18c01df052f1716⟩,
⟨426,0x24a07c030416209904881c00d6037,47,0x20849b28aa029da4ef8b778fe9224252740d513b512502a486b59185217a438486e90d91c0200689a80aac155629780dd812d0e7a0060b7f97002e04430c80988911b0a370c6c317162a605c4c03617112e285c686c390e7⟩,
⟨426,0x12503e01820b104c82440e0037,70,0xa6e13b5240816dcb7590030c600c1cb2096400d2c313837c895b09aa0c004be09a01b9653b466d93651af611300b4805b00c4015c691012604ac343c3cf8d5403541abc2a5118521c243747348e01023a4d403be0a5e037604b439e80182dfe5c00b8110c3202622446d30dc31b0c5c58a980d872adc5620b0497291b0a439cb89806c⟩,
⟨600,0x4940fd07c03501820b104c82440e006a,84,0x2d235ec6910b7228e42e9068a140828ba4128a818fb41c3e3a0c3af8f501dbe527485e90d900c40958b2296932d065a68b2096902c8643bc58588d02006438486e8aac0e080498b38164009aa26806aa0dcb0f3e3698b04877c19b639a42a5156e037604b4700918505865620b948d851b863618b8b15302e2601b052f011d0030404c39e82ed2dfe5c00b8110c311225c50b8d0d8721ce53b447801aa⟩,
⟨600,0x24a07e83e01820b104c82440e006a,71,0x49948be941326b43c189df0258217a43649a80aab2c885bacb2083cc1616234080190e121ba2ab038201262ce059001619588023a0bb4b8a171a086e591426a89a01aa8372c3cf8da61b863618b8b16090ef8336c7348a5e230a1528ab717291b0a38040dd812d0e7a0060b7f97002e04430c44895301b0e439cb89806c29da23c00d51013⟩,
⟨600,0x12503e01820b104c82440e006a,60,0x2bfc22d422a870013cc31a86d889f4134637a812c09de2006590002d84d5186e049812b09a00f3e35502a5118521c243747348e01023a1df052f01bb025a1cf400c16ff2e005c08861901311223698ab715882c125858b948d8519b6372c47801aa1b863618b8b15301b0e439cb89806c⟩,
⟨426,0x9281f00c10588264122070,50,0x6a4875707984d607f70b0b117035ac6b9825829da23c00d5170e05865c44ac417141b865ca4a98171a1b0c36146c38437230a42f487090dd05da39a4700811d15582978b8b01bb2e2601b0096873d00305bfcb8017022186404c8738891⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨600,0x12503e01820b104c82440f206b,47,0x23345870cd602725c88ac217292bf057f0410884c152c1e9086c93501558297847810032c803e2876f136519b633900d501bb2e2601b0096873d0030439c44890bd1cd23804b7f97002e04430c87090dd2026358c6b20d74⟩,
⟨600,0x9281f00c1058826412206b,57,0xca2119a43bc58581392b105c50b948cd62e3437186e282581a5c35cc699118521b24d405560aab14bc5c58b2096702c8c5ad4801964021c24374b1c16432d7859087c50ede26ca336c67201aa03765c4c036012d0e7a00608738891217a39a470096ff2e005c088619013⟩,
⟨108,0x4940f806082c4132091,66,0x61687602e5224a4ac406ab0e0844e41668d25297253e44a70f491880525c41087590f343358a980da6025c357c12c13582d78400cb3816452c8459007c50ede26ca23c066d8ce4035406ecb8b171300d822442a51185217a439c87090dd2e080bb47348e01023a0060b7f97002e04430c8098aac0ef8297839e812d⟩,
⟨302,0x4001f20f006d036017c0bc05c02dc1640a80500264110087,19,0x44849519103230449f4a8514f928a43b708c196e22ce05914b2216412c803e287c48ede⟩,
⟨426,0x7c83681b20990388104052005,18,0x6050c371842336063097222e52562009c8b0d2e2652888ce0cb5233446588d28ce4⟩,
⟨443,0x9282000f9078036817c0bc05c02b81580a8050026411408804381c4052005,11,0x4d60802812e1c803e240d50ede26ca336c6720a5e⟩,
⟨302,0x10007c83c01b40d805f02f01700b705702b01500a004c8228110087,6,0x801964026b03e280970ede⟩,
⟨600,0x9283c01dc0e6072833819907e03e41ee0f007603841b40d806a03201880bc05c02c41500a6050026812c094048822010e006,15,0x2dac5d211e328ba40dc91d8e8b209442400d8142829724a8c9a81640⟩,
⟨441,0x12508c044819c0cc83f01f40f907a03c01d80e606d03601900c405f02f01700b605882b81580a8050026812c094048822010e006,27,0x3a480dc8f6a27a233c067b11fc28dc4d8488914a704b0336ca7693652d2a5a6cb5896bc2de45b749ce16e326a04a40b2f1640⟩,
⟨441,0x9281b00c105982c4132091,55,0x3da867811fc28dc44489518e8c1dbe06e4a09950429f2543c978139c23964d689c816e3200a5bb0b640ece1f023f9c7f48e4026bc449c9ae801a0030336ca769365025c01b00968aab155829789a80e691c025bfcb8017022186436486e90e121ce42f48c29013⟩,
⟨600,0xcc84001f20da06c03581780b805902b0150099,12,0x24fa499488194b02242525c9c9939b2dc45910b209640⟩,
⟨717,0x19d012503e41e40f007083681b00d606a030417c0bc05d82c813209104381c00d406101b80c003e01d,13,0x11b0102a170cb7116e62c903554a4e149b1c8042f4734949f⟩,
⟨600,0x19d012504001f20f006d03601820be05e02ec16c0b205602a0132097048821c0e0030,25,0x16de0b884e6c16688ef1ae65c3c2db971309c03c5c72082580be63b7476f854a230a42f4b810e691b0e336ca769365⟩,
⟨717,0x19d012507f03f01ec0cf04001f20f207803a41c20d8064030417c0bb056026412208703801a80c203701800a403a005,29,0x810604320c5f78c572b6255a8035958604d804c81468458161a5c3c0a302ed2dfe5c00b81011d0ef85c686c38d490b9a03382e38a5e⟩,
⟨775,0x1a6d07803200e006802080c0052005,10,0xb9495881b0a04c8b898b0b2e1e5c50b8d0d87⟩,
⟨326,0x33a024a08003e41e00da06c030417c0bc05d82d81640ac054026412208703800c0052005,54,0x5360de91a2c54e8a850db52206355c9400b7b1aac35546c296112e52560cac401322168447c58685b72e4c05181668d5a11de35cc18396e228a43524b7616c82c9c5950b2296442c824e407200f8a1f1209608c290bd2e0439a452f171a1b0e336ca769365⟩,
⟨600,0x4940c105d02c4132091,29,0xe412e265900b87900321cc361c0dd806c025a2aac5560a5e26a01cf47348e0100305bfcb8017022186436486e90e1217a461480990e7⟩,
⟨302,0x4940d806082c4132091,27,0x5180dc812e112206ec036012d15562ab052f13500e7a39a470080182dfe5c00b8110c321b2437487090e7217a46148098258⟩,
⟨326,0x1e60f003801a809203801800a4048008,7,0x5ca4b9415881ab00944a9b0d59⟩,
⟨108,0x24a06082c4132091,57,0x2c70f1856206ac17291b3435540a304580b9a0a346b985b708f42c34b878e991c5c4d944781713293e4a8ca7691a3233846688cb11a5025c361c0dd806c025a1df05558aac26a029784489185217a439c87090dd21b20bb47348e01023a1cf400c16ff2e005c088619013⟩,
⟨301,0x358e0f907803681b2099,4,0x19c8361c65a91a3⟩,
⟨302,0x69b44600f806d036413207101800a404800a,18,0x6699191232a2c2c14682562b101e903be97292e283714b910cb7196c3390b89970f⟩,
⟨108,0x6082c4132091,43,0x9583be95880f120a346cb9729160e36986c30d851b0e04b80968f952e2c5900b8990032e1e4baca6c13b72df601b008e873d1cd2380400c02ed2dfe5c00b8110c325dc437487090e7217a46144489013⟩,
⟨441,0x69b33a014006001e40c2030,8,0xc6c2a304d3867c13684edc4f093e4⟩,
⟨443,0xda605e010007903401600ae038,5,0xd11187634886218985⟩,
⟨600,0xda601e40d2029,3,0x34443cc8796⟩,
⟨717,0x9f84961b607f83d81be0b7047821c098036,4,0x27ae2df046188f0⟩,
⟨830,0x69b049614006001e40c2029,8,0xf6c1d483aa0a5703724edc4f09709⟩,
⟨1237,0x34d809803c8184082029,12,0x200038c29d04e90d480064b8117091cf838603d60a8c⟩,
⟨1476,0x3750011,5,0x4382e3e5c3cb899718⟩,
⟨1476,0x3750090,8,0x79c5c00b8117092e1e5c4cb8c05c4⟩,
⟨1710,0xce80084032011,3,0x1aa02a50437⟩,
⟨1731,0x21d07882e81620a9,7,0x400c81091b727c84aac95692b5⟩,
⟨1879,0x4001e20e506683241600a9,14,0x5d20b6b236e40bc80810211ff85a68b69932c280251d0a1912ce⟩,
⟨1881,0x1a6c0d403c81d00e006482a4122087,10,0xa7693b726ca392479c8742258e5c247e607ac⟩,
⟨1342,0x1e60e005481800b2019,23,0x3ec879b0e721b902bf8586853e0a56318863b95002e125c3cb898a5e19a614806500cd42a245424a6a0c60⟩,
⟨1886,0x1b50d9183a4152078,4,0x29fe4b7096f0dc5⟩,
⟨1887,0x3755b2107903a4152078,8,0x2e1e5c4ca7d152b29fc4b7096f0dc4⟩,
⟨1888,0xcd1046013007902b810403e005,7,0x10e427b04a50a64033427489a7⟩,
⟨1930,0xdd583f80f407903701780ae041,6,0x6460c3f153837bcb0e9729⟩,
⟨2069,0x6eac1fc080035815c082037,8,0x1426242849d8def2c3a5ca46b30d64⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2081,0x33a024b0a003f41b00cd04b022010004101f00e0060018,15,0x1a0885d061b0b4416dcb2696411f14173435508190c7613a4b810ab3⟩,
⟨2253,0x33a02660cc04701b0088043816c082018,16,0x88c17342f985b708f43e0471b04e022f646142748cdb29da4f9063b9702⟩,
⟨2382,0xd3603601820b7054824410e018,9,0xf8a1c703b7885e84e92e045c2473510d9⟩,
⟨2403,0x674049619806c0304110018,5,0xf95230a13ac2749702⟩,
⟨2720,0x1a6c05b82a4132040,23,0x485852511b81c6859f8b230ef31de438e071b871714ae53604f093b7148446dc52f0e6f1c305c248bf87ac⟩,
⟨3234,0x11803c81e20da06c0324122087,4,0x289a39788780e6b⟩,
⟨3238,0x34dd9d112586683200da06802c0140098048822010e018,7,0x4ba071204e5236e5c187448f73⟩,
⟨3459,0x1a6e07903c41b40d806483041300910438184042018,16,0xbec17c452f0e87194c3dccb25963a194439ac87810e70d5413a43521706⟩,
⟨1011,0x19ba04c0184042011,3,0x29781f803f3⟩,
⟨3617,0x6c8f4dd9d111883e01e40c105f02dc14009f04e8244110087038817807c037,27,0x37bc48414e81b00421079912e820a648bc7b010e5237641cc74296812cae58e8b89970f2e1247d074393661dc05874b949722⟩,
⟨3629,0xdd5edf758e0fe07c03c8100071030813c07c037,5,0xa0012b637bcb0e9729⟩,
⟨3715,0xbe02000fa079038817009a041,2,0x5358db1⟩,
⟨3732,0x69bb3a223010e83d01b00d5068832416e0ac04f827413608e046822010e006,9,0x111227f206c079912e820b241788dd8ee0⟩,
⟨3629,0xdd5edf7591a6ece888c03200fd07c03c81b00c906082f816e0b0050027c13a091044021c10007103080f806e006,24,0x20e63a50a85907929e8386cb29167d2cf848bc9fa8e2d177c414c7b98eb61ec05c4cb87970923e83a1c9b30ee0⟩,
⟨3736,0x1b23d63899c1e00c104001e40d404101c00c0052005,10,0x68189a10eb604ec3d088f02b105824b949722⟩,
⟨3629,0x19ba125036813007903081680b2021,62,0x7418dea16f238b47b88e7a21b21d2c74c0e211aa858586c183ca2e522c2cb9117212e405c506b88c461896312462386aa2e265c3cb8486a40cd6199c33986700cee006800c0e871c025bfc35283ce09ce5c0c1f80dcc18c02cb43490693243417c427485010bec2978478136626ca53b434b13e4⟩,
⟨3459,0x3647a6e0790324182098048821c0f206102d8164082021,75,0x4984a5713f925ec41e40d812cf29e8386c76a965227ea414cb329664245e3dc47b00f3d1ff43cc073b8e7a21b25b2c6f791f40e9638844938e871dc0486833b8e981aa835882f897031b0635c4b8306aa0d4a17d83398dcc134e31803498c751b3431bc333867011e04d989b294ed15661a58b9016092c3a5ca4b9104e90a025c4cb8797090d48006800b8e6b⟩,
⟨3617,0x2000f2064830417c0bc05c02a4122021,5,0x122f1ff4436435506a5⟩,
⟨3736,0x3820ff07e83c81b00c905f02dc14009f04e8238110087,13,0x110f224a47f4a02150b20f253d070d96522cfa59f8b3e0ee0⟩,
⟨3617,0x6dfb647a6f0790324182098048821c0f20710308164082021,50,0xb2b11af20e64ed48dd93580e88438486e922f1d303a1c77006770be25c0c3a48e2127ea4dc86f7892727923588479877f108c1aa82fb0673134e3180349868d0cce23c09b3136529da2acc34b15fc2c125874b9497220d4813a42808e6b⟩,
⟨3459,0x1b230790324182098048821c0f206102d8164082021,38,0x804922f20ce389c99b968e2d1a5b587400eb71d705a04b17163a289e241065110f021ce361c7108d831cd61aa83528c6018ea3668637866e0ce023c09b3136529da2acc34b1722⟩,
⟨3736,0x80030417c0ba05b82c015809c0480184082021,20,0x1d1a400c7f08f861dc020b426805f22e060e901e706740a02171c1f805f60d541a945598667⟩,
⟨3962,0x66ec1f80f805402000ec038,10,0x3d109a31b8a5c88b8d17142e221d246b81706⟩,
⟨3973,0x49421d05f02e815e09f04e025810e021,4,0x1d1a3f8435506a5⟩,
⟨3977,0x4001920c105f02f416e0b004c821c082021,37,0x5b70be20f781f283ce0d143e147bd0db71d3a44e4b1c162a1e64590cb2090032ce03dfc7c30e701d9c1a949b3135b279844a49e4930323e84eb433e8ab30cd63b7877686aa⟩,
⟨4289,0x337409e04e0240082021,6,0x2db85f107bc0f941e7068a⟩,
⟨4290,0x33760c805400e0060005,8,0x4ca017c3d1811d16181d246b81706⟩,
⟨3973,0x49421d05f02e815809f04e025810e021,3,0x3e1480186a5⟩,
⟨4503,0x1a6f06c826410006a0340180082037,8,0x1b8a24648d2971a2e283354b888c60⟩,
⟨5930,0x19a204e0240082021,4,0x7bc0f382db9700⟩,
⟨5931,0x19d107c032010007803501a00b004101b80c0052005,16,0x123a5818b9495852b1035840990b0b1aba5c50b8d0dc52e2c5c4cb879709⟩,
⟨5932,0xce883f01b20c8054026410006a034018008203801b80c0010005,18,0x8d2972b19ac29e8b9116062e525614ac401f90e96465c0368c602e2c5c4cb879709⟩,
⟨5932,0x67441f80d906402a0132080034018008203801b80c0010005,12,0x2e445ca4b8d15882e2807e4b8887181ae22750b96006d⟩,
⟨5933,0xce883641900a804c81ac0d2060,7,0x46943c58cd516181c606b889d4⟩,
⟨5934,0xd3783f01b20c804c81a40c0041,8,0x2e3437148d2971414d233545861711⟩,
⟨5935,0x69bb3a20f806402a00d4069,8,0x1b8a1e80b8d171416162d20b84874b⟩,
⟨3977,0x4001820be05e82dc160099048021c082021,53,0x7841a062c2c692971429f2327066b8cd619a64e109cf91a52e5e1d2cb97172d1a925cb0b89970f2e125c08b9502b620ec39a07660f862dbc59007c288f019b6430474c1366279844a49e4930323e84eb433e8ab31dbc43087c48eed0d54005c333866b⟩,
⟨3977,0x2000c105f02f416e0b004c821c082021,19,0x3d9cb1c162a1d12590cb2090031efe3e187348f891dbc1aa8352936622524c0c8fa13ad⟩,
⟨5932,0x4001820be05e82dc1600990488220082021,32,0xf46465c85988f019aa336c3a48d702e0c19e0345114a1f3c3e047c306aa26cc44a48fa067d156637fcb200dfb200a37f49d693032dfe38047c486a5⟩,
⟨5933,0x1977125032015009e04e0104060021,17,0x17292e445620b8d02c72e2823c03d18b0c2e22336c3a482ee1ae05c1833c068a⟩,
⟨5932,0x2000c105f02f416e0b004c8244082021,25,0x11d8237441cc83d108b22945cb47e40fc72e581aa88fa0ab30cce594c6fe1648200a37f49d693032dfe38047c486a5⟩,
⟨5934,0x8801fe0f705f02c015e0a6050027c12c08e,4,0x29cc420083d1653⟩,
⟨3223,0x7c03c01c008604001800b0037,3,0x25086508c97⟩,
⟨5934,0x99c4401fa08003fc1f80f707082f81600af053028013e096,8,0x23b844cc9e8922821385cb8b2996f1⟩,
⟨5934,0x26708003f017c0b805b82c81600af052027013209604a02401120860400180082021,35,0x465c6b817060d145cb864b92df296652d8a64152d2a1e352489c9254252237e47ea0c6021fc1aa870016232c8059906fd96712db237f0b730dfd2dfe380435288f0⟩,
⟨5936,0x1a6f11806a01f80f205b82c015e0a9052026411208003c81a8070037,16,0x18dc362047c097f25be34f858612541fa65c486d88dea2e445c68b8a1711⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5934,0x99c2000fc07a02f81700b705902c015e0a404e0264128090044821810006002080e0060021,34,0xfc87a20e925cc0ac417291b8a5c88b8d17142a625c44b8382ee1ae05c189ce068a12d03f448a5172e056c3800b3216de1bf65bfc70086a52e265c3c70c08f0⟩,
⟨3977,0x10006082f817a0b70580264082021,36,0x19aa5c188ca868a2e5a45287cf0f811f0c5cb866d8e982e585bfc80296401bfe38046fe8dfb1f121aa8352936626b64f3093c112927924c0c8fa13ad0cfa2acc3358667⟩,
⟨5932,0x34df9bb07e03e016e0a804000e006e030,13,0xd030eb425446e28f7a1b485ca4b91171a2e285c446b80749⟩,
⟨5933,0x1a6f11803e41d204101b80c005200a,11,0x2c3016214521a9254c8ac417292e445c68b8a1711⟩,
⟨5934,0x69bc19006a01b80c005200a,9,0x2c70f462c30ac417292e445c68b8a1711⟩,
⟨5936,0x32ee09c04c0184082021,3,0x134028085c7⟩,
⟨5937,0x1600af0560270130088043010404201c,13,0x108b1ed20e902f903d809ec13402da86aa1bf65bfc70086a5⟩,
⟨5937,0xb005782b01380980440218082021,15,0x422c7b485f2079a139c27404ef07bc16e0b9886aa1bf65bfc70086a5⟩,
⟨5938,0x33762300fc07002000fc064830416e0b0054028010006002080e006e030,8,0x12d65110b968cd52e581d241771706⟩,
⟨5939,0x334997704e0260082021,3,0x13bc2da84e7⟩,
⟨5937,0x2000c105e82dc1600a804c0218082021,27,0x5cc8478170319b65ccc6fd17312e605bfc80296de2cf8588c7000e011bfa37ec35506a527924c0c8fa13ad0cfa2acc3358667⟩,
⟨5938,0x36a1b2308003e41d00d805f02dc16408904380e0060029,10,0x6958edb04aa39b815b011d002e5620b949722⟩,
⟨5940,0x334a21d0e406d81f20e807383601920c105b82c815e088043820007c030,21,0x611104a2efc6f78bf90be44c8c99393261f743c907a58f5327085c88b8d17142e225c18b818f32⟩,
⟨5941,0x65dc2000c105f02f416e0a804c021c082021,59,0x397c66414371b101ab469597342e645af8b4810082cea5b88b7096de2dc656209cb972928a65c88b8d14442e280474a988cd52e245c44861172c0e925c1cb8308f02e06336cb9997300d541a949b3135b27984f2498193ad0cfa2acc33586670ce05c4cb8797092e041a148fa0017⟩,
⟨5940,0x36a1b23cbb04001f20e1064830417a0b7058026011008702080dc052021,36,0x1a5602a4b9a03ce0cfe5a4080416751fc85b84b6f16e3272e511035506a526cc4d6c9e61303275a19f43338670002e5620b94972228a654c4b89970f2e125c0834291f4⟩,
⟨5942,0x4001820be05e82dc1600880438184082021,9,0xe260cec3a60355130323e84eb45598f89⟩,
⟨5932,0x66ec2000c105f02f416e0b00540220082021,22,0xb96173411e0335466d9736279219f455997352e0e1d2486100172e623e24333866b2e345c50b889706⟩,
⟨5932,0x337610006082f817a0b705802a0082021,37,0xfe2288837142f90cd50f4435241f2867f1d3009941e50e681cd639b815b172c2e345c5008e971121841d246b817060d541a9498191f4275a2acc3358667002e5cd4b988f89⟩,
⟨5940,0x1a6f0f004001f80e1064028013e091040018008203e01b80c0052005,17,0xccc21f4322c6c40a1118f204e4b97006d2e242c30ac417292e445c68b8a1711⟩,
⟨5941,0x1e008003841b60d0066828013e060,3,0x3330a381225⟩,
⟨5942,0x35922300f0064031810007c83841ac0d005802b014009f04e024410e060,7,0x32c4a4e14c22e6a41807401532⟩,
⟨5943,0x1a6f07e03841a209104001a8092030,12,0x10702cf45bd0d8821e843e85fc97122e445c68b8a1711⟩,
⟨5944,0xd6488c03f01e00c806302000f907a03841a00b705802b014009f04e024410e060,2,0xb9b1378⟩,
⟨5940,0x69bf3a22300fc078032018c08003f01e80e106402dc1600ac054028013e09c048821c10006002080f806e030,16,0x1962330c63009101b8a5ce08300e802e6e1cacb9a171a2e282c30b888017⟩,
⟨5944,0xd3767441f80f806402dc15008001e00e006e0300120050014008,20,0x114a113c4d10db11b8858186f497292b0a560cac401f92e5e5c58b8c17132e1e5c246b8874b⟩,
⟨5945,0x1e008003e41c20d50668280122060,2,0xa548cb1⟩,
⟨5941,0x358e2300fc078032018c08003e41e80e106b03401700b0056028013e09c048821c0c003801b80c0052008,15,0x7e4ac40d492e524e7cb91152d293a5270b9c973520c03a000368017⟩,
⟨5946,0x36460f003901a807003701800a4014008,6,0xfc95880f365ca46c39722⟩,
⟨5940,0x67444601f80f0064031810007e03d01c20c805c02dc1600ac054028013e09c048821c10006002080f807803801b80c0028008,35,0x52867e8de915b45608ac4030704a00b203c2816b16162de45df17142e345ce887a10f621f42fe4b9a93782e70116808e874b1ae25cd0b8c17132e1e5c240368017⟩,
⟨5932,0x10006082f817a0b705802a0082021,56,0x1a061e0c09c01322b102c2cb94874b1ae25c50b910c9c19aa335c66b17341cd60ad847816de2d7458a4b1a8e2619b641d87438ee01d4c034433f86770d085c0cb9600172e621aa89b309fc27984f2498193ad0cfa2acc33586670ce05c4cb8797092e041a147c491f4⟩,
⟨5937,0x19ba06082f416e0a904c0244082021,10,0x70096ff1d4a5ccc34217030d4a47d09d68ab3⟩,
⟨5940,0x2000c105e82dc1600a904c024010c021,15,0x3f686fc12541f3c4014b3216231bfe37f46fd86aa0d4a49e098193ad⟩,
⟨5941,0x36a1a6f0d403f01e40b805802a414808704001a8070037,16,0x18dc23e06c3897f1b622c30970875e1a923cf47940dea2e445c68b8a1711⟩,
⟨5947,0x6d434de0fc07903a41520800350124070037,13,0xc6e11f0361c4bf8db125c21d786a48dea2e445c68b8a1711⟩,
⟨5948,0x36fda9d10e87c02000f207403841740b004501f40e406a0340194092005,12,0x201851b05bd0d8829e806100bd8d252e525c88b8d1714⟩,
⟨5949,0x1b2304001f40f206a0340190070037,2,0x47c0db1⟩,
⟨5950,0x9c04c024010004101b80c004201f,14,0x1e704d009ec0f942dd15a22e525c88b8d17142e225c18b81867f⟩,
⟨3736,0x10006082f817a0b70580240082021,33,0xf851dc017c8b9f16642e6a5cd0a9897071ae05c18478170319b619fc74c136624f04f2498193ad0cfa2acc33586672e265c3cb8497020d0a3e248fa172c⟩,
⟨3973,0x1b50d3783f01e40ba05b82c01580a9052024410c08003500e006e021,13,0x173b24a82c3080296641c0e37f46fd86aa0d4a5c68b8a1711⟩,
⟨5941,0x6082f416e0b00548280122087,11,0x389cb1c962a2cd05994b320eba1e6039a89b31278⟩,
⟨3736,0x80030417c0bd05b82c0082021,30,0x66d973011e05bfc7c28e012e6a54c4b838d702e0c5cc474c172c2e265c3cb8497020d0a3e243358ab30cfa1aa8352927827924c0c8fa13ad⟩,
⟨75,0xd3781a80b005002480e0052005,2,0x2f804b⟩,
⟨3973,0x1a6f125836c13c09c04c02400c2021,8,0x9a217c81ef83d907cc0f383548cf9⟩,
⟨3977,0xcdd092c1b609e04e0260120021,8,0xac60f581ea83ce23ba13982af11b7⟩,
⟨5932,0x12587042000ba05c02dc1600ac052027012e021,44,0xa6017cad987a316185ca4a1a8bf918c05c886660cbe2e343354b8a0f852e221d246b817061f1247608eb8c7523703e7c7b40ee01dbc39b874606aa2c8c5998b3f16be2d00005c7990e10236e400cb3e06a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5937,0x1a6f12588943c010007b836c1700b7058029813809804800dc042005,28,0xe9204e09418d2b29904e108b40b0c286a333065f0cd52e0e3e147c486aa2d5654b4ac417292e445c68b8a1711244e475c8ec11b7⟩,
⟨5947,0x69bf3760a8032012406e005,10,0x9c0d080e9235c0ac417292e445c68b8a1711⟩,
⟨5951,0x37579ba06082f413c0900308084022005,3,0x17c41f3018b⟩,
⟨5937,0x34de10006d830417c0bd05b82c0120021,66,0x5a30994265023ec6d894b31b8a469466a973f079c4774b9d8d2529f2544483f8b0c1cd03f506300e2e1de63fa0b9891292d025b60b21167e2d7c5a0000b88dd2a5a36dc89c972c23e849e0b38135b1e6438408db90032cf8293835513030d4a4eb49b30dea27925824b9497222e345c50b8894b729b0489c52f0e98⟩,
⟨5937,0x1a6f080036c1820be05e82dc160021,66,0x8c8c09097012a010d011f0a4e145006889df09cc5c0cb9d8d2529f22c30a888e6b056c41fc7138e9d1d125cd4b9894d8296e31d4a5589fc2d0258a8b3e96392d00005c40608dd2a5a44e4b9611f424f059c09ad8f321c2046dc52f10032cf8293874c06aa26061a949d693661bd44f24ab097292e445c68b8a1711⟩,
⟨5952,0x69bf37424b11807e03dc10007f03e41e80f207783981be0c805c027c130059,7,0x51e0910151819aa4e5c62c0c60⟩,
⟨5952,0x1a6fcdd092c4601f80f704001fc0fc07c83d01e40ef073037c17009f04c01d80a804901c008402c005,31,0x33a466a8c792440340c5df8add15b21288601856d09b8131c06a1740169415788db8da41bd45584b94861b192637bcb91171a2e285c4469294f9⟩,
⟨5953,0x4601f808003e41e80f207283681920b8,3,0x4e5ca249442⟩,
⟨2297,0xd3784001820be05e82dc160021,66,0x97212832e765d005861741097423e46928a0b1e1630a0a7c8def29ca525ca888d8029cc52e4649907f20f43a348dc17312c3a37a8b9497222e345c50b8893cc27925a04b2916462d985b60b2116e02cfc005c46e952d1b6e44e4b9611f424f059c09ad8f321c2046dc52f10032cf8293874c06aa26061a949d69366⟩,
⟨5937,0x6f5f647a6e07f03f01e00e005b82a013007d03b01b80d006402f01700a804901b8084036005,22,0xb898bfa2e1e1a9056e874d0e961b8009c0d031b3c1be8646059218f2282c6c80def1b0e5c88ac4161d⟩,
⟨5952,0x4a00d00380148098010005,2,0x126011d⟩,
⟨5954,0x3645a6e12584601c00da054024411204901c00a002c005,5,0xd40a4c31dc269074b⟩,
⟨5955,0xd91674049619808c03801b40d806082e012c09102480e002c005,4,0x1a814982708c77⟩,
⟨5937,0x37afa6e12586601fc0fc07903c01c00da06c030416e0a804c025812208903e81d80dc06803201780b805402480f00700370108058028005,24,0x2e2c343cb898d612e1e35c4b8497431b3237bc50586fa08b65d0009c011d2e845cc49b3055e056c5584ac4161d⟩,
⟨5937,0x37afa6e12586601fc0fc07903c01c00da06c030416e0a804c025812208903c01d80dc06803201780b805402480f00700370108058028005,19,0x303c22a0cfd0df0116c6b8974002700474ba197422e4437a8b9895882ac24d984bb02b6⟩,
⟨5912,0xdd40380130021,7,0x5c24352170f19b45c4cb8f9718⟩,
⟨5954,0xdd569bb3a20f007002a00fe07d03b01b80d006402f017009203700a0030010005,25,0xbdd1572578400f86db2b0c560cac106e90270343c58b8d6119d23614b8b8cd62e2c5c4c08e970f0e9635c4b849722⟩,
⟨1318,0x69b849619807f03f01e40f007003681b00d606082dc15009804b024411207803b01b80d006402f01700a804901e00e006e02100b0050018005,25,0xcfd1ae62b74b87849c18665c4caad852618c2327466b174309c231dc35217421bdc37a4b9117292e624d9815b1718⟩,
⟨5937,0x6f5b4dc24b0cc03f81f80f007003601820b8054026012c09103b01b80d006402f01700a804901f00dc04201700a0030010005,14,0x5fe84a8193a58602708c770d48282cba117221bdc37a4b949718⟩,
⟨1318,0x34dc24b0cc03f81f80f207803801b40d806b030416e0a804c025812208903c01d80dc06803201780b805402480f00700370108050018005,19,0x3034b898c6209505c3c63b86a409a41d343a597402b105cc425a84ba0a4c4d984bb02b6⟩,
⟨1318,0x1a6e12586601fc0fc07903c01c00da06c03581820b7054026012c09104481e00ec06e03401900bc05c02a01240780370108050018005,4,0x9a41dcc28a0526⟩,
⟨1318,0x69b8496230114889443a1dc0e603f01f20f707a03bc1d20df06082dc14c09f04e025812808e02480f006e021,47,0x14981a78b6b1f882e940d991e519165178a12947b2440443ca3c14132a085320a8c12e31a925b30b12801a1b6e25d85a50dcc27084e1c69293831926034476886aa2c84005c70817032e0c30a0a4b91d8236e4de8a968d80⟩,
⟨5937,0x69b84960a80488224072037,3,0x13483b98514⟩,
⟨5955,0xdebedfb4dd9d107803980d804901e00e806e02d0148090018005,11,0x3560695076802700c58ac40d712e2c5c4cb879709⟩,
⟨5955,0xdd4e9b84960fe07e03c81e00e607002a013009104481d80dc06c03401900bc05c02480f006e02e00c0050018005,21,0x17421bdc37a4b9497431b341168b89970f2e12047c3da970209a41328274855e236e5c1815b1731⟩,
⟨1999,0x6f5b4dc24b0d403f81f80f207803981c00b805802a014c0a404c01d80dc06803201780b804901b80b805202100a0030010005,21,0x7cf06341dc06c707b61b0c5c3c6cc9713193a335866d09e10d485d08b910dee1bd25ca4b8c011d⟩,
⟨1999,0x34dc26712586a01fc0fc07903c01cc0e005c02c01500a605202600ec06e03401900bc05c02c012407003701700a404201900a0030010005,6,0x25a974001a85620ab087cf⟩,
⟨1999,0xd37099c4961a807f03f01e40f007303801b40d605c02c01500a6052026012208903b01b80d806803201780b805802480f006e02e0108050018005,19,0x5584b9480d42e4412a066b0c312e263188b878c770d481d343a587cf2e865c6015b1731⟩,
⟨5954,0x6f5f58e07203501900b404901c00dc05201900a0030010005,5,0xd0302700070ac4011d⟩,
⟨1999,0xd37099c4961a807f03f01e40f007303801b40d605c02c01500a6052027013009104481d80dc06c03401900bc05802480f006e02e0108078018005,29,0x54162e358466b0d551b325c88b949742003a1168b8b1713023a5c3c3a58d712e12168826885900ada1f3c2af00d12e065c1815b1731⟩,
⟨5954,0xdd503c01c009803801980c803c01c0090042014,8,0x19281a9022c0d732e125c3cb898d85⟩,
⟨5955,0x66e84960fe07e03c01c00da06b02dc13007603701a40c805e02c012407803801b80a404201e00a0030010005,27,0x2f74674856d18c213702638c3301a8128825d0aba1582282c012161d2bc655846f78dea2e525d086c387880f0804742af11b7⟩,
⟨1318,0x2000f906f830417c0bd05b82c0092021,95,0x2ce86c38cd61b4a5c4c631170f18ee1a90396874d0e965d0c3e79731069e3a007e202b61af606cc92e942528f64c90a080c6028ee4e5c9c792830a4c360083f80d11d1a186ca4b8ed12370476064989fc279844a49e4967f2d025918b5a96422c4a5998b70167e2d345ac0b3e96392d00203000d00172a5a36dc4bb08dd2e065c1847c8b4a27084e1c9bd0d25270644e4b9611f424f059c09ad8f321c2046dc52f100326061a949d693662cf8293874c06aa⟩,
⟨1999,0x6c8f4dd9d107801c807403801b80a4014008,4,0xed05ce86c38d71⟩,
⟨5955,0x66e81b609b0308084036019,3,0x158c27804f7⟩,
⟨5956,0xd7ae9bb3a22300fc07602000f907a03c81c00d606a0320170098039018007403801b80a4014008,5,0x15180f9e4e5c66c1166⟩,
⟨5956,0x34dc24b11808743f01e00ec06202000fe07c83d01e40e606f03581900be05d02e016e0b005782a013809804480f006e021,39,0x51e087b10fa19985d10ba1845a2e265c3c3a59709023e475ca6c94d8295613904ee11b82e623a1483f8fc41cd00ad835502e00abc5948b2316cc1e64203006880171c2046dcb819706⟩,
⟨5957,0x66e84960db04e0260120021,2,0x7c49227⟩,
⟨5958,0xcf037817c0af050027c12c087,2,0x83d0e8d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5956,0x4001f20de064030417c0bd05b82c0130021,46,0xba20e272e6a3e244fe13cc2d025894b5596e02cfc58a8b3e96392d7c5a0046e952d2e0c23e49c2138726f444e4b38135b1e6446e0ba3172c24f04d9880193030d4a594870811f42c8c59f052706aa275a46dc52f0e98⟩,
⟨5959,0x35ebac707001a80c806002480dc052005,7,0x562009c17291a065c8866c0c9c⟩,
⟨1318,0x10007c830417c0bd05b82c0092021,56,0xac60f7c1f31747079c1d2c8d28e9d1de63fa0b8997442e1e35c4b8494d929b047748dc17460a4c34949c191290abc59f8b2916462c5459f4b1c9680002e44e446e972c23e849e09b316701e6438408db8a5e200659f05270e980d544c0c35293ad26b65c1847c8b4a⟩,
⟨5960,0x2000db06082f817a0b70580264092021,83,0x1f8c6aa8311265037a4b94958329660b18055151117f20ffc83f8773199833e419e83ce1cd02d203a5942e18c03a747170ef31fd027f089493c905c01578b6c16422d5659f8b15167d2c725af8b4008dd2a5a44e4b9611f424f059c09ad8f3226cc5c0c5a50526295652dc8eb91d829ac35c4b8f971c29b204783da89df2e0c23e4406100326061a949d694d8002e38408db8a5e2cf8293874c06aa⟩,
⟨5960,0x10006d830417c0bd05b82c0092021,61,0x23119b0327c5a4074b197c5cd4ba1828b0a283e24273116701a25d20b89811e2e1e1ed46b8970913be536491394d8296e52ac4fe02e00abc5aacb3f16be2d00005c406097611ba5cb08fa127826cc59c07990e10236e2978801967c149c3a6035513030d4a4eb49ad97032e0c23e45a50526⟩,
⟨1318,0x80030417c0bd05b82c0092021,31,0x5394a8894e620fe5d1874691b82e901498b2916462db044e4b9611f424f059c09ad8f321c2046dc52f10032cf8293874c06aa26061a949d69366⟩,
⟨5960,0x1e00e006402a00c004801c00dc014008,12,0x2e7422243a68d731616361cb8a0cd619ae3270b898b0d⟩,
⟨5961,0x1a6e12588a43bc18807f03f01de0e006f83681ac0c805782a014c09804b023810e04801e00dc042014,28,0x11fa37bc6f507cf1b0e5c88b8d045a2e280474585874b2e121a90ba417311f880ad80d99425264851dc170055e0034005cb898b0d⟩,
⟨5962,0x4601ee08003f81f20f207783981c20df06d035817009f,4,0x2a3051e09c79220⟩,
⟨5953,0x69b8496230114889443a10007e03dc1e80da05f02e81700b0057829813809602400f006e021,32,0x25c84a0cba4974a01a25d0478594b329f2525ca8894e6297241fcba30e8d23701aa8b2916462d6a5b30b6c16422c4a5b8000b8e10236e54b4b819706⟩,
⟨5961,0x23011283e41e40e605c02c01520a6,2,0x9721283⟩,
⟨5962,0x10007c83a41820be05e82dc160021,37,0x10fe2e885320a2911292c8454b48ec17410a4c23e446e91392ce04d6cb9612781e64384080193030d4a5a04b3f967e2cf8293835513ad23e84f249e609fc26cc46dc52f0e98⟩,
⟨5956,0x10007c83201820be05e82dc160021,54,0xb9f9722079c335cb8d0afd1d3a5c50ba20b0b2c5459f4b1c9680002e489c8ec14d62e0c5c24a6c17410a4c23e446e91392ce04d6cb9612781e6438408db900326061a94b40967f2cf84eb48fa13c913f829786e613972e945b80b3f0a4e1d301aa89b313cc⟩,
⟨5956,0x8003e41820be05e82dc160021,41,0xe6b1c4e3e247671744225258a8b3e96392d005c1891397410a4c23e446e91392ce04d6cb9612781e6438408db900326061a94b40967f2cfc59f052706aa275a47d09e493cc13f84d9852f0e98⟩,
⟨5962,0x43a1900c603241820bd0580280122087,2,0x7358e27⟩,
⟨5963,0x337424b0e0836c1920c105e82dc160021,19,0x3f507170fe82e8a5d2835506a526cc44a48fa0e10236e59f0b21167e2c5459f4b1c9680⟩,
⟨5964,0x1a6ece887042f00f806402e016e0b004c825010e07903b01d0070021,9,0x9942e5e31807798fe80d541a94b3f0d71⟩,
⟨1318,0x4001820be05e82dc160021,58,0x66b8cbe2e8613988b3974c1b62582447d8dea2e523714b91171a2e282c2cba597442e125360a5b94ab2e821498b8308f91b6e237489c972c1e645af8b5590032ce03840b40967f2d0059f8b3e11b70abc293852f0e98275a47d098193c9225249e09e6135b13f81aa83529366⟩,
⟨2297,0x19ba12583801b607903b012406e02100c8050010005,32,0x8be2cf8613016c0a6030202b684a80ac6035010f8536295631d4a5b8cd9193835c466a95612c125ca4b910cd62e8646dc2af17132e1e5c24a6c0514⟩,
⟨2297,0xcdd092c46021d08003dc1c00db06c02dc0920370108064028008,22,0xba3874b1a4a4b009c18c9f11f2005c6fd86a529a85364b89970f2e1235c466a9743236e1578a6c0db7⟩,
⟨2878,0x1b23d37674446021d0fc04001f20f707903601700b703900e8032005,16,0xed003d86a5074b1a564e509601384270637306b10d9a1ae25620b949722⟩,
⟨3736,0x36fdb23d3767443f810007c036c15009b03c81d80b004901d0064014005,19,0x37a88ec8d581b6234543b40994131601983a58b482e4035886b895882c125ca4b910519⟩,
⟨2297,0xcdd092c46022510e87f02000f7070036c1b00be05c02dc1600910248084032014,38,0x73508d61e603a6026280d40a6c146464f8b3e11f236dc17496e0002e37ec3528c7513be33546cd0c9c05505c5066b966629a85584b94972219ac5d0c8db855e2e265c3cb8494d8⟩,
⟨2878,0x6d83500f605f02e016e0b00548258122087,4,0x24ea3b5875d0f30⟩,
⟨1334,0x33a224b0db06a01f00f607002f81700b7058024410e06002d0124032008,20,0x2e801d2c5a40b3e0968131406a05360a32327c00b8cd52ac25620b94972219ac5c4cb879709⟩,
⟨1334,0x66e849623011288743f81e0080036c1b00c805f02e016e0b00488084032014,36,0xf9e1dcc46995180e964d78a6012c0273814d847c82a816165c5066b0c9c19ae335465f06aa2ce00ba46fd86a52ccc5b8063a94d413be5d0c8db855e2e265c3cb8494d8⟩,
⟨2297,0xd3766e849621d078036c19807202c01400920370148084032014,26,0xd816b06742de42b1971a043e1f3c0290c750abc46dc4ef851405160ba408e80171bf61a943c297132e1e5c246b894d8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2297,0xd3766e849621d078036c1980b705401600a004901b8084032014,18,0x7a87682e5235506d38dac11f21d2c6b880171bf61a94a6a09df2e265c3cb8494d8⟩,
⟨2297,0x66e849621d078036c1980b705401600a004901b8084032014,22,0x4087882b660ca838c172904fc361cb91016b2e342de8b8a171111f20a2c17480171bf61a94a6c09df⟩,
⟨2297,0x66e849621d078036c1980c805b82a00b005001b8084032014,14,0x3e78da82e340a94b8a074b16162c3047c82e913be5c24a6c0514⟩,
⟨1334,0xcdd092c46022510e87f03c010006d832017c0b805b82c0130021,34,0x75f12e411f223c087a10fb21f42fe4666116622d0318029b174301a2476c8ec11d71f1213989139202236e157835516662d56005c6fd86a52e0652aca5b94d4⟩,
⟨2297,0x8c045222508003e41e40b805b82c0152087,9,0xe7625624e107d3174925c83cc0b3316e0⟩,
⟨3736,0x33a20c805b82a00b004801b80c0032005,9,0x17222e525c6807a97140e962c2c5861709⟩,
⟨5932,0x337410007b03a01b60d9064030417c0b70580260042019,66,0x4218b421b0a57e4b94955e2ac2035074c0bf92e263dd07b9970f1b001a04b84928c0be21a187370ee4098a3c9089c8f3429e83a44a85135e273e59c0b701639002e19f4335866718c04598a5594b711f245a0b5594d41bf61a94b3f84f611e0336c2808a5e0a6c5af8b4016eb2cfa5a04b3f167c245e14983551366⟩,
⟨5953,0x6eab3a219007903581a80b705802a014009104381900b4058024810407803801b80c003200a,34,0x1a78e8000362fe456780541810113cad884a809705618ac1821a0588096808e8d610f0e1d2c6b897112e285c68b8e8da72a565c88066801705165c4cb879709⟩,
⟨5956,0x66e83c019008003f81c20db06402dc1600a804f026010e08003b01900b004101f00f0070037018008403200a,40,0x179e2efc5061480192633305fc827c02d83024b8a0d082e2212a03a5821a142003d4b0e95b32ac237bcb94974105161a0474c12000be21a1834206aa295631d4a5b94d40a0213d80668017⟩,
⟨5963,0x669043a0e106d830417c0b704f8260082021,9,0x11bc1e4019fc9128eaf0d5459486fd86a5⟩,
⟨5953,0xcdd099c3fc1e00c804001f20e106d832017c0b705802a013c09804382000c805802080f8078038018008403200a,32,0x2e6e3330a6a93d229a44e1cba204c40e561d2c10d00f52ac25ca4ba086aa295631d4a5b94d424001a1028080cd0d0217c427b028b1d301a184780017⟩,
⟨5956,0xb703401940b4058028012407803801b8064010005,15,0x30902278bfc095012e0ad715ad043409f402900cd1a423474091816d⟩,
⟨3736,0xcdd04001b60d9064030417c0b70580260042019,72,0x98a086889c955e224e0084880034f23b03a006660bf92e883524b960f34270653d00b681231a4a5d0414586811d3017c44780cdb019a13d828096702de00ba4b269639002e31d433e866b0cce19b83380c6011f245a0a6a0dfb0d4a59fc34312000d085d2cb818a5e0a6c5af8b4016eb2cfa5a04b3e1166295652dcb55967e245e14983551366⟩,
⟨5932,0xf006d833819008003d81c20db06802f81780b805b82c014c0a004e824410e060,9,0xe6e1ee644e47489127220047606661200⟩,
⟨5953,0x19d10fe07b033810007083701a20bc054028013a09a04882000ca05802480dc060005,20,0x3a04f002f874b2e6e4f089799053069e44b423d103c220034846928d1d02462fe487d10f4⟩,
⟨5953,0x67443f81ec0ce04001f20e106d83441780a80500274122080032816009204101b80c0014005,16,0x2b0e56c8162013c0f0a1d2cb9b91cf2e824800b89970f2e1234745fc90fa⟩,
⟨5953,0x19d110e87f03d81e00ce06402000f9070836c1900be05e02e016e0b0054028013a09104382000ca06002c010406e030,27,0x57f041b079e2e52361cb91171a16f45c503a58b0b16185d0487a10fa17f25cb079a138329e83474692967005d2005ca6a1709⟩,
⟨5956,0x19d1078032015006402400dc060005,14,0xac406ad2e52361cb910d092e340474b8a074b1ae22c2c5861709⟩,
⟨5964,0x34da0f006402000d4058028012408203701800a4014005,14,0x42181331b4e57e0ad897292b08561818382c605901e14b89970f⟩,
⟨5965,0x67443f81f808003e41ec0e106e03441900bc05b82a012208003501900b004101b80c0014005,16,0x2a083454b8d13bf270c3588b8a17372e245c443a5974c2e122fe4ba210fa⟩,
⟨5965,0xce888c03f81f808003e41ec0e106e03441900bc05c02dc15009104001900b004101b80c0014005,10,0xb910a932e344e7cb8a172d2e221cac6b8974d⟩,
⟨5966,0x1a6f07f03c019c08002800f806001f,8,0x2e4437bcb8d0611177e5c504129711⟩,
⟨5965,0x19d111807f03f010007c83841b80d106402f01700b7054024410006402c010407c037018007c014005,11,0x5d303a58d712e9c4e1cba6974421ec43e85fc9709⟩,
⟨5967,0xd6483f810006e03501900bc03e01c00a4048008,4,0x4c05c88684971a⟩,
⟨5968,0x7203501900a004f026812406e02900a0030010005,6,0x67e801e04dc05ac00e811d⟩,
⟨5967,0x69b41fc0ce066032010006e03501900bc03e01e00e006e02900a0030010005,11,0x5d405880b0b16f22ef8b8a174f08b40474b89970f⟩,
⟨5968,0xce883f819c0cc06402a010006e03501900bc05801f00f007003700a0030010005,16,0x2b665ca413e1722162005acb8d0b7a177e5c506840b0c2e221d2cba79709⟩,
⟨3736,0x66e82000db06c83201820be05b82c0130021,79,0x5c68b8a17222e22281c6b897501b000ad883f8f731b6e3a24b9610031d4e4d44893847a2200414c82a034f29004760a690c931d003330ba6974111e0336c2fb05f70be213a474c12000d0c1a10ba588f922cc45a0630167f2ce00ba4b5596e02c9a5b1cb1c80171bf61a94b8194ab296e535033e866b0cce19b83380a5e0a6c5af8b4016eb2cfa5a04b3f167c245e14983551366⟩,
⟨5932,0xce88780320100070836c1b00c8058027412208704001ac060021,20,0xd3406045bd0bf119903aa487d0d87106657f0ae017292e445c68b8a0b0c2e2235c43550017⟩,
⟨5953,0x69bc43a1fc0fc0780320100070836c1b00c806082f016e0b0050027412208704001a8070030,21,0x105402f43a0066417371bd435289b613801b8a5c88b8d171412fe2c306d21711002e31d4a6a1200⟩,
⟨5965,0x337409e04c0184082021,4,0x9d217c428085f6⟩,
⟨5932,0xce884001fc0fc07a03841b60d806883381900c105f02e816e0b0052027412208d02080dc042014,51,0x5c88b8d083d2e285d10585830700be1e7cb9c139c08b4544408e94780e9641fc75d0ea725d0412c82990fa2e825cb0b6602e92ccc5b80b3f16eb2cfa58e4b5f1680002e37ecb3e122f0a4c1aa89b306a50cfa19ac333866e2e265c3cb848bf9⟩,
⟨5932,0x66e82000e106d83201820be05b82c0130021,41,0x5f10bee1a04b96135127864498896912708f45200a6994d2207844004780cc8199a32f866d974d24001a18342174b2c9a5c0c52f05362d7c5a00b75967d2d0259f8b3e122f0a4c1aa89b30e98⟩,
⟨5953,0x36a1b23d3767443500f005c02dc16009104382000e404d02480dc06000a,17,0x126e1d743cc068a874b10602ce81640d871ae25c4cb8797092b1057f0b949722⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5963,0x36a1af5ce886a01c00b805b82c01220870320180092037,13,0xeba1e6049b83a58d152e8e005c6b88cd519ac5c4cb879709⟩,
⟨5968,0x358e0e004001e40d406002d0124082037,3,0x2c884880cd6⟩,
⟨5969,0x6c8f4dd9d111807e02000f9079036016e04902080dc06000a,8,0x58835243a5938025805620b949722⟩,
⟨5970,0x2300fc04001e40e006c032016e09804382000c005a02080dc06000a,15,0x3714ba8975019ac5c4c585970f1ae25c24b81171409d2335c66a8520⟩,
⟨1334,0x337410006d83201820be05b82c0130021,34,0x1e70eaf09ce5d3428083f02ea423c0a76972c1d30199c33e8a5e0a6c535063a96812ca40ba46fd967c0d4a5b80b3f16eb2cfa5af8b40122f0a4c1aa89b31703⟩,
⟨3736,0xd91e9bb3a22300fc04001e40d805b82000c204902080dc06000a,4,0x1b8a5d444888d71⟩,
⟨5932,0xd91eb274dd9d111806a01f00f206402dc16009104381840b4041,6,0x75f172f1a922a086e28d71⟩,
⟨3736,0x1b23d3767444601f80db06a02000f206d03601900be05b82c012c09104382000c205a02080dc06000a,13,0xd252e8853e4a8c0edc25804df4b96171416163a6000b9709⟩,
⟨5932,0x6c8f4df9d112508c03f81fa0fc06d82000f907903681b00be05d02dc14c09604382000c204902080dc06000a,17,0x840162e4eac6f7872b1b0e4e1ca86172d2a30352489d8edc25804df4b911712⟩,
⟨3736,0xd91e7444ce24a11808743f81f80d404001e40da06c032017c0ba05c02dc1600a604b024410e0800308168082030,18,0x75d0ed50e5624a00a009101b8a5cb05920b0c1d305ca4b9116702dc80ba400b88f0⟩,
⟨5932,0x11808743500f807902f81700b705802a414c096048823810e037,10,0xa59950f12ba3b5459f0ebe1cd43ae8b3816d8⟩,
⟨5931,0x6c8b3a223010e86a01f00f206402f81700b7058029812c091047021c10005a02c010406e030,17,0x160612785614b95813216901d2cb9600172e265c3c58597091ae25c44b8a171a⟩,
⟨3736,0xce8899c49423010e87f03f01a808003c81b40d806402f81740b805b82c014c096048823810e0800308168082030,22,0x58b83072e981d2ca8c0d4925804df4b958b251ae22c2cb8897142e343a60174801711e05c4cb879709⟩,
⟨5931,0x46022510e84001f20f206f83681b00be05e02e016e0a604e825810e037,13,0x11252208525c93e94b92a3625c8a7c913b1db84df4b3816e0⟩,
⟨5971,0x22510e83dc1e80f206f83681780b805b829013a037,5,0x1125292e4410a5c8972⟩,
⟨5972,0x8a443a19007883b01d20be05e02e81600a60520244118021,8,0x1d7852448018e8020841aa86fd86a5⟩,
⟨5944,0xdd4e74446022d114889443a1fc08003c81d20e606f83681b00c805f02f01740b805b82c014809d04d825812208e04001840b603c01c00dc060021,54,0x4f306922c2237a46f704781252560cac4173803f204746af82b60e9635c40d90956284e3b1488993c0200641788299754224e44e4ba994132a08541869294f92ce00ba400d00172e2c5c4cb87970918de352495396c22e585cac75396390d5459986fd86a5⟩,
⟨5944,0x6ea73a223011688a444a21d0fe04001e40e906f83681b00c805f02f01740b805b82c014809d04d825812208e04001840b603c01c00dc060021,17,0x14901d004108829900620fc5ce095396c22e585cac75396390d5459986fd86a5⟩,
⟨5944,0x37539d111808b445222510e87f02000f2074837c1b40d806402f81780ba05c02dc16009d04d825812208e04001840b603c01c00dc060021,12,0x2a1e53d089c927d24ea5ce0b380ea71bf61a94b1c86aa⟩,
⟨5971,0x1ba9d3767441f80f8078039c1900a802d81040700370180028010005,14,0x54216111bd23448ac1958803f20c1cb97874b1ae25c4cb879709⟩,
⟨5971,0x37539d111288843e01b608003e01d00e706a832017c0bc05c02dc1600a8053029414009d04b024411c08704001840b604101c00dc06000a,35,0x1c9859e87a314d22a14615095616185c44ba991f8191640e815b11ec20a606c899f12652856544476d0d392a065934b75801a002e31bc61b927f224c49ac89c9275⟩,
⟨5971,0x37539d1118089444221d0f804001f00f2074037c1b40c805f02f01740b805b82c014c0a504e825812208e04001840b604101c00dc060021,18,0x83f94e61fe85394a7c9753292e52e489c92750d5459c0b6c02e92e5859986fd86a5⟩,
⟨5972,0xd3783f81f80f80400124082037,6,0x6e2971a14d25c504ab1711⟩,
⟨5973,0x33a22290e806401f00e5070037c1900bc05802b41500a4050027c13a09104382000c204101c00dc06000a,25,0x15fb2b0e20980fc83072e5e1d2c6b8975424425d10a1682b626164c309830d7b1ec03a008211053002e5c247438d25⟩,
⟨5974,0x33a221d0fe04001fc0fa07c03c81e00ef073037c1b40c805802a014c0a004f827412c09104382000c806102080e006e030,26,0xafd958710542c5c0fc83072e5e1d2c6b89754056c47f80d79497284a51ec90f14782e885b30174801a002e5c247438d80⟩,
⟨5967,0x6ea74dd9d107f03f01f00ce066032015008003701b00c805e02d80f807803801b80c806002e0060028010005,15,0xb5444c03111bd25610ac1958808f007e408e974f2e5e1d2c6b89709⟩,
⟨5967,0x6ea73a2267118089443a1fc0ee067032010007f03e01e40e807303801b40c805f02f01700b705802bc1480a004f827412208704001840b604101f00f0070030,48,0x2ea82c30ba7834f1af60ad881d1261036451889fe1427294e51dc9e313241d525d58456935e224e44e4a7293aa2ce05ad4b6c16e405d25a1000d001719263a14b9608f02ccc3494a7c880c1b0041fc75391bb20e63a1cb290ee0⟩,
⟨5974,0x1a6f07e03e010006102b0124082037,6,0x4888dc52e345c506151711⟩,
⟨5967,0x6ea73a226711808a444a22110e874032010007c03c81d00e607003681900be05e02e016e0b004f8274122080030816c08203e01e00e0060021,51,0x57ecac3882a162e07e4183972f0e9635c4bab02b603645d10a0c11fe29ce3b14910922420f25d3c6c0107f20065d5469294f92d100ba4b2696b02dd6006800b9709186e5cb0b3317531d4e46ec8398e850d5459487438ee01bf61a9447816d5⟩,
⟨5973,0x8743a019007803801be0c805802981400960488238110087,7,0x50b4a110f7103603dcc00d0017⟩,
⟨5974,0x1a6ece883e01e00e706402a010007203081580700370180028010005,17,0x13d1b882c2cb9497141a245620b8d01f92e745cbc3a58d712e2c5c4cb879709⟩,
⟨5974,0x33a221d0e806401f00f007383801be0c805802a014c0a004b024411c08704001c80c205602080e006e030,14,0x41417291b8a361cb91171a2e282c30b889756056c5d541748017⟩,
⟨3736,0x6ea73a224a11808b445222511088742000f207003681b00c805f02f01700b7058027c13a091040018408203e01e00e0060021,43,0x4de473b147726d0524c87b930f1ec03a008211053200c41f8bab174f2ea65ce0b96172b186e31bc74c16b52dc85bc0b3316e02dd65a9cb6a88f029da3a1475391bb20e63a1cb290ee01bf61a94b1c86aa⟩,
⟨5931,0x10e83cc1b40be05c02dc14c096,3,0x44e8a5e94af⟩,
⟨5944,0x11487781e20ef070037c1b40d605b82bc122087,3,0x51dc9920ec5⟩,
⟨2972,0xd37899c4940fc07483941980bc,3,0x2de85ce1711⟩,
⟨2972,0x19d113389284601fc0fc04001fe0f907a03c81e00ef06f83701980c805e02e016e0af05402000c205802080c0014005,17,0xb172e980c1c3a58d7117385d106a48d2527884e7ca7c94e7270e4c9c4781709⟩,
⟨5964,0x34dd9d10780320150080030816009204101b80c0014005,9,0xb172e980c1c3c2874b1ae25c4cb879709⟩,
⟨2972,0x337424a11808b445222511088742000e006d032017c0bc05c02dc160098040018408203e01e00e0060021,65,0x32a04e2361c0b5971a16f45c505f88da42e225d30ba20d2529f24c8ca3b8b9c056c5d54b9c107f2006414c82a034f207c52a0a5808f922cc45a4a5a0c601d305cac75391bb20e63a1474383ce1dc0139cba686a40cee14041f806aa2ca45ad417496ab2dc05934b7596392d4e005c6fd86a52e065c6047814ed⟩,
⟨3736,0x67441e00e006402a00c003801b80c0014005,13,0x173a19ac327002f971316165c3c3a58d712e123354b8a0cd7⟩,
⟨5944,0x6c8f5900f006602a0100072035016009203801b80c0014008,7,0x5c3c5bc874d16245ce81388d87⟩,
⟨5944,0x1e00e006602a010007203501800b004901c00dc0600190060028010005,12,0x360474186074d02d65c3c5bd971319ac5ce066b80cd⟩,
⟨5964,0x1c00cc06402a00e606000a0030010005,7,0xa8b948b7b2e265c8864e0c9d⟩,
⟨5944,0x8741e00e0066032016e0a804c02000c005802080f00700370180084018008,20,0x2e525d0807a811d028e1cb46990d1d2e705d30ba40cd5019a13a4b810e9805d2005c6fd86a5⟩,
⟨5944,0x21d0ce03c01c00dc06a83201780b70540260122080030016008203c01c00dc060021,19,0x2c2c3a6805d05125ce082a034f207c1a1427497021d301aa817480171bf61a94b8a0cd7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5944,0x337424a118089444221d0f804001f20f207003681b20d606402f81780b805b82c015009804882000c004101e00e0060021,42,0x7e1903d0d0806c8ba30e8926405060a3b931521ee4cf899b926b220825c84b4096f270e4e109d015182e7052a089594b0292e1aa8b2916462d105ad4b6616e02c9a006800b8dfb0d4a23c0a768c60⟩,
⟨5954,0x21d07c83d41e40d705f02e016e087,5,0x14f41e9254289af1670⟩,
⟨5944,0x19ba12508c044a22110e87c02000f907903801b40d906402f81780b805b82c015009804882000c004101e00e0060021,19,0x41e833f06861d304e80ba114b629683b8cb9c06aa2ca40ba4b7000171bf61a9447814ed⟩,
⟨3736,0x66e8494230114889444221d08003e41e40e006d032017c0bc05c02dc16009804882000c004101e00e0060021,15,0x3a60b81151809d24df4290173811f20ba4b6a80171bf61a9447814ed⟩,
⟨3736,0x19ba08003c81c00c806082f816e0b004c0244082021,73,0xf7116f23a44ba092751b6e4b8475f0e6a1d743cd04d1074b29e8582459a813b1a4a3488b94974b1b8a5c886068cd62e263588585970f1ae25c24b810d9a09d230dc6108c6f0a405d488b48e982ce00ba4b3316ab2dc058e400b8dfb0d4a23c0a768cd52e28335c5ce06700cdc199c3358ab30cfa14d8b40967f2d0059f4b3f167c245e1aa82931366⟩,
⟨5944,0xec03cc1c00c804c021c0c0041,10,0xb81170909d25c3c290171322cc334ca5e94af⟩,
⟨5953,0x1b230fe04001aa0bc04e82000f207203881a80d004901c00dc060011,10,0x9e10d7b296247f4418880d085057f0b949722⟩,
⟨3870,0xd9187041e40f105f02e016e0b0054827c13a021,17,0x1006237641f873412821e3c4a0c7d312e10d5459fcb33167e1e6037ecb3e06a5⟩,
⟨5954,0x1b50d9188741ce0d806b82dc13e08703c81c40d4037,9,0x12241bde45084a78f5626f234e47701722⟩,
⟨5953,0x33481c108003801b40d806402f81780b805b82c013e09804802000c004101c00dc060021,59,0x41e47340def1f3e24909370d2b29f25d08a4e17411aa83c78798074b015c2cbc48803ce1b8a139cba885202ea41aa8b40965205d25998b7016eb2cfa005c33f8b0b2e28335c77017201ac4366864e17382d5659f86fd967c0d4a35c466a95882c3a5ca4b910cd62e265c3cb8486a8⟩,
⟨2972,0x66e82000e0064030417c0b70580260082021,52,0x1a061e0c09c01320e9623e48b497412b105ca4b910cd619385c4c585970f0be235c4b8485f70d501a0474c17382e28335c66a8b9c11e053b4b3e96802cfe5a04b55967e002e37ecb3e122f0a4c1aa89b306a52e0614d833e8ab30cd6199c3370670⟩,
⟨3736,0x3647a6ece888c045222510e84001f20f207083681900c105f02dc160096043810406e030,14,0x692974429f2546076e13742ea2530447c93662ce00ba4b700017⟩,
⟨5944,0x6c8f4dd9d107c032016e0a804000e006e030,11,0x340c3ae875a13421d2cb978d712c125ca4b910dc5⟩,
⟨2458,0x1b23d36832010007903501980c8038,10,0x5978b0b13342684b8a0d031a125824b949722⟩,
⟨5953,0x36479a411808943f810007903841780b805802a414c09804382000f206702080e006e021,17,0x1204278419fc4d18eba1a925418937150c250653e46cd09511a7234dcb331722⟩,
⟨5954,0x1b7dd6386782000f807903841820bc05b82c01520a004f821c0ee037,6,0x73410781c8c256c6db8ee0⟩,
⟨2458,0xd91e9bb3a39ba08003c81900c105f02dc16009f04c010406e021,47,0x19fc78f0ebe1b0e352454a09a22e8435886cd0d2113343498ba08f302e70371474c0ee02cfe5a04b290dfb2cf81a94b33167e2dd659f491785260d544d98b8185360cfa19ac3338b9c2e265c3cb848d712e425824b949722⟩,
⟨3736,0x67441e40f006401e40d4069,5,0x1714161634fc5a31709⟩,
⟨3870,0xe004001820be05c02dc160021,3,0x48bc29306aa⟩,
⟨5953,0x3374190078838415a09e04c021c082021,6,0x2f885f70d023aac3421703⟩,
⟨5954,0x1a6d07983200f2069,8,0x1a1a2cd459b8b0b2e2854c8b89970f⟩,
⟨5960,0x35921c107b03b81d00e705c02c015208a,7,0x392c73b16661bf659fcb3f167c⟩,
⟨5963,0x1b50d9183841be09f03c81c4082037,8,0x1bde249c9140c932c125874b949722⟩,
⟨5964,0x364623108003c81e20c105f02a4140087,8,0x24f03ca091792e1256a4b14b349681⟩,
⟨5967,0x49419a06d030417a09b,3,0x46e89d691f4⟩,
⟨5969,0x11883781b00be050027c132087,6,0x734107a1c6c3b74b229657⟩,
⟨5970,0x6781bc0be050027c112087,3,0x41e87340e6e⟩,
⟨5971,0x35360f006701840a2011,5,0x171a177c361c2170430⟩,
⟨5974,0xdeb816007002000e8068032005,6,0x2b82f9007c55b8ab080ce⟩,
⟨5975,0x3b00f8070036c1b20c8,3,0x50b8a5b94ab⟩,
⟨5976,0xda76c842f00790308124082037,2,0x4988a8c⟩,
⟨5977,0x7f02000fd07d03c41b80cd,2,0xa6e1476⟩,
⟨165,0x34dd9d1cbb044013c09c048018409203a0180080022005,2,0x21380a5⟩,
⟨5978,0x34dc14006001c40c204101800b0038018,15,0x18ec2fd174d098e1eec8f491b70abc4f9054584e909a25c0cb830ce4⟩,
⟨5979,0x66ec1f20e806c02a410e08003881bc0da0680330140074030,25,0x16e1251a4e64a89953e1eaa37bc5df880b100c1ed0798883d0fbe34ac6840d702e0e5c88b8d17142e225c186c012c6⟩,
⟨5980,0x12585c00e206102c8124082021,66,0x9c88e532a7c4d946f50b630fc637bc5e087b41a2a34cc5e708081a2e5d6c9630d5b1cd41d240991588136c5ca442108431b8a5c88429971a0b26161063a9714167a2c906d217111c020060b838d702e0c0f38b7f84c709982cc88db855e15162c5c6300b2d2e265c3cb84970209d214a067206a50d2c0fc02e385f6⟩,
⟨5980,0xd37892c2e00710308164092041,11,0x5d7032c8a8b162e2c90af197292e445c68b8a1711⟩,
⟨5981,0xda86c8c1f20f207603a01b00c105b82a414c08003781a00ce06102d814009203e,20,0x4f22b5815b125d1f405b7c9c892bf2a1449b85028d151a682bb068b8c75258c56ccb949722⟩,
⟨5981,0xcdd89281d00a904381c40de06d03401840b80590248104060021,47,0x4aa4801931b27224a1491493f30e3a27789c209e82eb634acbae8f3026ca53b4338066e0d2c1aa85458b1718c01eb081895312e0e5c4cb8797092e0413a42940ce418ea2c906bd9722258c3714b8d17142e225c1859693e4⟩,
⟨5982,0x19bb11488843500f907403601820a904382000e206f03681a80d00660280104060020,24,0x1cec4e1070c87b00e3a18904ef08000fbe5d6c6958d080f5840c4b838d80258c5688b9497222e345c50b889706⟩,
⟨5982,0x337624a07c83c81d00da06c02a410007103781b40d40680280104060020,36,0x278a4ed46f507e30f682aac38e8fff1fe649b86f78d151a66202068b975e2dd65b80b7096df1c004e4496112d40c7c1eb081897071af65c88b8d17142e225c1896313e4⟩,
⟨5981,0x337617005481c40d406102c8124082030,41,0xa0626fa5b787000dfb26ca5d74a7686700d241a58baf13e42eb8356c6e297222e34210863a97142a6220c859e8b241b485c44b8390312e0c2a2c58b8c60165a5c4cb8797092e0413a42940ce4⟩,
⟨5982,0x6b1c10007103701a80a004902080c0052005,6,0xafd9587108604e43c28d93⟩,
⟨5983,0x1b4ed90899c1e00e806403041520a004f824410e061,16,0x2eaa3a14b5396392ca459a0b320fac1e603b8090b0cfa26ca3a1c73510d9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5984,0x1a6ece883e41e40e807082fc1520a004f8274122088,17,0x103c240046f0b269053273a59949740fad242648608fa12c521b24fb49f211e9⟩,
⟨5983,0x1baad3767441e00c8054828013e09d048821c0f0061,28,0x1d7e53f8b33126e2cfc3e6c917976027da53b4baf875f1b885c588fa12c51cd443649f211e92a605c886b097172e265c3cb848d71⟩,
⟨5982,0xd3701c40dc0680308124082021,48,0x116a30dc0a48c4314f05d605968a652ebe3584b8b97222c0a57f4b9495f82bec57f04218b4a1b261aa8b8b03ce07e038043a5975e0cce4f908f486772e9a0060b7f84e72e065c1828086a51ae25c4cb879709162e2a2c3520ce4⟩,
⟨5983,0x21d05f02b01520a704f827411c021,8,0x237641cc7fc0ee20d5459486fd86a5⟩,
⟨5984,0x3a01820bd0548244110021,13,0xe272c7258a86fd96682cca59907d086aa0d4a4b1486c9278⟩,
⟨5985,0x1820ba05602a414809c048822010c021,11,0x42607cf90051ed259906fe8dfb0d541a9496290d9⟩,
⟨5986,0x8741820ba05602a414809c04d8244110021,13,0x162a2cca3d9c7cf8f9a1d123fe080186aa0d4a4b1486c9761⟩,
⟨5985,0x1820ba05602a414809c04d8244110021,9,0xe8f1f3e3da4b3217622ec21aa896290d9⟩,
⟨5986,0x1a6fcbb86681c00ba04f0270136021,2,0x8dc06a9⟩,
⟨5987,0xda86c8c4602200d403c817c0b805802bc1520a605202381000720350184092008,17,0xaed05042c5c6958c43165a361ca868d5b25be352484012522b665824b949722⟩,
⟨5988,0x69bf2ee24b04c02000e206a030812403c008,17,0x528098c16382ec81fb167a2c5c8db8cf905c01578af197292e445c68b8a1711⟩,
⟨5985,0x80830417c0bd05482440c2021,60,0x188634e059b8b2d1bde37149f913f01ab05d9069592922ec6422c30d97622c125ca4b9117202e345c50a988b0c2e243690b8897071ae05c1835197132dfe4014b2416642e1e38007008dfd1bf837ec70c0fc71cd43f3015b176119f246dc52f0ab1275a47d098192780d4a4b1486c8df5⟩,
⟨5987,0x69bc2020f10608184092041,10,0x5310b2d1b8a4fc49f80da42e445c68b8a1711⟩,
⟨5981,0x34df9bb080830417c0a904882240c2021,26,0x139175d162e361cbb18667149459f06fd8b0c1cd43f3015b06aa0d4a4b1486c8df52ec257f0b9497222e345c50b888d70⟩,
⟨5987,0x1a6fcdd84041820710308124082021,18,0x6f7884027e84fcc6ae88280cce37d4b9097292e445c68b8a17112e082c5c59e8d70⟩,
⟨5989,0xd64838010007903401840b00540280124036005,11,0x300c5748c4302e81638ad995e32c125ca4b91171a⟩,
⟨5989,0x6b241c008003c81a00c20540280124036005,2,0x5969765⟩,
⟨5990,0xd37e6ec2020c105f02a413e0910388184092021,38,0xbb281861ab63dc470c8e87002e58e4b330dfb0b2e5a00b3e967e2cf833e48db855e14942978bb18b3d162e1aa835292c521b237d4bb08da42a645ca4b91171a2e285c446b8175d⟩,
⟨3617,0x1a6f064830415209104402000f20710308140082021,20,0x1bec38846300a7b10921aa896290d92e2454c8afe16092e525c88b8d17142e2233905598667⟩,
⟨3617,0x6d434df9d108083c01920c1054824411006a0308140082021,26,0x5e60825177e3ad87d48e0726ca37bca7693f427da357471086aa21b237d4a9917212e44361cb8d17142e222acc3380667⟩,
⟨5990,0x69bf376101078030417c0a904f82440c2021,29,0xf731f5242309b28bbf29da2f143488bf91c422acc5250ffa16185d986c386aa0d4a4b1486c97612e3454c8b8a17112e0835c0b83975d⟩,
⟨5991,0x6b242020f10608184082021,14,0x6248904122823c0a7686700cdc2accb9113ec27e237149f8171a⟩,
⟨5981,0x34df9bb080830417c0a904f82440c2021,24,0x1c3259986fd85972cfa59f8b3e11b70abc292852f176725c25d98bae86aa0d4a4b1486c97612e3454c8b8a1711⟩,
⟨5990,0x34de24b080830417c0a904f82440c2021,39,0x5d940c30dc517f24b8c6a48f711ee638647438e6a002e2c30b1c96661bf63fe8b40167d2cfc59f0525059719f22acc8db855e0d541a9496290d91bea5d84a9917292e445c68b8a1711⟩,
⟨5992,0x34de0e905c02c01520870388184082030,18,0xb3212cf1e7a2c304140d621b8a212c9730d492e2454c8afe17292e445c68b8a1711⟩,
⟨5981,0x1a6f080830417c0a904f82440c2021,50,0xbaa8e851dc038849b28d622ebe53b4423105319e42fe47b00f732d4e58e4b2916682cc8392cbb40e871cd43804b7f84e709a21a906720d872ece199c28085c714bc5d98b81975d2bf85ca4b91171a2e285c48b8886aa0d4a4b1486c8df5⟩,
⟨3459,0xd91892835210106082f815209f048821c0c2021,40,0x1b0638b47770a7d1b8a5d54a7513f527e84fc8a3b9422284e06c0b958eaf1d0a3cc0770136529da33c87b996a72c725ad4b2916682cc81aa896290d91bea5c18bae8a5e1cd43a1c00d0017⟩,
⟨3629,0x6c8c4941a808083a01820a9048821c0c2021,18,0x6e2899c27da1a589f614ed29f64d949370f301d7e3ca07d312c521b219ac52f0e6a⟩,
⟨5973,0xd9184041e00e10608184082021,6,0x53e8dc527dc4fb434b0df5⟩,
⟨5983,0x364610107803040f2068030810406e021,18,0x4be0d2612b220f86f793f5101a1a344a08df52c1219ac4258d870cce57f0b949722⟩,
⟨5983,0x6c8f4dc24a08083c01d20c10548184042005,33,0xd0d1a665d780a60def1bd42c00a6493f427e64b949688d5d2ebe4d9447814ed2eaa5c4cb8797090d48212c6720d871bea5c84afe17292e44199c52f0d49⟩,
⟨3459,0x6c8c49410106082f815209f048821c0c2021,16,0x11e02554a768dc527e24fc89f613f02ebe35247168d83002e37d4bae9722⟩,
⟨1685,0x364624a080830417c0a904f82440c2021,29,0x114a11d43dfc47a0d871f8e447c34a8ce42e0416d427397002dfe59006b40e011bf6360c33585010b8e297835506a5258a5c0cb83175d⟩,
⟨1685,0x1b23080830417c0a904f82440c2021,62,0xb8a0b0b1806307061a8b2d0b2637144a10dd31ff44b944751709291a458c352105117bc33907710d8726ca3e7ca490bf91a923af49360f601ee23dcc70c8f671d0e39a8b1c962a2ccc37ecb40167d2cfc59f05250597244e47a455991b70abc1a54afe17292e441aa835292c521b237d4bb0975d⟩,
⟨3459,0xdd485e41fc08003901c40d4064030815c06e02f,8,0x120c1ff86998cfd2c2e37b8b019609⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3459,0x24b080830417c0a904f82440c2021,85,0x9060ffc58744040def2e5234286e2093c1b0624fc618971616465c4c584970f0f6a23a8b8497180d484484a4e1103243a54186928c671ff44b8ca7a05880b2635986cf14eb2a5c374ca32948d20a23cc4771135226ca3e7ca490d491d7a49b03f28f601ee23dcc70c8f671d0e39a8b5396392c5459986fd96812d0059f4b3f167c1494165c91391e919f22acc8db855e0d541a9496290d91bea5d84bae8695⟩,
⟨3629,0x2020e106082f815209f04881c40c2021,48,0x25d049b08418f9f1b0046ec771175e20fa41e859d96662ca42c2cb1c96372c6a39dc7568cf219f04fb435512c521b25c50b8d06771ae239a87438e012dfe139c2808a5e1b065c0cb83175d0d4a54c0b89970f2e121a906720695⟩,
⟨4637,0xb705802b41520a004e824411c087,6,0xb1c8f602cd0414c75e8e6a⟩,
⟨5982,0x10e84041c00c105f02dc1600ac053027c13a091044021c042006,17,0x147729d0509483f90032376509c8398eaf20f406c0b5a96520d541a947438ee0⟩,
⟨5983,0x8083c81e00ef07483901be0d1,6,0xb66947829ea5434a3d94e8⟩,
⟨5990,0xd403c81dc0c105f02dc15e0a904b024411c087,13,0x150f167c53e4b39908421043e989370f9f258a43647350f30⟩,
⟨5983,0x10107903c01de0e9072034417c0b7050027c11c087,5,0x16531d0a53d4baf950d⟩,
⟨3629,0x10106082f815209f04881c40c2021,49,0x1429036453d4b2a165320e646ec97417662ebe49b87cf8fa61ee65990b1a975e243a3cc0770136529da38b4a980e871cd40068b898e0100305c3cb7f970909ce19dc3520ce41b261aa835292c521b25c0cb83175d0d2a140452f0d83⟩,
⟨2878,0xd403d818c0c105f02dc1520a604f824411c087,9,0x167403682cf800d0ee01cd4005c96290d9⟩,
⟨5976,0x1ac7d4e69b83500f207803a41ce0c105f02dc1520a604f824411c0720380184082037,16,0x2eb035505858d681c302cf86cb12de2852543c9668d862e2c5824b948d85⟩,
⟨5982,0x19a40d403041520a60520244114018,8,0x2dfe139c7008fc71d743e7c96290d9⟩,
⟨5976,0x1b22d3706a01e40f007483901820be05b82a414c09f04882381140860380184082037,9,0xda62eb05c4ca7c170f1bfe3860b8a171a⟩,
⟨2878,0xd403a41ce0c105f02dc1520a604f824411c087,3,0x2cf8a14950f⟩,
⟨4055,0x6a02020f207483441820be054829813e091047018406e021,31,0x5060a13941d28443a140d896892ca653d459f001a1dc0005cbac0fd729241aa834a8e2d24dc5d782808a5e2e065c18bae86a526ca53b46790d83⟩,
⟨5976,0x33480a90488228112018,5,0x16ff09ce38047e38e6a⟩,
⟨5983,0x1a8080830417c0a9053027c12208e043018406e021,20,0x1fae54c07b997132c6a5c3c6fd8e180d541a547d317580a0229786c197032e0c5d7435290d9⟩,
⟨2878,0x1a808083c81820be054829813e091047018406e021,35,0x24fc6b897090d2c1a90a768edd26ca06bc59f142929e858e8b1a8f731fae1aa86fa86951c5a3e98bac10d924dc5d782808a5e1b065c0cb83175d0d4a006800b975f⟩,
⟨1685,0xd404041820be054829813e091047018406e021,25,0x14ed19e44d947408eee1dba1a90b84970f2e2654c0a968b3e2ebe5d7835506a521b25c0cb83175d0d2a140452f0d83⟩,
⟨1685,0x4041820be054829813e091047018406e021,49,0x121d1d2819dc352135e28383bb8792142d29d44fc889d1477284e508883981b01d5e3a14770136529da33c800d0f601ee23dcc00b96a72c7237ecb5a96702ca459a4b3416640d2a1aa896290d92eb0140452f0d832e065c18bae86a5⟩,
⟨2878,0x125040417c0b0054829c14009f048823810e061,10,0xb29163520f43ab46790cf829da4d947980ee2⟩,
⟨1685,0x2020c105f02a413e091047018406e021,27,0x45647bf94ed223e33c82da84e71ee65bfcb2016351c0237ec59f06950d544b1486c85c72eb0140452f0d832e065c18bae86a5⟩,
⟨2878,0x19a4125040417009f04402180c2021,18,0x9b294ed229433d47bf8f81223e16d427396ff2c8038046fd86aa0d4a171c2808a5e⟩,
⟨1685,0x80830417c0a904f82440c2021,29,0x6a411d438ec74316662c845948b1b96351ee633d46790cf829da23c034a8e87167c5d602808a5e1b065c0cb83175d0d541a9496290d9⟩,
⟨2878,0x99849410106082a413c091047021c0c2021,19,0x5d34b830e3b2e225998b2117142c6e5c687b9975519ea33c89f614ed14bc1aa886c8e6a⟩,
⟨3459,0x19ba12588743500f206082f81740a904f026012208e0468220042018,14,0xa7a0a3124dc41fcbaf10031ff0414c27206aa0d4a43645599703⟩,
⟨3459,0xd9166e849623010e86a01d20cc06082f815209e04c024411c08d04381840a0021,34,0x36a0f9f003e3fe0ad7105304fa46e014585052e8603346c1816b16f22c24a98171a0d4a4b1486c8e6a00da005c2af11b72c8c0d3cb89970f2e121a903510d49⟩,
⟨3629,0xd91899849621d0d403441980c105f02e81600ac0548238110021,14,0xa97146529f65258518926e20fe3e7c8018ff80d541a949628ab3⟩,
⟨3459,0xcdd099849623011088743500d1066030417c0a904f026012208e046821c0c2021,16,0x2e8646e027210531c5a360c70c86a20d4a4b1486c8e6a0abc46dcb230bf9⟩,
⟨3459,0x9982020c105f02a4130091047021c0c2021,45,0x1765030c5ca46a4875e2e442c30725971a1ff45c50a9897112e0e5c186c197132e1e5c2435206a51bea005c2af0cf92cf859f4b4096662cfc3dc47b00bf91ee658e4b400a4a15662cf834a92c52ec2436473506aa⟩,
⟨2878,0x4cc10106082f8152091047021c0c2021,45,0x14f4146249b883f8f9f20063fe082991b8075043c8bab8d87286c5324a490e3b1dec33886c18f601ee23dccb1c96ab2ccc5908b2316802cfc59f05250cf9156646dc59f06aa0d4a10dc96290d91bea5d8434a8e6a⟩,
⟨3459,0x12583801820be05e02dc152091047021c06e021,38,0xa4c0ee3221c5cb08b4905e240449e8893127f25c63d9c7cf8fab1c9058a877996ab2d0859987b00f711ff45a04b3e967e2cf828cc5290a4a156646dc35506a5258a43647350f30⟩,
⟨3629,0x674737610106082a412208e0438184082021,20,0x17f2388473b8b0c2ec6361cbb3971a2e2854c4b8897071ae05c1835506a51cd45c4cb879709⟩,
⟨1685,0x10106082f8152091047021c0c2021,20,0xb6e3a6471c05f12e9a38b42f985f60b8e29786c18cfa26ca23c059f06aa21b25d8434a8e6a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2878,0x33a224a0cc840419c0c105802a414c099044021c0c2021,31,0x23a849f9530104a31e46c2975527de4fb8348869c0d2c1a689f614ed1f4c4d94b338e382c8a590cb2006aa1bea19c03338a5e2e265c3cb848ce4⟩,
⟨2878,0x49410106703041600a90530278132096044021c0c2021,18,0x6c397672e345c50b8897060be216dc88f8f7f167c339035512c50b8e17cc2fb0a5e⟩,
⟨2878,0x24a0808304152091047821c0c2021,24,0x1c422c305e297631b0e5d9cb8d0bbf2e285c44b838d702e0c5d3459f05f30bec297873510d91d0e3a2c7460e8f⟩,
⟨3617,0x36a1b23d37892c2020f0067032418c0c105802b81520a6043818404200e,37,0xd2b15da4a281b50db717a02f3050013161bde4f505108a4a26064b3c80196642da248b479e8ffb1ff41aa835292c51bea2accae3961d2e525c88a9a9712178a2efcb888d87⟩,
⟨3629,0x3757a6f0d484041820a9048823c10e0710350184092021,43,0x2de882b0b91208034206bd8ada17be0da85e80bcc1bde49b09ea1003149448b4713967f2c7258a8b3396682cca599035506a51cd44b1486c83901d1237d45598b3e2b8e57f0b948bc5177e5c447458b3d⟩,
⟨3732,0x1b23d37e6ec2020f006082a412208f043818404201e,52,0x72416202e98b630b18047028c88f0184c05c460d0c211a2a260c4a08b2d2eca49b836a075e1f3e3e987168b3d16183884b838d70086e005c73512c521b20e407478e921d1251e46fa855e156633e459f16092e525c88b8a0bc5177e5c447458d87⟩,
⟨4055,0x6c8f4de1a808083c01820ba054824411e08702c0140080021,35,0x3a289ea08de149459dcb38967c2a1e401080194fc12842f78936126e24f049d49730d491f3e3e9835506a51cd44b1486c8e8c1d1e3a246fa95fc2e525c886c39712⟩,
⟨4637,0x1b23d37e6e82020f00640304152091047821c0c2021,34,0x6f78bcc27a80dac525130316ac3590b3f90031c5a599cb320fd718b02c3035506a5258a43641c80e891566571cb949722178a2efcb888e8b0d4433906c38b3e⟩,
⟨3617,0x3647a6f12584041e00ce06483181820b005702a414c087030808402000e,30,0xd695a715d056241b58366075221185ab0d641a6420283f10d621c422d283d6001a002e37d455995c72bf85ca4b911712178a2efcb888d87⟩,
⟨2878,0x6c8f4de1010780304152091047821c0c2021,48,0x16f82e1847811ce2eca25087eb8d5b25cc2f745930fa60aee15f07168b3d1d2835c090e8b0c1c422f14a9a8bbf2e285c486d21711086e005c73510d907203a3c7490e8928f23a2c6fa855e236e2acc67c8b3e2bc65ca4b910d87⟩,
⟨3617,0x5e010007f03c81a00b0057,2,0x61f8c43⟩,
⟨1984,0xcdd82d806c02c,3,0x20003d807c0⟩,
⟨3629,0x11083f41d80cd05802b414809d,3,0x410083111f5⟩,
⟨3732,0x337424b0d484001820bc0548270130018,10,0x7ff92152042139427211b72ccc59fcb3392c5⟩,
⟨4055,0x66eb34624a0e004001820bc05c02c00fe03f,9,0x14ed242217c4478122f0c1824285108a5e⟩,
⟨4637,0xce03f41c20bc050027412808c,2,0x81d1204⟩,
⟨5751,0xd37092c2500e1054028413007903400c0030005,6,0x3a580ad2e040e7c2749706⟩,
⟨5932,0xd3767444960a805080e8062018,7,0xe7826a0a5a07fe215cb83074b⟩,
⟨5932,0x69bb3a224b0540284062018,12,0x13b845cc8b70a5a08000ef8265172c0abc46dcb83074b⟩,
⟨5973,0x19bb06002a0074031,2,0x42b0a59⟩,
⟨5981,0x8003c41ca0d80668324160087,7,0x5a3cb6a0f4c26585004a191448⟩,
⟨5982,0x1b23cdd82a01000790390160082037,3,0x1dd43a48d70⟩,
⟨5983,0x13385e028012804001e40b00410148080022005,12,0x13f218ac4cd86fa0e0609242000059023a269c4781365⟩,
⟨5985,0x8c016007002000c8044014005,3,0x89814300cd⟩,
⟨5987,0x69bc4601c007f830416e0b005482040c2040,17,0xce61b2c37a895e93c9279829509b90da42a645c84b91171a2e285c446fa92c5⟩,
⟨5990,0x4ce22408003f41f20f406082e0160040,18,0x9e191be275446e09b9121514a8292c8e793c926ca5920b7316ec148859f88db8a5e⟩,
⟨5987,0x33761c007f83e41e20b705482040c2040,16,0x24f03fcc52a176326e440c46fa92c5256a296497095322e345c50b889706⟩,
⟨5991,0x19bb13388901f20f105482040c2040,17,0x17662a7437a86748def2ec65c88b8d17142e225c186fa92c526ca4ad452c967e⟩,
⟨5991,0xcdd899c4480f105482040c2040,23,0x29509e493721bd437bc6730ce71b2c5d9cb3f0da42a645c84b91171a2e285c44b830df5258a4d9495a8a59⟩,
⟨5992,0xdb03fc1ce0c105b82c812c087,3,0x3b689b91366⟩,
⟨5993,0x19bb12583f81900ac04c01e40ca037,30,0x26d859723e626fc2c205291658262c4ad970c0f941f8469f08fb1b9835c0b8997102a645c84b0497292e445c68b8a17110abc46dc5861706⟩,
⟨5993,0x66ec4ce22508003c4152040,35,0x4e109cf8dc52ed25da068a92831cdc49b8936127f24ea3cc07258f281e2c3d0c6fe96e02ccc59c8818970714bc23c09b31365256a296497095322e345c50b889706⟩,
⟨5994,0xcdd899c2000f105802a414a040,14,0x98d900514a82910b3f1769206246dc52f136626ca296493c126c⟩,
⟨5995,0xcdd88901f20f607a03a01ce0e006082f81740b805802bc1520a604b821c10007f03e81c40ca020,25,0x65818c02f305e292d7177e40049918b0c210205ec74600171ae040c4b838da42bc65ca4b91171a19ae5c50b889706⟩,
⟨5996,0x7c83d81d00b0054829814209b04c025c114086,4,0x22bc4a147050dfb⟩,
⟨5997,0x337622407c83d81e80e8073838017c0bc05c02c01580a9053025c10007f03e81c40ca040,27,0x5dac80293b4271059a45860e4b02f639b800b976c0d542928b3f0d7020623690b8d153214b246dc52f0ce419ae5c50b889706⟩,
⟨5998,0x66ec44a0e805c02c0152097,8,0x1cdc392c6fe966620625c50b889706⟩,
⟨5997,0x66ec3901c408083e41ec0f4074039c1a80c906302f81780b0054829813c09c04c025c11c08803f81c40b0040,29,0x140820ac3ed47b1065e214c1aa8bb68a4a2bc65ca468a95032e0e58dcb2d167e2edc4b146fa93ed1bd44fcc52c97222e345c50b889706⟩,
⟨5995,0x33760f907a03a01ce0be05b82c015209704381fc0e2040,56,0x2ed63e14802974a24824c0cbb69202276850f09c40b0c02f6335c6f50c6027da4fcc6fa92d725ce5b84b4896832cd2599cb3416652cc8392c76f0ee01cdc3a3077200171ae040c46d215322e44297894a8d152a065c68b8a17112e0c5c1cb1b962b2edc4b1452c9384⟩,
⟨5995,0x19bb07c83d01d00e705f02dc1600a904b81fc0e2040,19,0x2928bb612781b24494894296641bf65dacb831031236e297894a967e2edc4b1452c9384⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5996,0x66ec1f20f4074039c17e0b705802a412e040,30,0x901149e223244ac76f0ee325ae440c6fd96e32cca59907f992a924d84c0c802915a2636473481897142e225c188db8a5e2edc4b1452c9384⟩,
⟨5997,0x66ec38010007c83d81e80e805f02c0152040,11,0x49e07f98a5425ce40c4a9917142e225c189628a59⟩,
⟨5995,0x33760f907a03a01ce0b705802a412e040,17,0x176b1bde361c9fa13f02eda5db0b91171a2e285c44b83167e2edc4b1452c9384⟩,
⟨5996,0x19bb0d484041f20f507403901820a9,23,0x2c300bd8f461b0e532c9f80d701b4854c868a9707296037a8a9d17222e345c50b889706002e37ecb321031⟩,
⟨5997,0x337626612588c044810007f03f01f40f907b03c01de0de06503181700ae050827813809804701940b0005,29,0xbcc176a19608788bee214c335c9c60b0c02f6364098b0d871ae03690a9915e32e525968b5096ce1bd437bcb91171a2e285c44b8306aa⟩,
⟨5995,0x19bb07c83a01ce0b705802a412e040,61,0x1166201c402c6f6147929065db44780967263631805258a5425805db06f7937523b0476c90113b423a852789478ede1dc03a307718ee4002e37ecb5716652cc837a87f99252296054e893f93cc2ed64e1081895322e4446dc52f12951a2a540cb8d17142e225c18b83967e2de45db89628a59⟩,
⟨5996,0xcdd092c1b6086,5,0xe012dfe4084a6b11b7⟩,
⟨5997,0x6b241ea07903881a80ae041,9,0xa711a7e54b06da8d932c125ca4b91171a⟩,
⟨5998,0x35920fc03c81c40ae041,11,0x29c469f8db1152454c8b0497291b2637a8b91171a⟩,
⟨5999,0x359224b07e03e41e80db06b025c10c08003881a80d0041,35,0x42f81e68cbd08682fe442008f01bde204c9bf8cd710a63648671170613b647787070e0c23b65db090112272e445c6855996ba2dbc3840b1e0dfc2dfe380481091b7⟩,
⟨6000,0x9984960fc07083681ac0a104b821810007f03881a80d0041,20,0x8680f3442012ec23bc47384369302264045bc8b690be1c14453cb240dfd2dfe380481091b7⟩,
⟨6001,0xf407283841b00d606a834019a0a004d825c10c060,12,0x1c1845448908cc9221a51b8a0616ba1c2058f06fe1021⟩,
⟨6002,0x1bd7133092c1e80e507083601ac0d5050025c10c08003f81f40ec07103701a0082030,24,0x10021ed4506058617d65c446f60b7a2ee22fe43f18b9310862130afe161d0abc5c08b8016ff1c0240848db8cf9⟩,
⟨6001,0x6b244cc24b07a03941c20d806a828012e08603f81f40e206a034015c0a2041,31,0x5c443da8b7a0fa61fe02c30b7f2ee42fac5e08d33187837b068497711a4a5874b9497222e3431002af0a972e045c00b7f8e01204246dc67c8bf9⟩,
⟨6001,0x6b244cc24b07e03d01c209704301fc0e206a034015c0a2041,61,0x74b0d8e2c3035f944b25cc2b589cb1112270844848c30e0e1c18454458d8cc91bae322c4f78d2313ce3478a7d8d152ee22fe4b0b172913e835886cd0da82a643800b5d16de1c2058f06fe17022e005bfc7009021236e527867c8c16183431a061b97702ede3714bb70a971bd45c88b8d0c40⟩,
⟨6003,0x6d4359226612583f01f20f4072036010c07f03881a00a0041,46,0x36a12520d7e4a8456593961bd82df097212c617821efc5e805881bae1f4c4488bdf13de20f469189e71a3c53ec68a95322bf85858b94855e15662a5c4fa0dea2e445c6870016642dbc3840b8117002dfe380481091b7⟩,
⟨6000,0x359226612583f01e80e104b82180fe07103501a00ae041,58,0x929126e25c84b1842887040b0c1b805e48ae317822df06f58b9310da22445ef97721a6630f06848d252ee65dc4bb815fc2c3a5ca42af0ab31ac436686d415321c00599070816e61bfa5c08b8016ff1c0240848db949e182c3068634176f1b8a2a5c6f517222e34310061b976e⟩,
⟨2518,0x1ac9133092c1f80f4070825c10c07103501a00ae041,72,0x16b42f3841c084310a227586e810f621f637e4695946e17f25148a898ccd19963e0489091a6235046188a785972450383470712d926fe53c86f797702bf85ca42af0ab31ac436686d415321c005c3c70c16232c805ae8b6f0e102c7837f0b730dfd2e045c00b7f8e01204246dca4f0cf9182c3068634176f1b8a2a5c6f517222e34310061b976e⟩,
⟨2518,0xd64892c1f80f4070825c10c07103501a00ae041,37,0x85125cc23f49cb08131bde25a09bf896626ca23c04eb0c161b3436a0a990c1a156627d0b6f0e102e045c00b7f8e01204246dc634176f1b8a5db854b8dea2e445c686200c37⟩,
⟨6000,0x1a6ece885001800a803e81c4082020,6,0x3be062d0e96221c54b89f4⟩,
⟨6001,0xd6488701f80f907a03c01d00e006d03601800b7,7,0x4f849c3937e272c5b78b7b1367⟩,
⟨6002,0x1bd7d37e5dc4960e004e01f40e206a030812408201e,14,0x26805da0516195cbb20b172eb8578cafe02e00abc2a5cb980ce4⟩,
⟨6003,0x6b244380fc07c83d01e00e006d03241800b7,5,0x17712886514cb8d1532⟩,
⟨6004,0x1a6ecbb892c28009804001c408201e,12,0x9e22150273856413c05c0cb83055e236e2accb811700⟩,
⟨2518,0x6b244960fc07a025c10c07103501a00ae041,31,0x2c30bb917742ee6165030d8e0c1c1a339066b89d62ede5688b948c400abc364c5598a971bd45c886e2976e2e343840b1e0dfc2dfe380481091b7⟩,
⟨5999,0x1a6ecbb892c28009803e81c40c2041,13,0x62d0a30215027389e00cf65c0cb830ab3152e27d0b811700⟩,
⟨6002,0x32ee24b05401c4082031,7,0x27803a488510ed42accb811700⟩,
⟨6005,0x8c03f00ff07c83d01e40e806d03601920b8,3,0x54f09cb9388⟩,
⟨6006,0x65dc4960e004c0184082021,3,0x133028085c7⟩,
⟨6007,0x1977125850015009803e81c4082020,10,0xb8184e70e9214603be062d2ee42acc54b89f4⟩,
⟨6008,0x1ac911808003f00fc07c83d01e00e006d03241800a9,8,0x27c24b50bba9443258c514cb8d1532⟩,
⟨6009,0x19bb0388104074031,3,0x1ed03e987f8⟩,
⟨6009,0x24b0a0036c13008603e81c4082020,15,0x18b428c177909c6276cbb61202244e2acc54b89f42dfe380481091b7⟩,
⟨5980,0xd64892c1f80f4070026010c07103501a00ae041,39,0x131830905da0516196032b81fb162e5d7058617782ef25ddcbbb176f19ae5688af195fc2e5230dc170055e1b262acc54b8dea2e443714bb7171a1c005b78b7b0e102dfe380481091b7⟩,
⟨6010,0x1a6ecbb892c28009804001c4082021,5,0x4e709ec5c0cbba1706⟩,
⟨6011,0x1babd3787801f80f907083601aa0c905002000e206a03401800a0030,9,0xcca286251b8a790b7a1bde20e04201711⟩,
⟨6012,0x1ac90e403dc1d00d806a8340192088,7,0x53eca1594041f743edcb8d1532⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6013,0x6b2753a23011603d01d00e507083601aa0c905c02000fe07d03881a80d0030,18,0x885946e224c49e093a8b7a24c02e4c6bd884c1a663424a020d252bf85ca4b91171a⟩,
⟨6013,0x3593a9d12583f01f20f407083681aa0c905c02180e206a0340144082030,37,0xdec178250005e313f6109850ac68f14fb1a2a5df447808131bde5dd49cb15fc2e522acc54b8dea2e4435886cd0da81bfe3800810968d2dbc38408db94c228a65c68a990bf9⟩,
⟨6014,0x359224b07a03a01ca0e106c03581a00c905f02a013009604a0218082021,26,0x83d108c24401a0c8ff8df71c2a44407db93f62808540c6ff16232d1a3840b2996891bf81aa8a4f06882dfe380481091b7⟩,
⟨6014,0xd64892c1f80f907a03841ac0c9054026012c08603881a80d0041,50,0xa720def1994332450e09ef1916213069189e71a3c3454bbf0a21103244a04d8177d17f25deca2995fc2c2c2acc4fa0d621b3436a0a9916ba1c2033e4bb906aa293c530834417112ef45ddcb7f8e01204246dc54b8dea2b445ca4b91171a⟩,
⟨6015,0xd64e9bc3c00fc07c83841b00d505002000e206a03401800a0030,18,0xa410ccd28dc2efca790b7a179c34246f78838108620f442015fc2e525c88b8d1711⟩,
⟨6014,0x6b244960fc07c83d01c20d6054026012c08603881a80d0041,42,0x9d48b1b23e623c0341881324405208664946e177e2de858a0b1217f25dfc586177e2e225de8a61149e0d101aa8bbb97722b445ca45598a971bd45c88b8d16ba1c205b986fe96ff1c0240848db8cf9⟩,
⟨6016,0x34dd97712581c4082031,5,0x9e010a85c18b811700⟩,
⟨6017,0xca485001920c005482240fa07102080c404001b,12,0x10a65c0c2c197010c8a0f3428c0fcc07382a5c4fa0417⟩,
⟨6018,0x8c03ec1a807f03dc1e40e806b02c0152088,4,0x25424d847d30fab⟩,
⟨6017,0x24b0a004041f20e106482a411208603e81c4082031,16,0xbe447a4b8083a4079a13e027797811f980e702af0ab31c0240848db8417⟩,
⟨6019,0x6681c20da05d0284136091,3,0x46e086490cc⟩,
⟨6020,0x1ac9034015c0a00490208080032008,11,0x12fc11982820a30149cab095b32e525c88b8d0c37⟩,
⟨6021,0x65dc4960980388104062018,8,0x98c15e42b808532e06139c2af11b7⟩,
⟨6020,0x6b244960fa03881a00ae0490208080032008,14,0x4780b1b03f05e10ab097292e445c68170055e204246dc2938c37⟩,
⟨6020,0x6b244960fc07b83841b40a904c02180e206a034015c082031,56,0x50421e05740a130b0e1620332855f2f0807dc11b05272f0a2c30bc082b62f045e009d487d310da1fe044895612b4456ccb0e9729186e3100170055e152e37a8b320e102db237f0b730dfd2dfe38046db8def29e44b509720e00204246dca9914c21b8a5db8b91171a⟩,
⟨6013,0x3593a6f12583f01f20f407083681aa0c905c02180fe07103501a0082030,7,0x5df44201711152e37a8b91171a⟩,
⟨6004,0x34dd977125850013008003f81c4082030,5,0x63b0c185de8bba0ab3⟩,
⟨5980,0xd64892c1f80f406d026010c07103501a00ae041,41,0x13a9239c2c6c586177d10805dd047808132f0837bca7912d725a85308a4f15a22e522acc54b8dea2e445b7870816e61bfa5bfc70092c625c85df8bae09d6188054c87001021236e3714bb7171a⟩,
⟨5980,0x6b244960fc07a026010c07103501a00ae041,12,0x2ef21a20bae15a22e5237a8b91171a2dfe380481091b7⟩,
⟨6013,0x65244962300fc07d83500f907a03c81c20d604c81c4082031,24,0x23d217c82db17010af215c01e688531f8e2208bc114f2272e4b5c9721772082e22442af11b715665bfc8c311a5⟩,
⟨6014,0xd64e5dc49619a0cc03841b40d605c02a01320960400104078030,14,0x3a4877c276c18b48b686aa225e5278ad117292e445c688db8ab3⟩,
⟨6020,0xd64892c1f80e106c03581700a804c825810c08003501a0082030,25,0xf8a0d540ad831a026a0ef81d24b83176c2efc5620b948ab313e837a8b91171a2c803840b240dfd2dfe380481091b7⟩,
⟨6022,0x6b272ee26612586683300fe07e03681b00d605c02a413209604001c40d0030,18,0x58d8b0c10784bb08e7130226403f4c8b68f80225e4484a4f17222e3446dc66b8ce2⟩,
⟨2518,0x359224b07e03d010c07103501a00ae041,47,0x42f81e68cbd08682fe441e11de23b64808913978611e0204ca79139725c85e10bbe91a519ae33888c3175c13ac5bfcb2416d92dbc5ae8b3216401c0038046fe8dfc1c2054c86201021236e2acc54b8dea2e443714bb7171a⟩,
⟨5980,0x1ac912583f015009803881a80c205702080e8062005,21,0x2be0a68158008604e92aca5c0816b08512ac25ca4b91171a186e0b802af1021236e2acc3fc07d3⟩,
⟨5980,0xd64892c1f80a804c01c40d406102b8104062005,15,0x14042be84ca2eb81d24ad117290abc46dc5598a971bd45c88b8d076a⟩,
⟨6020,0xd64e5dc4960fc07002600e206a02b8104062005,28,0xabe12942c184390c8a033415f05180a685e14bbb15612b445ca461b82e00abc40848db8ab3152e27d06f517222e34335c3fc07d3⟩,
⟨6022,0x44221d10007e01f80f907a03c01d00e006d03601800a9,5,0x153c27c24e4c96b92c6⟩,
⟨6023,0x3757a6e12583f013007103501840b005702080c4040005,23,0xaf82b0010c09d25594b8102d610a815f4b8315612b445ca461b82e00abc40848db8ab3152e37a83fc07d3⟩,
⟨373,0x6bdb4de14806401f40e206a03401840b0005,4,0x2e805d458b8b0c⟩,
⟨6022,0x1ac912583f01e80e006d02600e206a034015c082031,44,0x98e14042fb05c72f0e5c180ba8c602f0c5de063415b32e5230dc2af11b71b262acc6f517222cc85994b3496e12df0599c7258e6a079c5e1020b92c611224b986cd0da82a643714bb7171a2eb8335c00b89d6⟩,
⟨6024,0x8003f00fc07c83d01e00e807003601800a9,5,0x153c27c24e5c96b92c6⟩,
⟨6022,0xd64892c1f80f407002600e206a034015c082031,49,0x65817902f145df97111d6c5e1c8b30c602f1019d88b09202244e52acbc316f82dc25ab4b2e16392cce59a07258e6a079c5e1097312c62eb8105c4488d9a1b5054c8af197291880364c5598a971bd45c886e2976e2e34005c4eb0cd7⟩,
⟨6025,0x19d10b802a00fa07103401840a004101f80e8060028,6,0x38307e3100421084150a97⟩,
⟨6026,0x6b241f80fb07c83d01e00e807003681b00d006783241800ba05c02dc110087,8,0x2dc45a449cb0e5c270e4ea4b721771⟩,
⟨6025,0xd64892c1f80f907a03801b40d8054026010e0710340104060020,44,0x28a65e281e50bbf161810c05e28b1717dc2fe4bc4971111d85dc03a509bf2e04139447804e90e92160c47d05180ef826c031d862d2eee54c8ad115fc2e52157881091b71b262acc54b89f41bd45c88b8d0cd7⟩,
⟨6026,0x6f5f37624b05401f40e206a0340104060005,19,0x1f8c18d87b40de2160c02b812610320474135077c0e925c18ac415a20abc2acc54b89f4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨6025,0x1af6d64892c1f80f907a03801b40a804c021c0e206a0340104060020,20,0x2ee05c080ba84e92886318028c17890c5a5688ad9972915662a5c4fa0dea2e445c6800b8cd7⟩,
⟨6027,0x337424b04c0184082021,6,0x26385010bec171c2af11b7⟩,
⟨6025,0x6b244960fc07c83d01c00a804c021c0e206a0340168082030,17,0x178918d0139828c062d2f165e28ad1172915662a5c4fa0dea2e445c6800b8cd7⟩,
⟨6028,0x43a1a807c83a017c0b7054822010e036,8,0x11ca4e0c93a8e531f404b187981670⟩,
⟨6029,0xda86b241f80f907a03c01c00da06c03241800be05b82a410e036,16,0x2a784f849c416f8272259a4b33978c1ce44b18bb892e61b3436a0a99171a⟩,
⟨6030,0x6f5f4dc0c003e81c40c20410180060022005,6,0xbad00b2013855b8ad109f4⟩,
⟨6024,0x4500fc07c83d01e00e807003601800a9,3,0x5e20b7c16e1⟩,
⟨6001,0xd64e9b84960fc07c83d01c00da06c02a41300870388104060020,34,0x735178c079c5dc4bc708af2ede005c66b88fa1442160c31d855e2e105c0827485180c5a5688b948a9713e837a8b9116672f104b986cd0da82a645c685598d93⟩,
⟨6031,0x1b50d91ea743900fc07c83a01b00d506482a410e0710340184082030,12,0x1f7834546be883d10542fb473915fc2e522a5c6f51722⟩,
⟨6032,0x359224b07e03d01c00da06c02600e206a034015c082020,31,0x2c7c58601752f1e5c44bb896902f1056ccb948d93156637a8b910d62002e335c97317892f0c27586cd0da82a643714bb7171a293c31006340c37⟩,
⟨6033,0xd3767442e007d03881a00c205002080fc074030,6,0x3da87e3100421084150a97⟩,
⟨6032,0x1ac912583f01e80e006d02600e206a034015c082020,73,0xbb91dc8549ca7588df273e3a2c9c38bbf16164ea45e28b1717dc2fe4bc896e12dc85a7cb3816672cc8393086c0e6a079c3cc0272978e115e5dbcb83017528863180bc80c682b6657f06b1001719ae4b18973178913ac30dc6cd0da82a643714bb70a210b0618ec2af08f011f45c20b84970209d2146031697862b445ca454b8ab313e837a8b91171a⟩,
⟨6032,0xd64892c1f80f407002600e206a034015c082020,28,0xf681f8c401084210542fb827311db2f2023c02c188fa0a3018ec31695a22bf85ca42af11b715662a5c4fa0dea2e445c6866b9786⟩,
⟨6033,0x6bdb4de14806401f40e206a03401840ae005,3,0x2c7c5860175⟩,
⟨6031,0x6b274de0fc07a03801b40c0054821c0e206a034015c082030,25,0x16902f105e3ca21979118d05278ad99729186e31006c98dea2e44358800b8cd725cc36686d415321b8a5db8b8d1711⟩,
⟨6022,0x6b244960fc07a038013007103501a00ae041,16,0xcec4808913978f2e0c5e2cbc817892f0c335c61b8ab31b8a5db8b8d09d6⟩,
⟨6025,0x1ac9d37e7432ec24b07c83841740b004c021c082010,26,0x8018e241d125a34b258f731cc2397c1e603ca21de514c58614c221a8057ca6c15322ac25ca4b91171a204246dc00b83ce⟩,
⟨6031,0x69bf2ec0f907903a01c20da06c03241740b0050026c10e010,13,0x10031c483a24b46964b1ee6398472f83cc079443bc81083ce⟩,
⟨6032,0x1ac9d37892c0f407103501a00ce05702480e0032005,19,0x2d8c5e088f0162805cc254005315ba0350293828b2ac256ccb9497222e3430dc170055e⟩,
⟨6034,0x1ac912583f01c20a804c021c0e206a034015c082031,37,0x178f28a62c30bc80d090194033428c14c213b416042c404ca13be1efcbc483ce0e92221cbb915322e5215788db8ab313e837a8b910dc52edc5c6800b889110da1f4c20b876a⟩,
⟨6035,0xda86b274dc24b07e03e41e80e106d035815209804381c4082031,60,0x36819f8a0c07b50c8a4e104b7896811fa242847d136511e043ec7118def25ae38a89d4978329e40f30b7096392dc85a20b2313912cd25998b3396682cc8392c73503ce2f005688b949021236e2acc54b89f41bd45c8800d001711221fe043687d3082e4b189730d9a1b5054c8b8d14c2⟩,
⟨6036,0x36a1ac9d4e83e41c20da06482c015208704001f40e2068,23,0x2f7c5e80b931bde2efc5bd14f2286650c45fc93911e7e3cf4afe17292e444b189730d9a1b5054c8b8d14c2⟩,
⟨6037,0xa0030010007f02080f006e020,3,0x191448508fa⟩,
⟨6038,0x37ae24b07d02000fe07103701a80d0057024811806c02e01600a004e005,13,0x58314020b500ba157d1636068847815b32c3a0b802af001a⟩,
⟨6039,0xd64892c1f80f406d02600e206a034015c082031,73,0x10f61c465d60b818bbf0d001aa806a085314022414bca84b311fa242847d17960dc034cc9b08db71bde4ea496b94f22dd25b8cb6e93912ccc3fcc7940add24dc540c6848d1502f62c30bca17112f265308ab095a22c3a5ca46201021236e2acc54b89f41bd45c886b1001711221fe043687d30ed44b1897317922f0c27586cd0da82a643714bb7171a⟩,
⟨6040,0xd37674449609e04e01c4082031,2,0x42a09dc⟩,
⟨6041,0xda86b274de24b07d03e41e80e106f03701b00d606a032415209e04e026010e08002080f0062020,35,0x50e066488f0214a5e544458def26c253c896b938a2a065970b7196dd2d7e3990b340ffb1e7a39c8ad117292e4440848db8ab319f2224496312e61b3436a0a99171a⟩,
⟨6042,0x1ac912583f01e80d804c01c40d406802b8104062020,54,0xbcb06e02f2a34cc6f78db729e44b5c9cb96e31fe62b749370d091a2a05ec58617992b445ca4620102115662a5c4fa0dea2e44358800b88910ff01f4c3b512c625cc5e48bc309d61b3436a0a990dc52edc5c68a5591db23b0475c8db979829b048089139797⟩,
⟨6042,0xd64892c1f80f404c01c40d406802b8104062020,51,0x191437d08fa26ca23c03700db7163621e097381741fe62b749370d091a2a05ec5861444298c3180bcd15a22b665ca48108ab3152e27d06f517221ac4005c44892e62f245e184eb0d9a1b5054c86e2976e2e34476c8db979829b048089139797⟩,
⟨6034,0x6b244960fc07a02600e206a034015c082031,45,0xe7828882c30bc80d090194134406885f20af216042c40570079c214c34406890cc61aa8bcd179829b04808913979725cc5e4820b88911b3436a0a9917290abc40848db89f41bd45c886e2976e2e34005c4eb1786⟩,
⟨6039,0x34dc14006002a013007d0388104060020,7,0x13a4b8105182ee018b454b89f4⟩,
⟨6042,0x1bd7d3767fb3a20c005401f40e206802080e8060005,15,0x1f8c18d87b500ae1bc412b0126103204743be074a2b10568854b89f4⟩,
⟨6043,0x19d01258260082021,3,0x13a42821702⟩,
⟨6044,0xdebe9bb37424b05402600fa0710340104060005,15,0x5c2cbcd09be099401983a5979b0d0e5e5cac415a2236e0b802af0ab3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨6045,0x3757a9d07e03841a20c904001c40d0030,4,0x16f420e0a188bf9⟩,
⟨6046,0x69bf37597612583e41e40e807083601920b004c021c030010,5,0x178f073e46dc27304e5⟩,
⟨6047,0x1bd7cdd092c15009803e81c40d00410180080022005,29,0xc85060410cc03a88431098131c40105fa0e0c02c8ab715fc0c7615f48db855e08e81df047808fa2e0413a428c062d2b442a5c55989f4⟩,
⟨6048,0x36a1ac9d37e7472ec0fc07c83d01c20da06482e016e0a8050022810e071034018008203f01d00c0050010,26,0x42607e31a661c186958801270837bc9cb14f22dc43310b488e5f07945e74a2995322bf85ca454b8dea2e445c68b8894c2⟩,
⟨6049,0x35939bacd183e41d00e106c03401700a0030010407e02f,11,0x332c914139529e417c46f785fa100254c8b91171a⟩,
⟨6050,0x1dc0d005f02c015e0a60500244118087,4,0x2c6a3a0083f8e89⟩,
⟨6049,0x6b2753b9ba07c83a01c20d806802e01500a004d82600fa071034019c0c004902080fc0740300140090030005,25,0xcb9272a53c8a4104d11bde2efc03e0d3316280c6c426083f0fc61c18bd095322bf85ca4b91171a152e5c0cb8104e9⟩,
⟨6051,0x37579bacd183e41e80e106c034016e0a0030010407e02f,10,0xb5f16e2199648a09bf94f20be237bc2fd0801⟩,
⟨6047,0x6b244960fc07c83d01c20a804c021c0e206a0340104060020,69,0x16e02d364dfc5b68def16f4322c1a78d33162427a818d884c107e1f8c38317a32a08504cbd08d091a2a5cdc0bd8b0c2f400e7c1e7179f11d81d284df94c22e04139427304e911f414603be09b0135c1b342be863b0c5a5ddcad115fc2c2c157881091b715662a5c4fa0d621b3436a0a990cf92e225e70bc500171bd45ca4b91171a⟩,
⟨6048,0x6eaf4859ff0fc03e41e80e106c010407e02f,5,0x137f11d837bc3fe8801⟩,
⟨6049,0x1babd37e7444961f80c803e41e80e106c03401740a8048822010e07d03881a80d005a02080c0042019,28,0x1ec20d3c74483130fc61fd008f87062f4055942b009bf0b0620643a504f60a300b0027795a22e520b802af0ab3152e27d000b86aa⟩,
⟨6052,0xdd5ea7737424b0fd078032018c07e03e41d00e106d03601aa0d006482e81620a004c024410e07102080c003c018,24,0x106a2d7c4780bbf28f24ea44099220245032c4656106020ca3d8474385dd0be2131c2af11b7156633e473584e9⟩,
⟨6049,0xd64892c1f80f406482a013007103501a00ae041,59,0x3454a02018422202de889290c723fe46e030d97a42f3c139cbd096bd2dc45b90b4816912d1a58b8b258e611cbe3978735979d28a630dc8db8a971ac436686d415322e065c44bce06aa0d0e5e6ca4f0c4029841a2421b86802f3e5e186e2976e2f145e4800b89d61bd45ca4b91171a⟩,
⟨6053,0x3593a6f12581f40e206a034015c0920410180084032005,44,0x109820086bc05e12b34114044e8dd72acc559058d8560024012f8254058304f4086813917901032149c14580cd09ec146027795612b4456ccafe17292e4430dc170055e15662a5c4fa0add1a1205ec6d4171a⟩,
⟨6051,0x6eaf4859ffcdd668c1f20f407083601a00a0030010407e02f,3,0x23b0bd187fd⟩,
⟨6051,0x37579ba12583e41e80e106c034015009803e81c408203f0140084030005,19,0xc6c3f18706023e5e8c19d04c70aec5ca467c86aa0e945e6c27489bf099415788db8687⟩,
⟨6054,0xd4ee8033a217007a03a01ca0e106a834015009104001f40e206803380c005e028,14,0xb4e8b6d24c04158a06146e16f42e4c6bd927210981c3c40407ce⟩,
⟨6054,0x3593a9dd0067473480f907a03a01ca0e106c03541a00b8054026012207d03881a00ce04902080e80600280120084036018,25,0x11ed272a5208a7904d11bde2efc5bd033a1a662c50589031b109820fc3f187062f4c54c8afe17292e445c6854b86aa⟩,
⟨6055,0x3757a9dd0067444cc24b07c83d01d80e106c03541a00c405b82a012208003e81c40d006702480c005e028,21,0x137f2dc037bcb4d8dd716da2d8c82b146e17822de858d8b141726210c426070f10101f38afe1729⟩,
⟨6044,0x6b244960fc07a02a013007103501a00ae041,75,0x5b80b4d937f16da37bc5bd0c8b069e34cc5890a890636213041f87e30e0c5e9ca8214132f4c23b047808fa136026b836688192f465c304df84ca2f4a342468a874a2e6e05ec0990b0c2f425308a4f179b0d0e1a00344979f2e225e70b81978a2b105688afe16162e5231002af11b715662a5c4fa0dea2e443714bb7171a1ac436686d41532002e2758bc31792⟩,
⟨6047,0xd64e7fb3a20f907083681520a6044010407e02f,15,0x4e747d014f224d837bc3e588010f9c5c8896312e61b3436a0a99171a⟩,
⟨6047,0xd64e7fb37424b07c83841520a604c021c08203f01800bc040018,21,0x7503fa0f3873502b6098e5e7c1c085fa2aa85ca4b91171a0abc46dc00b84e609ce5c0cb8104e9⟩,
⟨6049,0x3593a6e12583e41c20a904c021c0fa0710340104060020,44,0x2f440d3c6c00bf921b00c6c4260842073e0f383f180b30fe61ed4bcf8f302e1623a8b8409be2e04139427384e9144223e828c06cd0afa18ec31695a22bf85ca4b91171a0abc46dc5598a9713e8005cb819706⟩,
⟨6049,0x36a1ac9d37092c1f80f907082a413008703881a0082030,35,0x2d6841d883821e82fe471514f21c4658e49c896662cd05c3c725970921b039a8a61179b0d0e1a0034486aa2f425c188db8a971bd45c8896312e61b3436a0a99171a⟩,
⟨6051,0x3593a9dcdd668c1f20e807083601aa0b803e81c40d006002080fc06002f,21,0x146e16f433485fc8b9324504e54a790843109817c46f788020bf42004a9915fc2e525c88b8d0a97⟩,
⟨6054,0xda86b274dfa42ce8e5d81f80f907083681920be054821c10007103400d806002e,25,0x3ce21ac02cc3f487b12f1859a4b468e5e1cbe5e74bca0e722e5237a8b91001725cc36686d415322e345c44b8414c2⟩,
⟨408,0x1bd704001c40d006702480fc06c030010006c022006,10,0xcc03791086083821402882aa857f01700583⟩,
⟨6055,0xd64e9bc4cc24b0d483f01f20e807083681aa0ba05c028010007103501a0092030,16,0x16364ea4bbf94f22d7c5b909c896682cc85c686b10d9a1b5054c867c94c2⟩,
⟨408,0xd64e6e84960fc07c83841ac0a904c021c0e206a0340104060020,54,0x94b87e91f423e8072997a71cd40e7c1e7019824dc342468a817b16185e98bd189bf2984527827384e509cc5c0c00d001719f24b1897317112f4235886cd0da82a6428842c1863b0abc23c047d17082e0413a428c062d2b445ca454b8ab313e837a8b91171a⟩,
⟨6056,0x6d43647a9dcdd83e41e80e807083601aa0a903e81c40d004101f80e806002f,20,0x24ba49b8a060d1516f45b7c68f0b931af64dfc4260def0f86200840087ce2bf85ca4b910a97⟩,
⟨6057,0x6d43593a9dcdd83f01f20f407083681ac0a903a01c40d006002080fc074030,32,0x19a44e54a7914821bde2efc6458a1c178c2fe44f78a89109821083f187b42f505308a4f15fc2c2c5ca454b89f41bd45c8896312e61b3436a0a99171a⟩,
⟨6058,0x1fe0fa07c83d01d00e106f02f81700b7,6,0xb7016f2273e4dc49c394f2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨408,0xd64892c1f80f907a03841ac0a904c021c0e206a0340104060020,48,0xf80c6c26887e30be41ed030608011bde5ea847609bf23b0476c90113b4244e5ea4b8281980b06288447d0518135c1b3431d862d2b445ca42af11b715662a5c4fa0dea2e44005c67c92c625cc5c68b8897a11ac436686d41532⟩,
⟨6059,0x36a1ac9d4ee5d81f20e106d03241740ae054824411408704001f40e2068,11,0x402086a83cc2f284b986cd0da82a645c68a610437⟩,
⟨6060,0x35939d1cd2092c1f80f907083681aa0ba054828013009104381c40d406802080e406002f,34,0x3e588ec21aa394c7258d152f4e05ec58617ab11e0139c47d0518204246dc54b8dea2e44005c96312e62e345c44bd08d621b3436a0a990e6a0f9c20304df8800⟩,
⟨6051,0x35939ba12583f01f20e106d035815209804381c40d406802080c005e021,38,0x66511ff17f24e54a790685108637bcbd1880210022064bd615a22bf85ca45598a9713e837a8b910cf9258c4b98b8d17112f4235886cd0da82a641aa8bcd949e29845c0c3400687⟩,
⟨6054,0x36a1ac9d37e90b3a397607e03e41c20da06482e8152091045021c10007103400d806002e,8,0x26305eacbd317941bd45c88b8d1711⟩,
⟨6054,0x35939d1cdd092c1f80f907083681aa0ba054828013009104381c40d406802080e406002e,33,0x7e921ac394c7258d152f4e05ec58617a6137e23c027384ca11f414602af1021236e2a5c6f51722002e4b18973171a2f4235886cd0da82a645c20b818e6a⟩,
⟨6060,0xd64e9bf37424b07e03841b40ba054824410e07103501a00ae041018008403c019,22,0x86b17ab2f282c302b217a509de157881091b7152e37a8b910dc52edc5c686b10d9a1b5054c800b9711⟩,
⟨6059,0x1b50d64ea772ec0f907083681920ba054824411408704001f40e2068,3,0x4358bd59794⟩,
⟨6061,0xd64e9bf4859fd12583f01f20e507083681aa0ba054828012208704001c40d406802480d806002e,13,0x7e921ac394c72597a711e04b189730d9a1b5054c8b8d0e6a⟩,
⟨6051,0xd64e6e84960fc070836815209804381c40d406802b8104060021,55,0x332c914139529e4204cbd6973716185eac68a89e70ada17c426384e709d25eb04df85760b062064bd317a30d0e1a00b8195a22c2c5ca42af1021236e2acc54b89f41bd45c8867c92c625cc5c44bd08d621b3436a0a9906aa2e105e6ca4f0c4029843714bb7171a⟩,
⟨6054,0x1ac9d4e83f01d00e106d03601920b8054829814808704001c40d0030,8,0x2cd23e8072f179d1ce454c8b91171a⟩,
⟨6059,0x3593a6fcdd89984960fc07c83d01c20da06a82e81520a6050021c10007103501a006002f,40,0x2d3a2db4930140c28dc2de85fc8b93108621308329301101049486848d152f4e05ec58617a624d81f28b8609bf2bf85ca46f517221ac4005c96312e61b3436a0a99171a2e22530840007ce⟩,
⟨6060,0xd64e9bc1f80f907083681920be05b82a410e08003881a006c030,15,0x5e30b4696691cbe3978bce8e722e444b986cd0da82a645c68b8894c2⟩,
⟨6056,0x6b274df9bb12583f01f20f407083681aa0a9050021c0e206a034010406002f,36,0x1010210c6848b1b02f62c30bd611ce239a5eac79807c011e023e840c97a80f9c2000ad115fc2e5246dc5598a9713e837a8b910d62002e4b986cd0da82a645c68b8894c2⟩,
⟨6059,0x3593a6fcff83f01f20e106d03241620a904d821c10007103400d806002d,16,0x2f5847283eb07e52d1a397c9730d9a1b5054c8a610e722f3a5c44b91171a⟩,
⟨6059,0x1b50d64e9bf3760fc07c83d01c20da06483001520a004d821c0e2068030010406002e,29,0x13831ca61ec0bd5881325ae53c8b710cc42d225a34b348e5f1cbc5e74bca0e72152e37a8b9112c625cc36686d415322e345c44a611705⟩,
⟨6060,0xd64e6ec4960fc07c83841b40d505d02a413008703881a80d004902080e806c0300170090042018,45,0xcb929044e54a7904d01bde2efc19d0d3316282fe41e7031b10982108bd687e3016626fc3da15fc2e5215788db8a9719f24b1897317112f421aa8b84179b298434546b10d9a2a6434240bd80171b5037a8b91171a⟩,
⟨1968,0x6b2737624b07e03e41c20da06a82e815209804381c40d4068024810407203601800b8042018,43,0x210c5e7042817820f3822e0e6a1726394c26309ef0f6015e42c405700fae5eb04d706cd08e857f0b94855e236e27d068a8d0902f6005cbd388f00d545e846b112e61b3436a0a9912c6152e37a8b91171a⟩,
⟨1968,0xd64e6ec4960fc07c83d01c20da06b02e815209804381c40d406802080d8060018,29,0x6d32f585ea42c188190f605688b94855e152e27d06f517222e345c4458617ab2f505278355019819f22acc8db97a11ac436686d41532⟩,
⟨6055,0x3593a6f07f83f01f20e807083601aa0b805002000e206a0340180092030,10,0xa370b7a19942c485fc977f272a53c8a991711⟩,
⟨1968,0x6b244960fc07a036813007103501a00ae041,39,0x473858d87b011e021004098def2f4e5e9458617ab2f505e8ca61149e236e2acc54b8dea2e44005c67c92c625cc5e846b10d9a1b5054c835501982f385e48bc309d61b8a5db8b8d0c40⟩,
⟨6051,0x3757a9d07e03e41d00e106f03701920a9052028010e08003881a00c0030,12,0x1e6c3ee87d0168f2cd25af0b5f8cc92f3a511073912c6⟩,
⟨6051,0xd64ea741f80f907083781b80c9054828010e08003881a00c0030,17,0xfba1ea65a3ca7d96bc24dc3324bd1979d288839c8b9112e61b3436a0a99171a⟩,
⟨6053,0xdd589984960fc07d02000e20680338180092030,8,0x17822d7c5e7083810862c6cafe1729⟩,
⟨408,0x359224b07e03d013007103501a00ae041,44,0x14422064bd5081311f44d9447817a51a1205ec58617a323ae47608ed87b00d540660b8897a125cc4b18bce179219f25e18ad11729188046dc5598a9713e837a8b910dc52edc5c686b10d9a1b5054c800b89d6⟩,
⟨1968,0x3593a6fcbb03e41c20da06c03241740b0050026c10e010,4,0x2f1e514cb8d1532⟩,
⟨6022,0x3593a6fcbb03e41c20da05d02c013609904382000fa07103501a00ae010,33,0xf7116f40e405c9836a17be30d05e701741a122b6458a017b16181ec05df8ea11c7a54c86d415b32b8e57f0b9497222e34005c8c311a52e2242f873483ce⟩,
⟨6034,0x6b244960fc07a02a00e206a034015c082031,24,0xf7e277ca6c17860e92221cbb911b715663714bb709d619ae33880cc0a971bd45c88b8d089110da1f4c20b876a⟩,
⟨6044,0x3520f907903841b40ba054826c132087,4,0x1dfc45b4b231664⟩,
⟨6049,0x3593a9d0d483f81ee0e807083601a80c9054826410e07d03881a80ae041,27,0x288445e8a0b124c4d846848bc917a0540c6928bbf1cc83c6ca99161d2e52310054b8e6f2db05990b4896681b6e37bcb91171a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨6034,0x359224b07e03d00e206a034015c082031,67,0x1aa8bca8f8a2f2c3b7837013611a662b74a818d091a2a05ec58617a12e225e60a6c1202244e52acbce0deb1bde53c86db939725ae5b84b2216e42db0599cb3416641e2c39bc97317920ed41f4c43687f811225688b948c40236e2acc4fa0d621b3436a0a99001713ac46188d28cd719c42a5c6f517221b8a5db8b8d0198⟩,
⟨6038,0x34dc14007083001500a104c81f40e2041,3,0x5dc08bd86aa⟩,
⟨6051,0x1b50d6488c01f80f907a03841b40d5064828013208704001c40d0030,14,0x68a883d231a522c5fc8ece1e0e514ca9917222e3446188d29121⟩,
⟨6000,0x6f5f4dc24b05401fc0fa07102080c0040005,18,0x18d807c0fc61688383860c1002160c3be06cd2ee018ec31695a20abc2acc54b89f4⟩,
⟨6056,0x36a1b23d36092c1f20f705401fc0fa071034010406c030,16,0xfc61ef842606e71a6634ac9c206d60e9a23bcb7d95882bf85ca4b910a97⟩,
⟨6059,0x1bd713303e80fe07d03b01c40d0060028810406002f,10,0x5af8b9317d62130506080b100257f0b0e8a97⟩,
⟨6060,0xda86c8f4dc24b07c83dc15008003f81f40e206801b00c005c028,12,0x109834cc3f18d2b0e0e4e104f087150e9657f0b949722⟩,
⟨6056,0x6b274dc24b07e03e81f20f407403581aa0c8054026410e07103501a0082030,66,0xa060b7a24ba49d45c98d7b11ba3b7842613611a66540c6848d150d7e2884031070410320958093011d0ef85eb0bd58b0b163620f0ac415fc13e8005cb2096dd2ce059007660db711e05ea04098def29e43b3c9cb16e31fd25e5855995a22e5240848db9121234a335c6710a97230c35886cd0da82a6437a8b91171a⟩,
⟨6056,0x3593a6e12583f01f20f407403581aa0c8054026410e07103501a0082030,23,0x37ac8e717a81bde53c876796e91fd25e5855995a22e5240848db9121234a335c6710a971bd45c88b8d1186⟩,
⟨6060,0x36a1b23d3707e01fe0f907a03a41c20ba05402640d004101b00c005e005,14,0x3738d2b024c1df0a87870d23504dfca7915882e525c888d287ce⟩,
⟨6060,0x1ac9d3707e83f00fc07a03a41b40ba05402640e206a03401800ae04101b00c005e005,24,0x1a1230f068f17ab109820f040593a91bde5eb047815fc2e522a5c6f517221b8a5db8b8d0d621b3436a0a990cd7⟩,
⟨6060,0x1ac9d3707e83f00fc07a03a41b40c005d02a013207103501a00c005702080c005e005,11,0x20643fe88fa2f585688b948a9713e837a8b91171a⟩,
⟨6061,0xd64e9b849622411088743f00ff07e03e41e80e907083581aa0c005d026406c02e,22,0x8f011ff25f2440c88707eb24fa504c4df14fb13c2543c9a908ea23504dfca79171a2a6446188d29121⟩,
⟨6062,0xdebe9b849619006802e81500a004c821c0fa07102080e405c010,17,0x34f1ec20c6c7448e690fc61fcc1e70707137c5c004f097020e961d303be06cd⟩,
⟨6000,0xda86b274dc24b07e03e41e80e906d03581740a804c821c0e206802080d806002e,63,0x51b8887106020ca504c7b083c71a2a3a1c73489e7079c15b42ee97000be61688b81179a2e1626f82bb058310325eb821a0bf910785dc09d48def2f5a23c0b0b055e13e8005cb2016e32dd23fa481091b72c8458a8b2096382c863b30bcb0ab32b445ca4890949e234a335c6710a971bd45c88b8d1186⟩,
⟨6000,0x1ac9d37092c1f80f406d02e815007103501a00ae041,59,0x3a1c83d03ce24503b741ef17000be61688b81179a2e1626f82bb05831442206431a081311f45dc0bd6055e13e8005cb7196e92ca4590076617a82f463fa481091b7224246948c3179615665688b948cd719c435886cd0da82a642a5c6f51722293c5e480cc09d61b8a5db8b8d0c40⟩,
⟨6000,0xd64e9b84960fc07a036815007103501a00ae041,38,0x934127d220c472c8e613022ee05ea0bd196441fd23b30bcb15a22e5240848db8ab31ac436686d4153213ac46188d28cd719c42a5c6f517221b8a5db8b8d1792224252786200198⟩,
⟨6056,0x1bd7cdd092c1c20a805082640fa0710340104060005,33,0x302190a01d421985b7108621302f888020bf41c1805908f0079c160c47d077c08e8477431d862d22f645bc8ba10be0d5455b8ad115fc0abc2acc54b89f4⟩,
⟨6000,0x6b244960fc07a036815007103501a00ae041,42,0x887140c28dc2de868a8b1202f62c30bbf97a32d7e59047f48ecc2e225dc0890949e188040848db8d621b3436a0a991186234a3714bb717a82f145e4866b8ce2152e066000b89d61bd45ca4b91171a⟩,
⟨6042,0x1bd7d3767441800ba05401f40e206802080e8060005,3,0x5c2cbcd09be⟩,
⟨6060,0x3593a9d12583f01f20db064828013208704001c40d0030,19,0x3fb8b5f9365197a3e58bce8e7028a654c8b91171a2042469466b8ce223b647608eb91b7⟩,
⟨6000,0x359224b07e03d015007103501a00ae041,45,0xe6919564304a7906341dbc204c47d136511e05e94684817b16185eb0b88979a13be475c8ec11db29b048089da12272ee05ea0bc50da82e5246dc559801713ac469466b8ce2152e37a8b910dc52edc5c680cc1792⟩,
⟨6053,0x1a6e0a003a01c20d806002a41420990438200082030,6,0x45f062622f620b03550e6f⟩,
⟨6056,0x21d0d403e41ee0e805b82a4110087,2,0x9c18e53⟩,
⟨6059,0x1babd37092c3f40fe07e03681740b605882a40ec0710340180082030,19,0x43583f583ce137c5eac21a083c27525ca454b8dea1bde23c04f097002e0423a84098ab3⟩,
⟨6059,0xda86b274dc24b07e03e41e80da06a82a413208703881a0082030,37,0x13b72f5623a8bd40db725ae204cb7194f22c805b9878b0fe91d9e3c2c7200efe2f4a5688b949021236e2acc8c311a519ae338854b8dea2e444b986cd0da82a645c687379121⟩,
⟨6060,0x6b241f20e106d02e816c0a9050826c13204101f80e806c02c,16,0x1bde53c840092d40f62592c4df916d2e4446949730d9a1b5054c8b8d117b⟩,
⟨6057,0xda86b244960fc07c83d01b40d6054828413208703881a0082030,47,0x200842187ea08681f348e713202f5802c81e711dd117a23c0bd4858311f426b831d862d22de20b08ba10be0d545688afe17290abc46dc55989f4002e469466b8ce2152e37a8b9112e61b3436a0a99171a1cde5c44bd5949e⟩,
⟨6051,0x6b244960fc07c83d01b40d6054826410e07103501a0082030,37,0xd152a0605ec9b097a816184b5cbd196e32dba53c8b200fe91d9e3c2c77f17a92f564484a4f1021236e358800b9186234a335c6710a971bd45c889730d9a1b5054c8b8d0e6f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6057,0x6f5f3a224b07d03a01c20d805d02a414209e04e026410e07d03881a0082030,27,0x200842187b1086802c81e711dd2e0a23b04df88bd11e0160c47d063b0c5a20b085f06aa2b4457f02af0ab3152e27d000b8e6f⟩,
⟨6059,0x1ac9d3767441f80f906d82a414009b04c821c100071034018006c030,20,0x17f220f065e94f22d783e1c7220ede11d423c0b9111a519ae4b986cd0da82a645c6873791db⟩,
⟨6060,0x3fc1f20f207403841b60d805c0280136060,3,0x4e5465f14f2⟩,
⟨408,0x1ac912583f01e807103501a00ae041,40,0x16362c3041e0f962f5623c040997ac2f52475c8ec11db29b048089da12272f4639bc97317702f24469466b8ce2230c06604eb0d9a1b5054c8b948c40236e2acc54b8dea2e443714bb7171a⟩,
⟨2518,0x6b244960f9073836c14807d03a01c40d40680328104074031,36,0x1f6a43b47a98ad616f42c307350169030805ecb4903ce002e3fcc8ee976c25cc5c4442988512f30105c4488d9a1b5054c8b9497222e3440848db8ab31a3c489c90114d8⟩,
⟨6000,0x6b273a224b07e03e81f20e706f03281740a804381c40d40680328104074030,37,0x16a3251c2ef479a138710262efc9b288f003185c445be0af32f3406100bd8017156635886cd0da82a64345cb848bf91b002f045e3084c1a3c57f0b94883d152e37a8b91171a⟩,
⟨6000,0x359224b07e03e41ce0db05401c40d40680328104074030,23,0x72c13280000daa1b1c3be178a0e925db0bb815882e520b802af0dea2e445c689da14d823b647608ea91b7⟩,
⟨6026,0x1bd713f092c1f408003e81d00d80680328104060005,13,0x8a30194206447d136511e0033c5be01690308568855989f4⟩,
⟨408,0xd64892c1f807103501a00ae041,64,0x79a3f2c21412521f402c3094f141b177a2efcb8897062d405990bb60dfc1c20006000b978a25cc5dc05e08bc61b002fe4426083d13ac16208ef09ef23aa47608ed9202244e3478a4f14fb1a2a52c0a85127f1b6a4e9c0cc15fc2e5231002af1021236e2a5c4fa0dea2e443714bb7171a1ac436686d41532⟩,
⟨2518,0x6b244960fc05401c40d406102b8104062005,2,0xbae0ce4⟩,
⟨5980,0x1ac9d37e5d81f20e807083681920ba058026c10e010,8,0x2c965e0c1e607b0288654c881083ce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<95 then (if page<47 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806b00d401a4034006700cc0194bb0806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c0094012402400472e8001180228044008601080208040) else (if page<3 then 0x17802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029cb9f80a6014a5d7c05200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b2f1c02280448088010e02180428084010602080408080 else (if page<4 then 0x1f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db2eac0368b3b80d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1018002fc05f00bd else 0x26e04d809a813402660c1c3ba0132026204c0096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a01132f0e04480888110021e043808687600218042c085010902105d940838106020a041008181020202040007f979001fc03f407e00fb))) else (if page<8 then (if page<6 then 0x2e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac5cec0aa815402a605480a88150029e5e104eb014e029a05300a5814a029205200a390c22e88050c0a10141028004fc09f013d027806a809d813a0272012c09c1747 else (if page<7 then 0x36406c40d801af035c06b40d601ab035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a0332065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0ba9791030c06140c20183030406040c0017f02fc05f40be017b2e7805e80bc817802ee05d80ba0173 else 0x3e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bd037806e80dc01b7036c06d40da01b3)) else (if page<9 then 0x46408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb0f9e07e8b9d01f903f007dc0fb01f5 else (if page<10 then 0x4e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2095c12b025504a8094c1290251028c0940127824e049a0930125824a049209201238246048a0910121824204825d90120023f047c08f411e023b047408e411c0237046c08d411a0233 else 0x5620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d01398272)))) else (if page<17 then (if page<14 then (if page<12 then 0x5de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816602cb05940b24b9702c8058e0b18b9682c5058804b816182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b2 else (if page<13 then 0x6620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c20183030506080c0c181030105fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f0 else 0x6e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067a0cf019d833a06720ce019b8336066a0cd01998332)) else (if page<15 then 0x7620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e70bcf039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba0373 else (if page<16 then 0x7d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f6835703d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907905d703d8178f078e0f181e2978607880f0c1e103c107805e241df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b2 else 0x85610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec))) else (if page<20 then (if page<18 then 0x8d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a043308645d4c2188430085e10b8216842c else (if page<19 then 0x95412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b else 0x2eb0258c270094e09be329826f04dd09b8136c26d04d909b0135c26b08cd09a8134cb96178510421348bcf97a409a2134026784ce099a5d6826604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab)) else (if page<21 then 0xa3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b4ba184ec09d613a827484e809ce13982728e9409c8138c27104e1 else (if page<22 then 0xac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29e853c0a7614e829f05390a7014dc29a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149429205230a441484290051f else 0xb40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b10561))))) else (if page<35 then (if page<29 then (if page<26 then (if page<24 then 0xbc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a1 else (if page<25 then 0xc3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe5d382ff05fd0bf817ec2fd05f90bf017dc2fb173e0bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e2 else 0xcb2196032b86560caa195032986520ca21940bbb97790c9e1938326864c0c96192832486480c8e191832286440c861908bca86410c805e6431f863e0c7a18f0bb897970c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c4618883108620)) else (if page<27 then 0xd181a2c345179b0d121a203438b9c0d0c1a14b9986840d061a08b9510c10d021a0033f97410cfc19f4bbd067c0cf619e833c86782f165dd8ba686772e6019d833a86740ce619c833886700cde19b8336866c0cd619a86c1899a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a else (if page<28 then 0xd841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5a1ab035585261e3c1aa835497622e3014d835406a70d4c5d147c486a52ec05cd035206a30d441a84350069f1f0a1a7834e8b3e0d2a1a7034d869a0d321a6034b86960d281a4c34906910d201a3c347068d else 0xe061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c4))) else (if page<32 then (if page<30 then 0xe861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c183828704 else (if page<31 then 0xf0a1e103c187820f021e0026a877f0efc1df43be077b0ef41de449487780eee1dd83ba877306001dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b097320eba1d703ad875a0eb01d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a28744 else 0xf8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ebc3d707ad0f581eac3d502580f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a0cf83ca07930f241e443c8078f0f1c1e343c6078b0f121e203c38786)) else (if page<33 then 0x100a201040188022f40200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807ce0f9a1f303e587ca0f921f203e387c6 else (if page<34 then 0x107c20f441e177f2ef620ec41d0839107020dc41b0835106820ccb9b97a7106420c4418082f105c20b441617a52ee820ac41508291050209c413082510485df8411975b1044208040f881e103a207040d881a1032206040b88161028204c40908111020203c4071738101a2030405880a101220204038806 else 0x10e821cc439087110e021bc437178010da21b0435977210d45e60bbe886910d05e4c43388662f022194432086310c42184430085f10bc217442e085b2eaa216842c885810ae215842a885410a621484288850109e2138426979d2f4c21300dc884b109421244240847108c2114422084310842104420083f)))) else (if page<41 then (if page<38 then (if page<36 then 0x59a22cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b0875 else (if page<37 then 0x11e423c447808ef11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d32f1a234846888d0119e233846608cb1194232446408c7118c231446208c311842304460178c117e22f845e88bc117622e845c88b8116e22d845a88b4 else 0x125824ac495174b1250465c4938926124a2490baf092312442484490091f123c247448e091b1234246448c0917122c245448a0913102a2448baa09112ea02440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f0b9888fb11f45cf447c08f711ec23d447a08f3)) else (if page<39 then 0x12da25b04b5896a12d225a04b3896612ca25904b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a6894c129625284a48948128e25184a28944128625084a08940127e24f864b893d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d else (if page<40 then 0x135426a44d409a7134c26944d20f7a134626884d089a0133e26784ce899c133626644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26140dd8984130626084c08144130025fc4bf097d028a25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e else 0x13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab))) else (if page<44 then (if page<42 then 0x2ece5d8c5140a27144c28945120a23144428845100fd7143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec else (if page<43 then 0x14c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a976614a8294cbb48a5214a25da85280a4f149c29345260a4b149429245240a47148c29145220aa0148629085208a40147e28f8bb58a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a29 else 0x15362a6854c8a982f2c2a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2cbb78a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a722edc5e84bb68a71033029c03c50a6f14dc29b45360e8314d629a85348a6814ce29985328a64)) else (if page<45 then 0x15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa1153e2a7854e8a9c else (if page<46 then 0x16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add else 0x16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59e8b3c16762ce859c8b38166e2cd859a8b3416662cc80978b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d)))))) else (if page<71 then (if page<59 then (if page<53 then (if page<50 then (if page<48 then 0x173a2e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d else (if page<49 then 0x17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e else 0x183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde)) else (if page<51 then 0x18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186838846198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e else (if page<52 then 0x193a327064d8c9a1932326064b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d else 0x19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d17ac197232e065b8cb6196a329465a0cb319645ce46588cb0195e32b86568cac195632a86548ca8194e5cd86520ca31942328064f8c9e))) else (if page<56 then (if page<54 then 0x1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd else (if page<55 then 0x1ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d492e8435206a38d461a8a35106a18d421a823500b978d3f1a7c3a6069e8d3c1a765e5069d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d else 0x1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d59)) else (if page<57 then 0x1bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc0ebc1d7c6dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a else (if page<58 then 0x2ed8385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd8 else 0x1cae395872a8e542f50394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2c1c5638a87148e281c4e38987128e241c4638887100e1f1c3c387470e0e1b1c34386470c0e17)))) else (if page<65 then (if page<62 then (if page<60 then 0x1d2e3a5874a8e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e821d023a0073f97a21cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c4ba90e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e58 else (if page<61 then 0x1da83b4c7690ed11da03b3c7670ecd1d983b2c7650ca21d923b207638ec61d8a3b107618ec20eb23b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb32e943ac87588eb02e6a3abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e99 else 0x1e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac77517511dd23ba07738ee61dca5e707720ee31dc43b847700edf1dbc3b7476e17681db63b6876c8ed81dae3b5876a9746)) else (if page<63 then 0x1e9c3d347a60f4b1e943d24bae8f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c88f91e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e505d307938f261e4a3c907918f221e423c8078f8f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f11 else (if page<64 then 0x1f223e407c78f8e1f1a3e307c58f8a1f103e1c7c30f841f063e087c08f801efe3df87be8f7c1ef63de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f else 0x1f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc02ef83efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebcbc10fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f92))) else (if page<68 then (if page<66 then 0x201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc2e903fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f587ea8fd41fa63f487e88fd0 else (if page<67 then 0x209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b243a40e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010 else 0x211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f)) else (if page<69 then 0x219a433086590ca2192432086390c62f06431486210c300d8430085f90be217a42f085d90ba217242e085b90b6216a42d085985c4216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f else (if page<70 then 0x221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce else 0x2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ecb95913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e))))) else (if page<83 then (if page<77 then (if page<74 then (if page<72 then 0x2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d else (if page<73 then 0x2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d1012d234246808cf919e233a46708cd919a233246608cb11952328464c8c911912320463c8c7118d else 0x241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef1c5a47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d02e9e473c8e711cd)) else (if page<75 then 0x249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e121b2434486490c1217242c485490a121324244844908120f241c4834906120b else (if page<76 then 0x25144a249441287250c4a14942174925064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c else 0x25904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525681b0c95992b225624ac03ab92af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b))) else (if page<80 then (if page<78 then 0x260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b24bc41778 else (if page<79 then 0x268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307 else 0x27084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e85dcc9b9937226e24dc09b7936e26da4db09b5936a26d24da09b393662f544d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347)) else (if page<81 then 0x27864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c493882eea4e1c9c31385 else (if page<82 then 0x28065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c4 else 0x28845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f2eae50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a029404)))) else (if page<89 then (if page<86 then (if page<84 then 0x29025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a3994722eb251c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a221443 else (if page<85 then 0x29825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a419482 else 0x2a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c2)) else (if page<87 then 0x2a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a819502 else (if page<88 then 0x2b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa19542 else 0x2b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac19582))) else (if page<92 then (if page<90 then 0x2c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c2 else (if page<91 then 0x2c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b019602 else 0x2d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b219642)) else (if page<93 then 0x2d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b421683 else (if page<94 then 0x2e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c3 else 0xb9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b821703))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 38, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6054) : wantedMask i=outRhs i := by
  by_cases hh47 : i<3008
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
    · by_cases hh35 : i<2240
      · by_cases hh29 : i<1856
        · by_cases hh26 : i<1664
          · by_cases hh24 : i<1536
            · have h := outPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · by_cases hh25 : i<1600
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
          · by_cases hh27 : i<1728
            · have h := outPg1664 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · by_cases hh28 : i<1792
              · have h := outPg1728 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := outPg1792 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
        · by_cases hh32 : i<2048
          · by_cases hh30 : i<1920
            · have h := outPg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · by_cases hh31 : i<1984
              · have h := outPg1920 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := outPg1984 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
          · by_cases hh33 : i<2112
            · have h := outPg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · by_cases hh34 : i<2176
              · have h := outPg2112 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := outPg2176 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
      · by_cases hh41 : i<2624
        · by_cases hh38 : i<2432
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
        · by_cases hh44 : i<2816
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
          · by_cases hh45 : i<2880
            · have h := outPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · by_cases hh46 : i<2944
              · have h := outPg2880 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
  · by_cases hh71 : i<4544
    · by_cases hh59 : i<3776
      · by_cases hh53 : i<3392
        · by_cases hh50 : i<3200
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
        · by_cases hh56 : i<3584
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
      · by_cases hh65 : i<4160
        · by_cases hh62 : i<3968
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
        · by_cases hh68 : i<4352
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
    · by_cases hh83 : i<5312
      · by_cases hh77 : i<4928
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
      · by_cases hh89 : i<5696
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
        · by_cases hh92 : i<5888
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
          · by_cases hh93 : i<5952
            · have h := outPg5888 ⟨i-5888,by omega⟩
              rw [show 5888+(i-5888)=i by omega] at h
              exact h
            · by_cases hh94 : i<6016
              · have h := outPg5952 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5930, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank35743) j)) : ∀ i<6054, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
