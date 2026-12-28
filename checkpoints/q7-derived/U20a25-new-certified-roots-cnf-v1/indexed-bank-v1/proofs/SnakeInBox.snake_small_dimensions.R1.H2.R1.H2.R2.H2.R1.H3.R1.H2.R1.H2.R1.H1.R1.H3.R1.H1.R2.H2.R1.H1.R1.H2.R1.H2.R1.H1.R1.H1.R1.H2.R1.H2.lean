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
    let pair : Nat × Nat := if page<95 then (if page<47 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x19d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0907025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,521) else (0x202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010102a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c02018070807050701061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f090810031503050d00,488)) else (if page<3 then (0x1d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040301af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201f008070315050203f131f9041f0e2f4010080201c304190304019d5b30e672020c2f180f0a100b0301ef381801a807211718080433b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b0220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c04455729070302e933ae430c1020111807090201872d02a52d32a8045c350803378a010603c0042510030c060133a155081311033c07022f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c05023808050300,581) else (if page<4 then (0x2f8502b301b7092f05032d33fb01b73018050333ac09760302021107032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a080230a302a3473907091f113818130b0101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233fe07020e040501a708020707020f070301e0100b030401e001100a04380c050800,580) else (0x1ef010801bd2001b608120807120e090201da071f030403050202021b060401d603050210080719080332fd28580827050433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0202bd30a302cf6427070909011610110c0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b09180318090133e9600711070d04072e160a01039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d3712807210504338450204709172807025a30a403d109070201100e111f0b0201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141414050800,611)))) else (if page<8 then (if page<6 then (0x1e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090102d22eac02cf1c48270713080430fe02cf543707090a16102c0a0101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070204872ee903a728084f060333c6280f06220811070231f3207008040231e12820441c11072b0801028f021d11020a0229080101805b150c03091728080130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d08072005021f01402830050332f003a641071424060331b87a064017050301b728081804023485120807110f060201c11e02042e33e776060417120e24050a00,596) else (if page<7 then (0x2df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c0501018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c0a02019f2f8502cf026227105c08015b018631ad01f0030c090810201f17011807551001018732a701804b0c07020709530a01018732a701804b0c0702070a520a0102ba33bd14532450060133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220070333f20c0702071101024809012d2d2e2d3284141101f807031e17780d022d34b2042054111f070235aa07010502041d070235a60b010705050301e131802d01f00e0a07270a260d0b0802031c100233a34c030c1018060202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a0101e0100807040301d709100b040341050800,627) else (0x2d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e320100806010181060800,352))) else (if page<9 then (0x1c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b0201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f0602018e322117070503018e3217220404018e32201801060f070201c0270a0e180702080800,600) else (if page<10 then (0x35a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e080700,568) else (0x20023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d031c0207060236cc4d1f0203040d0701083802022020020204a201036201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f071208071928080900,392))))) else (if page<17 then (if page<14 then (if page<12 then (0x34e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f38018621050536ef1008070811060336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050430bf02b71001a8040501b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0133ef0f071208071917080230a403e102380710060201c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a080101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010132a91d42030210100202180103080840090400,432) else (if page<13 then (0x1c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b41040436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c41060401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c60b0200,526) else (0x1010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c040d0400,408))) else (if page<15 then (0x30a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a203043180202071040201b5442eab02d2070a07090f1918116f0d022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e020f0400,410) else (if page<16 then (0x2e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a12020408090101bd12111f09050601018d33201807050311080030a302da40080199050132af01032eef038a20080189050131e601022f31b9018003012ec602be0a0707020f3f08022f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a015a01f930fd110707110f0a150a035a01f930fd18040a01f930fd070a0707020f0f0a1005140d022eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05015a01f930fd1807200a15021207030c0702114711012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f0302043806015a019f5a2eab02d218270a1811460b0231f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a10018918100700,606) else (0x2023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b4006022020020233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030332a2374003021030020230b801c00197030320200202200103101010030101e230fe02ca0709111f48180702380c0233946d13601f0315290f110a00,412)))) else (if page<20 then (if page<18 then (0x404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070132d93303d7280b0617070236e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d03032e30ff01f00f09384f0703101040030120010310023e030120010310043c110400,495) else (if page<19 then (0x2040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380804150400,442) else (0x31fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b917390503019d2f8601b10a01b60a2010080709016f0d01121b53030101b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a73831280401019d2f8603a3077005022eac03b32730101906012f85028b43250b370e083f030608180d0130a303a317086110060101cb442eef02d21838030e1146020f010f080f01028e01e32eef511a5004019003110707020305070f091108070a16301112061b013288010431db047c030201f7319f38060e700602308601052fdb01fc156f040232ae01804f102011041008022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c050901400103200404170400,515))) else (if page<21 then (0x32be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108023298710b05205717070132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050131df403a400602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01a201a93f05130d07032eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579180900,491) else (if page<22 then (0x1c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a030320010308010334ef0110030230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e6927190500,413) else (0x4331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202005021509071902050e0b0609010180601f060338060230fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c03030180601c02011b0600,408)))))) else (if page<35 then (if page<29 then (if page<26 then (if page<24 then (0x1c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e10050131b7186806120c06012f8504ad02022eef0390019d021c0500,465) else (if page<25 then (0x30851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f0303202002020408103f0a070f0208010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c101e0700,509) else (0x1eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f05050706020180601f0309053007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e072908012eac028b0198101b0504028b654312090c060332ac0180470830050232f003a740030421172108010180400b34031e060135ec10102638051c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a0702018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110101875a30a402d101051303020402020b200b020411073f050b160235f7630c10061d030a11090132e102c908018841050230e60180063d0419060235af3c473804035b30a302cf03051406022f1111160c0432ae018018101b0c301108020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f040432ee1031601f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f09200900,629))) else (if page<27 then (0x1b5432eac6b01e30c280188080231d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030331ba20180703070718080332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204328804084f040230aa019f10340f0611070332b809084604024040020201f72eac028b01a8180f3007022f850104432eac03ea03032eef03905a030330a3039a0848040331d9023b03032eef03b302042eac02eb480304329c0602043288010531db010502043703032eef03bb020432880c2f0303202020030134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800103400818030102eb1f0302050e180307500a0201b5019d1731ba0e2a070307071107570a160f0134b1370203018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f4011072039090132e95f210f52022507025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c30200800,441) else (if page<28 then (0x36de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c030080703022407003f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c848020231ba2513070307071877090132b801037131b102032eef03902303032eef02f03f03042eef02f03d0204086f07016a010127041418096706013f0406070711080a65090132b80103432eac03b303032eef039023370402712dfe03bb03032eef03902b0303328a010430a402f03d0204082f070231e40718050c2d060231f0054a0a040301b432ee112f181802080803400315180307264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830210400,447) else (0x3f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c01023808020204040201400202250400,340)))) else (if page<32 then (if page<30 then (0x1b431c401e70502041607056c0a0133bb010332cf40020332ff10020333ad070920040231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180270200,473) else (if page<31 then (0x33d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080133d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432ca010432914f37030302fa2130030333de4f07090402300808030133ab0801f106081928070230a402a301af0f211906022d34a30711101a070529024f080c0236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b4010532970c02040180280600,451) else (0x1fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b0401328501800a0301329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf4020630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f07012d35b8020331d9018f020310010308010301e334dd02043485012020290500,443))) else (if page<33 then (0x81820030101f00c03211d050101fe010509131d12070130010202e943308701ff051309019708033e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c040201022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f0918202c0600,391) else (if page<34 then (0x1f10608090117060235af7c0f090315060232c502e802027a0f0907045a318f01e40318090335080802bc318f01e4031809030c29200f0702081020100135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232f31b104011162107025a32f00303110709031d18200f07020817100231ff01f00f031e050333b301f00e01051c07070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e21030332ae5807091817080812073f0b0201f72eac028b01a818010e3008022f8501db3001cf060a20070201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e070102d22eac01b10201b707041e100f03160c04019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050201b5019d31d930110f2848080334a77c0708070218180107300b00018001010e024003013c010110010302083803011001030220202f0400,619) else (0x1ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f08020390235703024040020201f72eac03da03034a01033392023b0303339801042eac03a33703032f8a02c93014330503019d2f8603ad022b05032dfe1b38024e01af0502110b3d280c03019d2f8603bb1f0403019d32b81018040301875b30a302cf03051307042d1111160d0332a9180a150403100103028b3f081818202003090c300b0231f201d429020c0c24070234a2093769040334ac3505051748060334a240482117100601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c6010532911837300709060101800103400808030134a220204838050301f9328f030204010e03150908201f0a06311000028e33a11b10084906042c33a1140707020f110f03021d070f090f0201f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f05051720300700,510))))) else (if page<41 then (if page<38 then (if page<36 then (0x33019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb203957c0402712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18040531da350a0e090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae1837030230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c02020818020201d301fe0108100a0620310900,428) else (if page<37 then (0x420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b0202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b0602018733cd0305041006020f0902070e220e0201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b7064208260206027501af112a070e06040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133c806061b211110362a090133f501fe01050c1016061c280a0101f807020401fe01111020360600,565) else (0x1ff050d0f0f1206010f08400e212211070132d42555065705022d34c20240260830070235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a060202e832932807071a06032d33a901ff0819050334ba40291018050301b4339501401916060434a20f3148040534ed3601060f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e15141605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c070810200901370a00,538))) else (if page<39 then (0x40c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070132f102041e01710829080101b633c60906013069070235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d4730711100f12370800,509) else (if page<40 then (0x8200202021e2003014040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f02070906022c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070101f807050c11050233d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301f807140d0f050233d401f8071110010e11080101ff03020c0720060233cd7c07071811080908015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d210707720701400103081070370400,510) else (0x1fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b07090133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30390400,494)))) else (if page<44 then (if page<42 then (0x2ed44302b34804042ffb01c106083a0e28202109010110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c040301ff03060810200601039a0206010508040408040a02056502144005000180010132e15201f807141c12780801172ed9018a01c03f05040831400a0102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060133ac04086503091325080101fc0303011d203c0700,506) else (if page<43 then (0x2f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050301fd0f3005020218070201c03f030e04032d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a18050301fd3f0502110960070101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0131c2110130070712070201f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f5108011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e480901061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b400400,561) else (0x40438030131d240330233050134a50477100402020e020232ae5f211807081c0703040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c02020818020210010301f72eac028b01a81b0c1020080101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070133cd0183081a04022c31f401ab070f0709040b2010120a0c0e0433d47c080713050201ff050309040330fe02cf018b070211060201a00f02070a050235ad0184010b100716070132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060132f301831020040233d851019304180502019e32a929061f050333cd7c07071805032c5b01f630d90188771807042c5b32cf01ff1107071108410a00,537))) else (if page<45 then (0x18010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040201e333cf086f040233d410644004015b34b60864023e060135b2185f04040202023c0301020638410400,345) else (if page<46 then (0x8040c03011b02d10189030330891b5101f94050200702081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e223f050132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e02470400,401) else (0x2d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120040c490400,365))))))) else (if page<71 then (if page<59 then (if page<53 then (if page<50 then (if page<48 then (0x40878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d129087d06012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f06013201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c030306084c0700,467) else (if page<49 then (0x180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a08030e09071101091622080202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e06013806030f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e03012001031008784d0400,405) else (0x33c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703101010030104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f060318500600,366))) else (if page<51 then (0x2021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04022eac03902337040334d001045b34ce020433f6010433d47a1807015906002d2ec5018003012d5b34a22068040b12080101f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602020101f80106111001570700349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c04550300,369) else (if page<52 then (0x34c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e0501349501042f3493067a065a060001800101028f2eef02d33d233f060108021e030108041c590400,377) else (0x8650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110690501039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e0904043008020705050806052407021404060b070821070201c90711070908181840090131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a090306070a070603201805090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f31080101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19100f08033199505004018c07180b0620040c01030b0a10021f050c010e0a170111070a025b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118600500,573)))) else (if page<56 then (if page<54 then (0x6f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a610800,337) else (if page<55 then (0x2f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010132fa2b4f10040108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a7010431df02284f0f050201e333cf018707016906006f2ee50202592ee30180030101872c33a418071119072207030c09680e0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030106650200,395) else (0x2d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020333b40c0241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f310e090134b109403106080601358a010334e10180066a0400,394))) else (if page<57 then (0x7c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af094031050130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d0180720300,423) else (if page<58 then (0x2eef02f055030101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e0180603033506030111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab020101800501024040030101cb04021f0c03033e110901018119d60205018319d504027c047b0700,456) else (0x5f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f070302ca4603071001030b0803308d02d70a201005050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f020101870a0033e6010133b801860200,535))))) else (if page<65 then (if page<62 then (if page<60 then (0x2ca46030711030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010101cf0107019f291108071f060202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e0101870900,448) else (if page<61 then (0x18070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090102be0117020f050301e010090604031b01830401ca22040807040401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a08172006032fd81b4f01fd020903090c20130b0301b709310e040301c001370304018801b60a310707060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f030431d02817030707170703328801cf11071921060402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04080a01870700,530) else (0x1c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405030a0e020807082107036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b71829030402d3061a03050609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f070301b007110720110e0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090f01870800,440))) else (if page<63 then (0x5a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b07010f0c0d0b041929070102b6010702af050901211728070101b70a040c040b20070201f709190f081806020804030d0b04110f080201b728080a040302b1070831040402b8081021090e060202bd100206110e0208071906032001c01807051406032d32fb01df0305338701d0020501c31c02050a0e0208071108070331c401b60a1f120504070402a507073a01070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060131f202b10e013003150919090102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f1107170118070101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f1070304101201870700,500) else (if page<64 then (0x19801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024001870400,514) else (0x2020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6291118071101880c00,500)))) else (if page<68 then (if page<66 then (0x2bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050302d90f1217040330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a06010804032103090f180802029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e030140040c01890400,456) else (if page<67 then (0x1c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b0200,416) else (0x30010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c03018d0500,382))) else (if page<69 then (0x31d802cb0711071819100f090140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101b907201906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e02018f0400,420) else (if page<70 then (0x2a81804031130060102a10303152905040402c70904031904061e090102b937040c040301ed1804031904060604140a0102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290070920050101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101001910400,395) else (0x38080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002b0250308043506010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad180403113001940700,418)))))) else (if page<83 then (if page<77 then (if page<74 then (if page<72 then (0x2af010602a81d07030402ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d09011010020101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e0201970400,406) else (if page<73 then (0x22002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c3001990800,357) else (0x232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e0403112707014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f2106014001020420019b0300,434))) else (if page<75 then (0x2060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f060318060104111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830019e0700,416) else (if page<76 then (0x2a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f1020220083801a10400,394) else (0x2e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa080601212001a60700,399)))) else (if page<80 then (if page<78 then (0x818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010310010302ba010402ab09020308200202021e0202041c020201f8070315040301ff030213182006010c030507150c0318080102ac0305040808081808023199300801fc030504100611091701a90d00,423) else (if page<79 then (0x818200301018731ca0203103010030140020e03014004020202020c0301019d31e0300709050102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070101ff05040118050301f00f090316021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b00900441a940202441a9302020e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f03061823060110010304202001ad0400,420) else (0x21030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a080131ad02a003050410061109090a01083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a11070701210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c2001b10400,434))) else (if page<81 then (0x1fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032001ba07003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e1107023801f90605020a0e020f1101b80b00060240030101f80304030e31060108103001b70400,492) else (if page<82 then (0x18010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d2001bc0700,398) else (0x2b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c0401c50400,316))))) else (if page<89 then (if page<86 then (if page<84 then (0x20010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f011001c90500,333) else (if page<85 then (0x2a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e021001cf0400,324) else (0x34e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018070101d90500,344))) else (if page<87 then (0x288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b01e40600,315) else (if page<88 then (0x1f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029002890200,278) else (0x1b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a90200,278)))) else (if page<92 then (if page<90 then (0x19d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b902cf0200,278) else (if page<91 then (0x1870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a102f70200,280) else (0x5703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c03990200,247))) else (if page<93 then (0x3c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c03c50200,216) else (if page<94 then (0x2d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014003e90200,232) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a50200,175)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6054 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6054, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨345,0x359224b07e02a010e071035015c082031,25,0x7f9146655581ed0d3a02b22dbc3c288d2116848a858b0e2d15a636c03ea8b9e159e3838bcb08dc116e20302158017⟩,
⟨283,0xd64892c1f80f4070036810e071035015c082031,32,0xd46046cbc18b6f19864d009a097752ebc5b9cb728eb21da40f840ad0d471a745e786fc8b161b602e785678e0e11b810ac00b933d02b238b45699796⟩,
⟨2222,0xda86b274dc24b07e03e41e80e807083681ac0a904381c4082031,13,0x105c22600f84bbe08ae117056c0848922a11b822dc2159540⟩,
⟨283,0x6b244960fc07a036810e071035015c082031,47,0x256052f893d18565388a128e57184253dcab80e1d296052b8bb3141928083b188350fad1db62dbcbc708ae2a80046cb4d97a5194642449150e522f3c372470015b01b602e7870708dc116e2320567933d02b238b45699796⟩,
⟨346,0x6b244960fc07a038010e071035015c082031,49,0xc2118543c7c33f03e123a81a780ad0cc31a8e4d0469d16612f4a37e458b0afa1ca45e786d8042b1182005cbc70ee3212248a8b7296da2dcc3eb45b788b22aac49dc94d811b173c2b3c6e48e001c1c56c099e8e2d15a62370bcb0159⟩,
⟨283,0x359224b07e03d010e071035015c082031,49,0x6ba07c2198846b0ad227b455c0ac094131f6c4d0ca60815a2ec05d688350fad16de5e38459124b2498493caab1277253654a408d933d02b2328c848922a15f42920729179e1c5a2b4c6e48e002b6036c05cf0acf1c1c5e5846e042b⟩,
⟨345,0x1ac912583f01e80e806d035819208603c01c4082031,32,0x203a22aca018dfb280853009a015b01c1c5e74b1017a51bf22c58729179e11b839a0b71175b2ee639e0bab0e64267a22d0bbe0e69212248a87169796⟩,
⟨283,0x1ac912583f01e8071035015c082031,20,0x112e28bc73f9277253605645b788b82ef839a408d8ca3212248a85698db0173c2b3c7071796⟩,
⟨346,0x36a1b2312587e81f80f907b83681500710308104060028,35,0x20703a1088018a020e86c714251cae4ffca01167a0cb624f449c87862efe14244a38a140a0a14e43268a480b381a8c9150afa1ca42c582be8d472c405e94bcf0785⟩,
⟨346,0xd64892c1f80f4070036815008703881a80ae041,65,0x147b17ba460c5f78cee0cf43b1c627970d23325d7cbaf090e124050480ad17612ddc4fb849c878614285dfca6005050a122dbcbc70a76128e14e4502859c0cb8196c32686a31a8e34e8b1016612f4a15f49150df9162c2be85240e522f3c38b45698dc91c0056c06d80b9e02361e143ea8acf1c1c5e58a8e0ca3⟩,
⟨1628,0x34dd9d0125850015009803e81c4082030,3,0x1af032e0b16⟩,
⟨1634,0x26612583e81e40e807083681b00c905c0280132087,2,0xa5a8f76⟩,
⟨2219,0x11083d01ca0e106c035419a094,3,0x4600a4414eb⟩,
⟨1628,0x1ac9d37092c1f80f907a03a01c20da06a82a010e0710240104060028,38,0x611887429c42f744558b6e0cc44ff83a8893d2824509442717662ec055c0b5f96be20b03ce87bd0afb232647e432e14330f0e56c0b1017a5212248a858b0e522f3c5e583c49540⟩,
⟨2222,0x3757a6fce8892c1f20f407403841b40d806482e81500a104c021c0fa07102080d8060028,35,0x3b1c487170d2de6316ca01175e2ec0021472b883b071c20e83a100b512720eb450a05390b38196c32688690dcc5748b1017a50afa48a858b0afa1490005c3c28786⟩,
⟨2770,0x3593a6fce8892c3600f907403841b40d106482e81500a004c021c0fa07102080e8060028,28,0xe84210005a887307b019d4610911d0d5c2f74a581161295c56c0b10167a2f4a5e78bcb122a1bf22c5857d0a48002e1e14aa0178e⟩,
⟨2811,0xf007202000e807083601aa0d0064828010e060,3,0x52346968fbd⟩,
⟨5102,0x6b274df9d112583fc1f80f907a03a01c20da06b03241740b8054026010e07102080d8060028,24,0xb4e38e056914b515f65c34bb0975e2eb65bb4a089413281656c02be951c1ab824f445715401ca45e78bcb1570⟩,
⟨6054,0xcff85001f20c005d02e410004101e00d806001b,6,0x50a05a21272214c9f08a05⟩,
⟨6055,0xdd5ea744cc24b0fc83f81f80f907403841b40d806a83401920ba050021c0e2030,15,0x308c43a14e217ba51f057d8fbd284a5cecb8697612ebe5d78bad8d5c⟩,
⟨6056,0x37af9d112582a013007f03e81c408203a01800a0040005,18,0x3e0329103813703a1062c107414e4384865b0c9a58802be922a162c2be85240785⟩,
⟨1256,0xd64e9bf37424b0fd078032018c07e03e41d00e106d03541a00c905d028013008703f81d80e206e02080f8060021,23,0x13a01d485070b2c14e453008532b605880b4d97a50afa2c5857d0a481ca45e78bcb17802a805e3822606ae⟩,
⟨1256,0xda86b274df9d1133092c4620fe07e03e41e80e807083681aa0c905d02e016e0a8050026010e07102080e8060028,42,0x7e9035c1de40ca440e0128105a1d0841d04e82e745d84b86970a1f7a3658a400d8e2af24ffc70e94122f4e2b48b7696ac2d7056c0aa0178e0f0c285076986ae2f50395c00b8e522f4a5e78bcb0785⟩,
⟨1256,0xda86b274df9d112583f81f80f907a03a01c20da06a83241740a804c021c0e204101d00d8060028,26,0x763116109d03b4c35717a812722850ad800170f0a24f445715402f4c1e185240afa1ca42c582be96202f4a395cbcf1796⟩,
⟨2222,0x19ba125850013008002080f0076030,7,0x14e442984df0b4415f49150b16⟩,
⟨1256,0x36a1ac9d37e7444960fc07c83d01d00e106d03581920ba054026010e07102080d8060028,16,0x27dc13a0bd3057d162c5470457078514902be872916202f4a5e78bcb0786⟩,
⟨1256,0x1b50d64e9bf3a224b07e03e41e80e807083681ac0c905d02a01300870388104060028,31,0x3f481ae0ef2065220707648128105a1d088b08ed3106c1ab837308530ca8251c2740a14162c005c457078514902be872916202f4a5e78bcb0786⟩,
⟨2770,0x19ba12585001760980400104078030,5,0x64d0a721ae42828b16⟩,
⟨1256,0x6d43593a6f12583f01f20f407403841b40d606482a01300870388104060028,16,0xa72193428486bc2efe13a056916202f4a2c5857d0a481ca45e78bcb0785⟩,
⟨5102,0x9984960fc07c83c81d00e106d03601920ba05b8264128087,12,0x296a509476317612d865af8ab80ff01d2e3d2c8fc8ed8⟩,
⟨5102,0x19d112583f01f20f207403841b40d806482e815009904a021c06c028,11,0x208c9b908390e962850407893912744fb849e8786⟩,
⟨6055,0x1bab07e03e41d00e106a8300132087040010406e030,7,0x3ce837315700ca821384a39193⟩,
⟨5102,0x1ac9ce8892c1f80f907403841b40c9054026412808703880f006c028,27,0x24e83a58f4b016a3fc01f096c322603b1833114b5248250c89bd93ee2b605e949150e522f3c5e5800b87852a8047e476c093d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨346,0x6b244960fc07a036815008703881a80ae041,39,0x5094bb315700cc4416079d11ee28664fb849e97a7232647e42740b6f0cb855000ad151c194642449150b1615f42920729179e1c5a2b4c6e48e002b6036c03ea8b9e159e3838bcb011b⟩,
⟨1256,0x19ba12585001b607d0388184082030,8,0xa72193428306a31a8e2c5857d0a48⟩,
⟨1628,0x19ba12585001b60980400104078030,5,0x5390c9a141835d8b16⟩,
⟨1634,0xdd5e90b3a397612583e81f20f407403841bc0dc06482a013208803e81c408203a01b00c0050005,20,0x10741d0872b80b527be0f8432d886922601b988020939127a5880bd28b1615f429203c311f9⟩,
⟨346,0x359224b07e03d015008703881a80ae041,42,0x3730d1c0ca821384a386621db047e432e14c11a7413a05b787872aaa28ccaaa124b2498493caab015a0f0a56c0b1017a524542c5857d0a481ca45e787168ad31b601f545cf0acf1c1c5e5808d8017⟩,
⟨1250,0x6f5f4dc24b0db06401ec0e0058029813008804381f40e206102c015c082030,34,0x7e9835c18b60ca440e067e09c418c82fd860f0a063d34488092c2cc21c2453b065b07c2022c00b8aed126e5dfc2848539128e193435197832c402be858b0a48⟩,
⟨139,0x1ac9d37092c1f80f4070036813008703881a80ae041,61,0xde2110031408340d8e284a4ff89ff940209c45adcbb096ee2dcc5b887590f9f22943b4849b83e12efe24f404585092918330c4a385390cba19343518ad215da5e0cb10167a2f4a42449150b1615f42920729179e1b92380070715b01b602b3c08d8017267a05687168ad32f2c54706518d3a⟩,
⟨1250,0xdebea7737424b070034419209804001f40c20570280104060005,22,0x1f0808522be0e185ee84dc0a0e2fbc2fc05390cf4196c32686a32f005748b1016610afa48a858b0a48⟩,
⟨1256,0x1b50d64e7fc1f80f907a03c01c00da06483001740a904380fc06c01b,6,0x49c8a14123e168853b14c0⟩,
⟨1256,0xda86b273fe24b11483f01f20f407803801b40c905d02a4130087040010406c030,20,0x20ec45208a383e108081a8832d84e82c405e94bcf057d212248a858b0d3a1f5a5b9499e9796⟩,
⟨1256,0xda86b273fe24b11483f01f20f407803801b40d106482a4130087040010406c030,14,0x8b1911e24824dec9cc84e8127a48a858b16eb1f5a5b9499e9796⟩,
⟨139,0xd64892c1f80f4070036813008703881a80ae041,47,0x2f7403f915f0652049c40e03e10ff6101035108530ca8251c274178209c43b1c627970d2682530076d8b6f2f1c022c69d16202f4a37e458b0afa14903948bcf0e2d15a6372470015b01b602e785678e0e2f2c046c00b815a⟩,
⟨1250,0xd37092c1d00e106c03241740a904c021c082021,8,0x1dc2452835706bc0dcc42449151783⟩,
⟨1256,0xda86b274dc24b07c83a01c20a904c021c0fa07102080d8060020,41,0x16b72dcc3f447598ef222943b481ae03ad07c20ca440e00b60fde20b02748f9f126c5e14bbf85070a1214e4384865b0c9a2c5800b933d2f005e2050988ae15a45e0c5240afa2c405e94bcf1796⟩,
⟨1256,0xda86b274dc24b07e03e41d00e106d02a4130087038810406c030,29,0x142522da55c07459761281a5b90b710eb322943b4835706bc0dcc13a049e95b024544cf4aa00ad22f06292057d0e522c405e94bcf1796⟩,
⟨1256,0x6d43593a6e12583f01f20e8070836815209804381c4082030,23,0x3ac88a50ed228321ab835e15700ca821384a384e815a45e0cad816202f4a2c5857d0a481ca45e78bcb133d⟩,
⟨1257,0x6d43593a6fd2167441fe0f907403841b40c9054821c07e03601800b0040011,22,0x428c5b071c3b1c3f5970d12185d78bad941926a455c0ad815d22f4a5e78bcb0017267a550076d8a76⟩,
⟨1257,0x1b50d64e9bf4859ba12583e41d00e106d032415209804381f40e204101b00c0040011,41,0xebb12585c28b7396f31d8e3b18a570bdd1e9a026c7cf860f09b81fac316083a1cae13a405a95b02bd815f491500172a805e3876d8a760cb65dfc28485390c9a5880bd2979e2f2c2be858b0a48⟩,
⟨984,0xda86b274df9ba12583e41d00e106d03241740a904c021c0fa07102080d8060020,25,0x10782290451c1ef83d8075a0f8427485070a721934ad8109124542c58aa01780142822b85240afa2c405e94bcf1796⟩,
⟨984,0x6d43593a6fcdd092c1f20e807083681920ba054826010e07d038810406c030,14,0x83c11481d8c451c77091610d5c1b981ec15b0212248a8aa00edb⟩,
⟨1257,0x36a1ac9d4e892c1f20e807083681a20c905f02dc15208703e81c406c030,19,0x2430bad941926a4395c43a0e54184253dc5ee94b0295c56c0bcf1796267a550076d893d⟩,
⟨1629,0x36a1ac9d37e7fc4960f907403841b40c905d02a410e07d03880fc06c030,15,0x2430b8516e71d8e3b1827489391428168853b15b00afa5500bc70edb⟩,
⟨1257,0x6d43593a9dd2167fc4960f907403841b40d106482a410e08003e81c406c030,18,0x41693951080395c4398e54184253dc5ee84e9296052b8b3d17a52f3c5e5849e8939⟩,
⟨1257,0x36a1ac9d37e90b3fe24b07c83a01c20da06482a410e08003e81c406c030,18,0x970123d12184038b8516e71d8e3ea876304e91f3e24e4ad8122a267a5500bc70edb⟩,
⟨1634,0x1b50d91ea741e80e806c03241700a904381f40e206d,6,0x7da0d7817ba36045fb0de2⟩,
⟨984,0x36a1ac912583f01f20e807083681920ba054826010e071036010406c030,19,0x290c2d38a031428214c274865d2f040f60b1017a50afa2c5857d0a481ca45e78bcb04e8⟩,
⟨984,0x1b50d64892c1f80f907403841b40c9054826010e071036010406c030,26,0x40787fa12185c28b738ec71d8c5e08a5a8ad2248249001ec093d2b605880bd2922a15f42920729179e2f2c55002740edb⟩,
⟨139,0x6b244960fc07a036813008703881a80ae041,42,0x98115911f4036386f20de71100222062d8ec72e1a5d789a91570109c0f603310edb16de5e382741540011659e8bd28b1615f43948bcf0dc91c0056c06d80b9e159e383808d933d02b438b45699796⟩,
⟨984,0x1b50d64e9b84960f907a03a01b40d6054826410e07d038810406c030,44,0x7c202d88a4080612664b8080708fa2efa3e8051a94332efe4f6849b8ebb28245d80bad15702d7c3e1482c0f3a1ef43db443415b02c405e94bcf1796212248a858b0017267a3b5c90b91932a3834e86a28afa⟩,
⟨1256,0xda86c8f53a26612583e41d00e106c03441920a904382000fa07b03881b009a030,20,0x2ebc4c089a915911f40395c43a0d8e1bc8379c71f8c2111002220a5a94b018b659e8bd2979e⟩,
⟨1257,0xf207403841b40d806803241740b804d8264110087,4,0x23c05b247bb0ec6⟩,
⟨1256,0x36a1b23d4e89984960f907403841b00d106482a410e08003e81c40d8030,6,0x71d84e829ee2f74a5814ae⟩,
⟨139,0x359224b07e03d01b408703881a80ae041,42,0x88f137b273244c0b7684e91eec3ea876304e80cc42dbcbc703d8127a5e9c69d12171dae3514045951c194648a86fc8b1615f43948bcf0dc91c0056c06d80b9e159e383808d933d02b438b45699796⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨984,0x6b2753b9ff12583e81d00e006482e815209e04e026010e07d038815c082030,52,0x21ea3c9c8a410201df24e781f08cc3105a021472b867e1f8018641c3062c0c6453dc3080bdf17b6139c5f785f81f3e19e849c8c50142824f428105a214ec251c29c865b0c9a1a7869d15b02ba45880b3097a52f3c5e582be8b1615f4292000b8edb⟩,
⟨1256,0x6eaf4859bb07d03e41e80e807083781800b805b827813809804001c40d804101e00c0040005,16,0xf8139c19486100fee18b041d0e5727be29d829c87090cb61934b1017a5⟩,
⟨1256,0x1babd2166ec1f20f407403841b60d0064830015209e04e026c13008704001c40d806002080f006c030,18,0x9a1975d1d765b9cb9c97372e78348037304e81272005c99e924f24985e0876d94c1⟩,
⟨1629,0x1bab07e030010006c02080ec06001b,9,0xa031486214c2d385a22c405e945240e52⟩,
⟨1256,0x6eaf48424b07c83d01d00e106d832415209804382000e206c02080f006c030,12,0x296a13a049e8b16253649dc927922a0cb85880bd28d5c⟩,
⟨1256,0x359224b07e03d013008703881a80ae041,44,0xdcc347032a084e128e13a050a065d0cc453046ae03d816de5e38bc197820cb85880bd2857d162c2be85240e522f3c372470015b01b602e785678e0e02364cf40ad0e2d15a65e5894d943024ee493c045922a⟩,
⟨2335,0x6b274dc24b07e03e41d00db06c02a41320870400180082030,32,0x22da1ac0690065b2e7229d8755890a127a24e04270a131a3828c043417832b605880bd2979e2f2c2c5899e929b286049dc927922a2f0a555876b8d3a⟩,
⟨3879,0x37afa42ce8892c1f40e807083781b80d806482a413c09c04c821c0fa071036010406c030,23,0x20f044407eb089202d41f092512f0424e4484865b10d244c03731004127a5880b3d0b1615f4292000b8ed7⟩,
⟨139,0x1ac912583f01e808703881a80ae041,45,0x6e61a38195042709471e4e285032e866216de5e3848f8b601a743514274178624964930927955624ee50c094d808b267a0568bd2857d24542c5857d0e522f3c38b45698dc91c0056c06d80b9e159e3838bcb011b⟩,
⟨346,0x3375977125850015009803e81c4082030,10,0x2c185170a2419d4283857d24542c5857d1780⟩,
⟨1256,0x359224b07e03e41e80e806b02a010c0710240104060028,46,0x90012742af248ac9ff91bd127221784270d3a280650106a291f902b4530050a151c16de28d0a190e7f0f0c1db03c295b02c405e9458b0afa14903948bcf17961cd05af8bad8e782d8c3994bbf977d2ef839a4848922a⟩,
⟨1629,0xd64e5dc49623010007e01f80f907a03801b40a904c01c4090041,11,0x2dbc57693401a745880bd28df9162c3948bcf1796⟩,
⟨1653,0x337597712585001300900400104078030,6,0x29c864d0a0e1ab8bc00b16⟩,
⟨2142,0x6eaf29224b07e03241520890400104060010,14,0x308051724ba19502ea977e0a7214481f003aa2c405e9458b103c⟩,
⟨2797,0x6f5f37797712582e813008003f814008203c0180080022008,16,0x680136c3fb8a140c5820e82d105390424196c32695d22c4015f49150b16⟩,
⟨2142,0xd64e5244961fa0e403f81f80f707403841b40d806a83241740a904c01c4082030,27,0x136c1f583f207f22bb4224885e0cea40f0162102f296a5094b1017a50afa48a857d0a481ca45df072b893d109c2c58bcf1796⟩,
⟨3879,0x197712585001760980400104078030,9,0x5390c9a140835985b624d015f49150b16⟩,
⟨1629,0xd64e52449623010007e83f01c807e03d01d00da06b02a41300780388120082030,24,0x16de219c42f0e572ae04d406fd95400cba5470ad80e0e2f3a4cf47168f272ef8292057d0e522c405e94bcf1796⟩,
⟨2142,0x359224b07e03d01d00d6054826010c0780388120082030,19,0x1ae833a065d2c405e94729179e2f2c39a0b85175b2ee639e0bb18e652ef839a4848922a⟩,
⟨2151,0x1ac90e406602020f707403841b00d506482e0152099,5,0x12bd205e3fc48219193⟩,
⟨4928,0x359224b08083f81f80f707403681b00d605c02a41320860388120082030,43,0xfe43078220237a11241621170074e4008a1291e0146850c849b978316de219c8c9951c2ba45e94b5f170a1cf05b18bb18e652efe5df4bbe0e69212248a82b48d3a1a8a2be8729093d109c2c58bcf1796⟩,
⟨139,0xd64892c1f80f403881a80ae041,65,0xc2310e653885ee8d9628fa3638abc902627fe52d4821893916de5e3850a17832f0428bc73f924f24ee50c094d9340127a213872b957028264d405b00d3a1a8a217899e84e82ef85d6cb850e691cf03a04045811b2cf45e94651909124542c5857d0e522f3c38b45698dc91c0056c06d807d5173c2b3c7071796⟩,
⟨283,0xd64892c1f8071035015c082031,58,0x64d867e1a741aeca608df819863ed85078f972d1639fc5b782e6112e22c844a88c1101820c446e16612f4a32681780b161b602e78567942325e64a6c93b9556249e5470a970ca32454169c5218d811af056207168ad31b92380070715b015f42920729179e2f2c386c045857d⟩,
⟨1256,0x6b2748424b07c83a01c80db06a02e015009404382000e204802080f0060028,22,0x4a3864d12721b987a58f371fe03b2c6fc0ed816de19703c387860f0a56c0b1017a52f3c5e5858b1556⟩,
⟨984,0x1ac912583f013008703881a80ae041,51,0x3b3080714c11db60f605b7978e2f065e0832e16202f4a4bcc94d9277249e48a87d004e8023628502d38a431b0235e06e48e001c3615f4a18151c194654b88cf9423173c1f547070db0159e292057d0e522f3c55e4ac4008b1c5a2b4cad81796⟩,
⟨283,0xd64892c1f808703881a80ae041,46,0x5b7891f1d982d808070d3a1dae35141ec0fa009d036c03ea8b9e159e508c979919f2af25e18aab0a140b4e290c6c08d782b1037247000e0e2b602be85240e522f3c386c2be94302a3854b80458e2d15a65e58651811b⟩,
⟨984,0x12585001b609804301f40e2041,6,0x35d06742ef839a4848922a⟩,
⟨139,0x6b244960fc03881a80ae041,42,0x9850e76201c3fc08218df807b02dbc3c297832d745b88b5f0e7f1cc839e008d929b2a3855e4a971588233e4bcca11808b173c1f546d80acf2b603838b1017a5194642449150e522f3c38b45699796⟩,
⟨283,0x359224b07e02a0130087038815c082031,25,0x5c10bf0044c69d177f079c22d044b0895085622dc46e15df2f4a2c587168ad3145233700458afa1ca45e78bcb0017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨283,0x1ac912583f015009804381c40ae041,56,0x184638ec9ef087317ca1cd82e601b62ca257f4af015e304ae0a5c2bf84dc0e8a28502ca858c0d781b0456908530ca8221c08d96062c4059e8bd28c9a18f848a8178057d162c28a440d88441b96375c66e070e1406290c6e68afa14903948bcf17961b94022c00d0017⟩,
⟨984,0x35939d012583f01f40f907803681b00b0054822010e080035815c082010,20,0x12c624f4ab803d7269a4d0458b0af62f3c5b94b7396b72dcc3ac899e935f1c003838ad81796⟩,
⟨984,0x6b274dc24b07e0368130087038815c082031,50,0x33f0c5009ac24f469d044e01da549c66183d81c705d84b710eb21da414241f086bc2efe22e06ec15df2cc25e946fc848d1406290c6e68afa14903948bcf0dca0116005c99e935f0236380070715b01c5a2b4cbcb151c1946237045b842b⟩,
⟨1256,0x6b244960fc0700360130087038815c082031,37,0x4ec07c208c876902c41d645b9435193411a74577cbd28df9162c375c57b048d1406290c6e68afa14903948bcf0dca01164cf49af811b1c003838ad80e2d15a65e5846e042b⟩,
⟨1652,0xd64892c1f80da06c0324130087038815c082031,43,0xcbc02b806217ba08c82921161295c316c2760faf07b4577cb1f17a524542ee46eb848d1406290c6e68afa14903948bcf0dca0116005c9af811b1c003838ad80e2d15a65e5846e08b708565e381ec04e8⟩,
⟨2142,0xd64e6eb2ee24b04c01c40b404902080e0062005,13,0x583048600f42a3829909d8577cbd2979e2f2c48a8178057d⟩,
⟨1652,0x6b244960fc06d0360130087038815c082031,45,0x116d127a3a2c4b18e38226e55c0bb096c428325b90b710eb21da40f8442f0b6f0ce813a064d122a1bae280c5218dcd15f42920729179e1b94022c00b933d26be046c7000e0e2b6038b4569979611b822dc21583d8⟩,
⟨984,0x359224b07e0368130087038815c082031,32,0xc64137033b006b16f417e03518b6f1a005300a93867407b0577cbd2922a05e015f47168ad31bae33700458afa1ca45e78bcb00172a38328c6658c9a⟩,
⟨1652,0x6eac1f80c003c01c40d605a02080c005001b,25,0x15e50afe599c2ca858c0ebe214c32a088e10e45880b3d17a5145236006ca8dcb19b8280c5218dcd15f429207290dca⟩,
⟨1256,0x1ac912583f01b009804381c40ae041,58,0x9ed157011ac5604a09935009d03ed86518af62a522dbc14c82320d7612345018a431b9a2be85240e521b94577cbd2850605e03760aab16e72eaa5b88baf16e51d643b481f0955407b0375c215933d26be380070715b01c5a237033a07e701162b4c58b057d19345e78bcb011b⟩,
⟨283,0xd64892c1f809804381c40ae041,45,0x67e18a0135849e8d3a089c03b4a608cc309d02dbc14c82321bb0141835d924f2aac0f6033a07e70236577cb3097a5193448a8178057d162c38b45698dd7091a280c5218dcd15f42920729179e2f2c37280458017⟩,
⟨984,0x1ac912583f0150087038815c082031,47,0xe1c59d05c106e62cf02f80b7518422f7474903dc1d482dbc76883d907c25e388f715561168225844a95b02c8a5e942be922a162c28a46e58bb919b8022c8fc92181a74351457d0e522f3c38b456997960236237045b842b⟩,
⟨984,0xd64892c1f8087038815c082031,48,0x185633bc6108e571e105e38ab80e1d07c23760a0993502aa85558baf16b71ea45b94b730eb21dae4d7c1ec042b116e23707000e0e2b605a6cbd2922a1b9637346eb8af6011647e490c0d3a1a8a2be8729179e1c5a2b4cbcb011b⟩,
⟨283,0x6b244960fc04381c40ae041,41,0xb6f1bb03dd82e085ba0b2a16303730db018b6214c32a088e10e4221c1ec12181a7435148fc811b2b605880b3d17a50afa2c587168ad31b9633705018a431b9a2be85240e522f3c5e586e5008b⟩,
⟨345,0xd64892c1f8098038815c082031,42,0xf402270000151c14c885e16de05649af88b41c003838ad815df2f4a326865182f00afa2bd87168ad3091a280c5218dcd15f42920729179e2f2c372873f8dd71b9e5df07349091245413e4045811b⟩,
⟨345,0x6b244960fc04c01c40ae041,34,0x6d8065d02b4223843901592c4059e8bd28ca31b94372c57b0e2d15a62be8729179e2f2c39a073f8dd701165c28bad97731cf05d8c732977c1cd2046c848922a⟩,
⟨139,0x359224b07e01c40ae041,40,0xb7616542c608530ca822c469d0d4502b25df0bab175b2dc439a07348e641cf0046c5018a4319b82bd86e68dca011638b45240afa15a63948ad816202f4a5e78bcb0ca30afa42449150b16⟩,
⟨283,0x1ac912583e41c00da054026010e071035015c082031,75,0x3e8841101c31d085c286109579189e309c6c4067e18ec2f7426b04da08ca3bc008885eb089c0b341ee94c029a018442e0855401a014e416f8b6f022614240b2016c2efe0b941740895142816703518d3a2b60577caf616202cc25e94bcf1796193431f0178057d212248a872a808b106222dc40608ac0034005c71a07850f101e881f088b408565e384690b16⟩,
⟨283,0xd64892c1f20da054026010e071035015c082031,38,0x144017a09a835b006b8547053204105d08b6f07b214e451705a709be22541e715400236577cb1897a52f3c5e5864d122a05e015f446e08b7002e1e143d108d2162c0f8445a042b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨283,0x6b244960f906d02a0130087038815c082031,39,0x308c6138bc60cfc044426b05c1089c24f4089855401dc034029c8d3a0a120f3835e177f0ea83734514811b11a422d0aef95ec2cc25e94bcf179619342c5846e08b708561e884560017⟩,
⟨345,0x6b274dc24b07403801700a904c021c0f0071035015c082031,62,0xde8fa016ac55e46138d880cfc31d826b04da08c63bc02f5844e059a18442e0855401a014e416f81130a125b880b2016c2efe3ac844c02e305d03b482ce03e10d4622e0bc195b02bbe5880b3097a52f3c5e5864d0c7c24540bc02be8b161caa022c46e042b11585de03fc080c1062006800b8d3a⟩,
⟨346,0x3593a6fcbb892c1f20e006d0360130087038815c082031,29,0x67e18b613587d7844e16de155003580d00a721a8827615df2cc25e94bcf0c9a05e015f446e08ac002e4d7c08d8e001c1c56c0bcb0d3a⟩,
⟨974,0x1bd7d4e87201f20e806d03601920a9048821c0fe07603881a80c205e02d010406201b,18,0x2bf062c0b4a044452a0c3217ba30848af8f331f5e57b0b4d88dc106220304560017⟩,
⟨974,0x1ac912583e41c00da06c026010e071035015c082031,46,0x2d3889714c41a8c345867616f42dbc1e70c9b1c3a395c9a815bc2ebc5c38a0696e52dcc3ac876903e102b45a6cbd2979e0afa237021588ac2b70022c6658c9a1b9234e8bc7015926be380070715b02f2c4cf408d8e34⟩,
⟨345,0xd64892c1f20e006d026010e071035015c082031,66,0x9fe95bc27bc395c71d8a620b4e4594baf08971d165b90b7296e20d461a2c3730d881d6419d86b60c2118460f841620b4b16802cf05a604ec00a606045bd006b17422dbca600cc3079c5e380ac8d3a2bbe58c4b4d97a52f3c48a8178057d0116237045b842b1158005c71a0ccb19344cf49af811b1c003838ad81796⟩,
⟨345,0x6b244960f906d026010e071035015c082031,54,0x3730d2d0464034029c948709d84db01f09183287c3b48162173b2ed05d1097112e023304bb0759975f2eb84188a0c8dc3269a5500a95156f1ab805646e495df2f4a5e78848922a1bf2237021580171c6856e0045951c19464cf49af811b1c003838ad81796⟩,
⟨974,0xd64e7404960e004c02000f407102b8104040005,24,0x184e308c33f0bc609ac044422705c10aa8034029c893d022614240b2177f2bbe57b0b3097a52f3c5e5864d0d3a⟩,
⟨346,0xd64892c1f20e006d0360130087038815c082031,38,0x6778c9b1cae3874ade1350269a5d78b7396e51d643b481f0815a2d365e94bcf08dc085656e0045933d26be046c7000e0e2b605e586e58dd8079c1a8c69d0dd71b9a005c4560159⟩,
⟨346,0x6b244960f90700368130087038815c082031,52,0x28044d809ef16e7178c3ac808895bc1da413706118e5707c218c86150c9b09d819d85bd006b16de53000ad0dd8079c1a8c69d15df2bd85e94bcf122a05e015f446e042b1158005cadc008b1996326899e935f0236380070715b02f2c37346eb8159⟩,
⟨283,0x359224b07c8368130087038815c082031,40,0x1dbe56449d00e392af241d8a1c97682ec24b8897012ec1d645d78bae175b20c45064a09934d2a8055bc0ad0dcd02b24d7c99e811b2a385e587000e0e2b60328c848922a11b822dcadc008b⟩,
⟨345,0x4960db05401c4082031,6,0x51988950f0a2c583d11556⟩,
⟨346,0x32ee24b06d81c4082031,5,0x897145e555094d9277⟩,
⟨984,0xd64e9bc3900e8070036011008704001c40bc05a020808003200a,13,0xc4f0cfc2dbc2aa006b2bbe5984bd2979e2f2c005cbc70d3a⟩,
⟨1256,0xda86b244960f90700360130087038815c082031,45,0xa620b4e168844b850607b0326c72b8e1d2b784d409a8969b2f4a5e7864d02f00afa22b0adc008b11645558b8716e62ebc5b947590ed207c20568215933d26be380070715b02f2c23700ac869e1a7449dc94d811b⟩,
⟨1629,0x1a9d0ec06402c00e006c83501600a004c024410e08003881840ae020,8,0xcfc30a86138c211e3e47646618ca3⟩,
⟨984,0x359224b07c8380130087038815c082031,50,0x1ec0c9b0a0c395cbc215ba09d0504c9a8065d23a81a7869d16612f4a5e7864d02f00afa2c5845615b8011654a4bc708b22aac49dc94d96b72db45c38b9516e62ebc5b947590ed207c20568215933d26be380070715b02f2c23700ac811b⟩,
⟨283,0x1ac912583e4130087038815c082031,56,0x37a46eca5393fe2af253cc8688fd325743f70779107320ce4df8aad136028264908ab783d82ebc5adcbb416a82d725b9cb7296e62dc65b887590ed207c205689af933d02b2492c92792772536046cadc17961c003838ad80ca3212248a804588dc116e10ac00d0017⟩,
⟨984,0x359224b07002a0130087038815c082031,26,0x2b10dcd0a120f38bbf88950b381a8c3c296202f4a5e7864d057d24542c583d108ac002e37f008d979d2f2c56c07070d3a⟩,
⟨1256,0xd6483c010007903501840b4038,4,0x13e43690bcb15b0⟩,
⟨974,0x359224b0700354130087038815c082031,64,0x20ca5c3c7cf902427bc51f05e30bdd22c004441f084dc09d83f002270edb184212345b7978e13de308c44c04d6193818c86150db0079c19f862006a311802e5c6eb8dcd145213a01ec0cac1a74577caf616612cf45a1cbd2979e193415f4848922a1bf2237021588ac002e27f06fe011b2f3a5e58ad80e0e⟩,
⟨984,0x92c1500980388104062018,9,0x8952efe137c284857d24542c583c287a2⟩,
⟨1629,0xd6483c010007903501680b0038,4,0x13b83690bcb15b0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨984,0x359224b06d02a0130087038815c082031,56,0x7be5ae06d80eec194c3bc026b94be0c2211385b78114228c1af00b6177f0ea828a432e80d00a9a0f601f088d21168577cb4397a52f3c326863e1091245437e458b08dc08561e8845617902f185de03fc080c1062005c4fe0dfc02365e74bcb15b01c1c0f38a8e0ca3⟩,
⟨1652,0x69b84960980388104062018,7,0x137c44c17830afa48a8bbf8509⟩,
⟨2225,0x359224b06d026010e071035015c082031,47,0x5b2489b83df1dc24d145b7867407c235e02760d850ab02e0c6618ad00cba36906e48e002d0e5e94bcf0c9a212248a86fc88dc116e10ac45617902f185de03fc080c106227f06fe011b2f3a5e58ad80e0e079c547065183d8⟩,
⟨1652,0x3593a6e1258368130087038815c082031,81,0x32f1fc42f00b5b16552da6586087585ff14ec230494e0669194c33bc5668ef0059617ac26b84d609b4018830885c106a8451822700ed008c19ac08a00d00a9a0f8435e177f0ce822e06ec15df2c4058f8b43969b2f4a5e7864d0c7c05e015f458b0e550116237021588ac2f205e30bbc07f8101820c400b89fc1bf8046cbce97962b6038386ae03ce2a38328c5148dca1b9637345dc88b1⟩,
⟨2335,0x3593a9dd2167441d00e106d032415208704001e40e206b02c015c07003101700b0040019,23,0xce0a5708c11f3032987cf84d700ae01883f5844e007c03b4ad815df2d0e5e94bcf179611b8034000b94be⟩,
⟨2767,0xd64e5dc4960e806d026010e07102b8104062019,41,0xee10d5c1b9848f90912454237045603d8142828a445b978e0a9a5e40bc617780ff020304188c7c2efe5df4a5f0b6f10bc27f06fe011b2f3a5e58ad80e0e002e375c4588c9a0ce80f38a8e0ca3⟩,
⟨2142,0x6b272ee24b06d026010e07102b8104062019,19,0x55e49a31345159e2dbc42f0c9a002e27f06fe011b2f3a5e58ad80e0e07b0375c4588674⟩,
⟨991,0xd64e9bf48597607403841b40d8054822810e08003c81c40d605802b80e006202e0160080032010,20,0x2d703c50308891f07be458425d0b6f089c03ccad815df2f4a5e78bcb08dc2f1c034000b83e1⟩,
⟨991,0xd64892c1d00da06c026010e07102b8104062019,47,0x135c65300d717522dbc77086bc0dcc0f7caef96872f4a5e78848922a1bf22370456001713f837f0bce97962b6038381e7151c19460f6050a0a29116222dc33a054d2f205e30bbc07f8101820c463e011b19340f8442f042b⟩,
⟨2335,0x37ae08003c81c40b005702480e0032005,6,0x26b8ca601ae2e90aef9687⟩,
⟨991,0x359224b06d026010e07102b8104062019,38,0xabc93451f400f7c68414be16de247c1f0885e0a9a5e94bcf0c9a18f8237021588ac2f205e30bbc07f8101820c400b89fc1bf8046cbce97962b6038386ae03ce2a38328c1ec0674⟩,
⟨2142,0xdeb892c0f2071035815c092041,10,0x6118bc6127a2ddc5ba895c157859e8b438dcd⟩,
⟨974,0x1ac91258368130087038815c082031,38,0x7d5930b1dc252f8abc96e41f403a2c684116116de217876903e1075a13b01ef86741bae22c41ec0d5c079c5470bd2979e1946424491508dc116e10ac6fe011b2f3a5e58ad80e0e⟩,
⟨984,0x1ac91258380130087038815c082031,32,0x89c135806a067e0a0c5e004600dd71b9a1a782740cac1a74577cb3096872f4a5e7864d0df91158005c4fe0dfc02365e74bcb15b01c1c4a6c93b83ce⟩,
⟨991,0x92c1b60980388104062018,10,0x30804e70b30163c44b85060afa48a894d9277⟩,
⟨283,0xd64892c130087038815c082031,72,0x287e4f50bb6090220ca36c070d9571266440607cf8ca613de2b343f584d709ac1368076844e0d7628506eb8dcd14522dbc32e8add123e03402a683df07b03b481f088b202b40564925924f2aac49dc94d83ce13f837f008d80172b603838bce95df2d0e5e94bcf1796193431f0848922a1bf2022c46e08b7085622b0bc8178c2ef01fe04060831⟩,
⟨345,0x8c01600ae0380100064014008,4,0x3d00000120003e⟩,
⟨974,0xd6488c03f01f60d403d01b40c905802a411007103501840ae019,13,0x101d2808500ca60133d1b8438b42b117962b60383864d0ca3⟩,
⟨974,0xd64892c1c0098038815c082031,55,0xd8c31901cf0b76000024880ed097a241450a101914524d241e70b6f05320b100ac85540d4434e8ad815df2be65e94bcf179619340bc02be88dc116e399c73416e22eb639e0bab0e64117022d0bbf977d0a7213b0a97951c02b45df0734811b212248a8651808b⟩,
⟨984,0xd6488c01fa0f907083681ac0a9,9,0xdfb2ade4cf49ae8e342b603838bce9796⟩,
⟨283,0x6b24496098038815c082031,61,0xe7a262644247f6901920283f908b0903c228a0f809a494be2efc2dbcbc0085e1bae19742a68dfc07b00f3829c815a116813b045c177c2dba5c28b7116b31cd0399c7348e641cf0046cbc8178c2ef01fe0456042b101820c446e15b01c1c5e74bd2979e2f2c326863e0ca3212248a86fc808b⟩,
⟨974,0x6b241c00c003e01c40ae041018006c032005,27,0x59442e695e017cc15fc341067e142c12e826b064d089c14882aa00d00a2414e4aef96202cc25e94bcf1796193431f05770d3a⟩,
⟨991,0x1ac9cbb892c1c00a804c01c40d404101c00c0030005,20,0xe5a1fb809787d8102228583c2865b0c9a5e0035105072c0c5880bd2979e2f2c2c585770d3a⟩,
⟨1260,0x34dc24b0a0026010006102080e0060018,11,0x13702f586120c9a1a8cbc1857d24542c58bbf8509⟩,
⟨1652,0xd64e74415008003e01c40d404101f80e8070030016007c014005,22,0x5f38800110822386bd01b7034257ecb36812f0fb00b9017407420c481864b03167a2f4a5e78bcb001a⟩,
⟨1652,0x6b244960a804c02000f807103501680820380180080030005,23,0x4bc3ec072d0f0a15f826e06740bd6204450b065b0c9a5818b1017a52f3c5e5891502f00afa2c58bbf8509⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2225,0x35939bb03881a80d006102801040700300138090036014,14,0x22c87ee1b0420606b6073b0e5c220c432967a2f4a5e78bcb0aee⟩,
⟨991,0x6b244960f907a03a01c00da06a82a013008703e01c40d405a02080e0060018,57,0x1393262e306c86b11c40d3c3f480de971c22723c7c77a0fc02e145bb45ee8c211d8e3b2476314c017cc309c62d83dd02a022c402d874004f004bc09307d807c21e1420206a30dcc19d0bc704ec07be56c0b0316202f4a5e78bcb057d212248a86fc8b160034005c5770d3a⟩,
⟨2225,0x8c41fc0f407803b01d00e607283381880be05c02dc1600af053025811c036,7,0x4b44ba512e929ec24a887a96f3⟩,
⟨2767,0x1ac912583f41d00e006a82e01600a804c024010e08003881a80b205701f80f006c0300140090040018,65,0x119825aa46104588be029ee070c16214801b3808645ee8d781ad837887a68fa100ec205840c03f40c1e13704168742070c0e381ce8cee010a19e822203e12ba45984bd2979e2f2c37e400d00172a5e37247000e0e2b6024f4bc705072f0029d849c8a1409be15f491505050f0c330c65d87851a741e1cbbf8509⟩,
⟨2771,0x1ac9d4ee6e84961b607e83e41d00d806a83241700b704c021c0c204101f80d805e018,25,0x118028f853b08cc975c17ba24809fd8111280456f026e0e570c3220e8ad815ec2f4a5e78bcb057d2454005ca978a76⟩,
⟨3190,0xdd5ea741de0af03881840bc04602080fc03e01b,10,0x1bb8c2718424e7872b83860c585914bd28de7⟩,
⟨2225,0x36a1ac912588c41fa0f907403601aa0c905c02c0150098048821c0e206102f011808203601800a0048018,51,0x22c49ff94021af03788a3e01c312580c941948bdd1e9a01f0088860f09b831d887a8ef21f4220b43a10ad32de657b06fc801a002e54bcbc7078714ec196c3518aee162c5880bd2979e2f2c24e450a04df0afa48a828287850f0c5dfc2848ed3⟩,
⟨2225,0x6b244960f907403801b40b0054026010e07103501640ae041,52,0x22213705ee862c22be395c76314032ec022c47698acf2bd848a86e48e001c1c56c04fd0709140a251cbc7065b0d462bb8b1017a52f3c5e586618b4a192e32ec3c28d3a0f0e1ed41ef952f2a38328c64d177f0a120f3800b811b1caa022c58b057d⟩,
⟨2767,0xd6486d81fe0fd07c83b81d00d806a832417c0b7053022010e036,12,0x20565c3497f0f512ebc5d6c49613fb280456f0bcb15b0⟩,
⟨2767,0x6d4359224b11883f41f20e806c03541920b805882a0130087038818408203601800a0048018,54,0x96a118323324ba46bc0de228f853b0495032506522f747a6807c0222183c26e062c1cae2b3c9c98fa11da620b43a1111d15a65bb4b7995ec1bf2005ca97978e0f0e29d832d86a315dc2c58b1017a52f3c5e5849c8a1409be15f491505050f0a1e18bbf8509⟩,
⟨2225,0x359224b07c83a01c00da054026010e07103501640ae041,60,0x23304b548c214f329d82f74088948009b855e431613ff1cae5010a019760159e22c465d8cc32bd837247000e0e2b601c24502978e0f0e196c3518aee1a745880bd2979e2f2c24e450a04df245414143c287860f6a5dfc284894707be0f3800b8b160afa54bca8e0ca3023639540458c9a⟩,
⟨2767,0x1bab133092c1fa0e003881840b005702080fc04001f,11,0x2f806118be6184e395c33f062c0c645984bd28aee⟩,
⟨2771,0xda86b244961b607e83e41d00d806a83241700a804c025810e071030810406c030014009003a018,41,0x118625a846649748d781bc424a819283291f4201f0416874215a654bc53b065b0d462bb858b16201272285026f857d245414143c2878628f82f7408880172bd85e94bcf17962f1c1e1cbbf8509⟩,
⟨2771,0x6d4359224b07c83a01c00da06482e015009804381c40b005702080d8050024,53,0x67e1936316c72b8fbd28065d6cb8696f32ddc5bc4569947c298056c0b30952f2a38328c7a6860f1272285026f85050f0c2f7408884dc159e196c57716200d4624f491507851a7457b0bd2979e2f2c5e383c3977f0a120f3800b811b1caa022c58b057d⟩,
⟨991,0x1ac912583e41d00e006d02a013008703881a80ae041,40,0x1696060433f0ba116f42dbc56988b10d461e1c3c289470f6a281438483df2c625984bd2979e2f2c3268a97951c19462bb869d177f0a120f3800b811b1caa022c58b057d1b92380070715b0⟩,
⟨2225,0x6b244960c805402600f807103501840b404101c00c0030005,4,0xd46054033a0aee⟩,
⟨991,0xd64892c1f20e006d02a013008703881a80ae041,35,0x2d2c0c0867e16f42dbc65d86a30f0e1e143da88b129a636c01ef96312cc25e94bcf179619342bb869d177f0a120f3800b811b1caa022c58b057d1b92380070715b0⟩,
⟨991,0x6b244960e006d02a013008703881a80ae041,12,0x9d027f06fe03df2b603838bce9796193437e45770d3a⟩,
⟨991,0x359224b070036815009804381c40ae041,34,0x312093d09b82f182f58c230cb619345f30c270f6a1a8c44387671bae37341ef96202cf45e94bcf179624542bb869d177f0a120f3800b811b1caa022c58b057d⟩,
⟨2225,0x35939ba12583e41e80e807002a4130087038815c082038,45,0x90c1db65b9cbad8cbb26c0506c56794022b781fac49e8e570c48186431604dc14ec17ac4088a140cb6193428284df0d4656c0915177f0a1213b01e700171caa022c58b057d15dc34e808d96202f4a5e78bcb133d⟩,
⟨2771,0x35939bb07e83e41e80e806002a410e08002080e0060020,25,0x90e12185b9cb79975b26c0506ca0115bc1cae20e83f707fb0ffa29d84088a160cb61934ad816202f4a5e78bcb133d⟩,
⟨3190,0x4960bb04c0184082021,5,0x69e0b6c49a02be922a⟩,
⟨4875,0x1b50d3788c41920ba05c02a412208a,4,0x20f045208a3906a⟩,
⟨1438,0x3593a6f12583e41d00da06482e815209104381c40d406102b8104060021,42,0x40b059e0b4a222052a0c2a1c3a313c6190bdd1cae30848af94031e663b18a0217602e1e4c2ca60167a2d365e94bcf1796193415f4848922a2a5e5470651808b15dc37247000e0e2b605e3899e8ed2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2225,0x6b244960e006d026010e071035015c082038,58,0xaf0057f2ca211642e68d82187e35b04358b4b1680016c02f0181050021845d08b8216f42dbc2cf0c7607c21a8820206150bca2b4c4588dc21c5a13b027415b01c1c5880b1896612cf45e94bcf1796193431f06fc952f2a38328c5770d3a079c005c08d8e5501162c582be83df⟩,
⟨4928,0x6b244620f907402f81700b7054822010e036,11,0x4ffc499157925d23ae880716e72de65e58ad80f9f⟩,
⟨5102,0x1b50d6483e41e80e806d03541920be05c02dc15208704001c406c030,19,0x378896a888029004b886c7157918b64ffc7631404268056c0b3d17a52f3c5e5876d94c0⟩,
⟨6055,0x6d436479ba12588c41d00c905c02d815209804381c40c204101b00c0048018,38,0x971100e1af03e78192807c09b820883f58386071c021422203e126165b9cae91091002e5e1428397800cb61a8c5770b162c405e94bcf0a1409be15f491505051db624dcbbf8509⟩,
⟨6055,0x1b50d64e6e84960f907a03a01b40d606482e015209804381c40c204101b00c0048018,36,0x64a01f026e07eb1af018b041d15811cae4f68a0194042ec05d68bd393ee298056c000b951c2efe142450a04df0afa48a82828a760cb61a8c5770b162c405e94bcf1796⟩,
⟨6056,0x1ac9d3767472ec23107c83a01700a904381c40c203f01d00d8060020,17,0x7ef00ec0e38109008508880f8476902c4268024dcae917a52f3c5e5800b8a76⟩,
⟨6057,0x35edac9d37e6e84960e00640260100071035015c040005,12,0x1696060433b0ba116f42dbc65d96312f4a5e78bcb0d3a⟩,
⟨6058,0x36a1ac9d3767444600fd07c83a01b40c805c02dc15207103081640ae05002080fc074030,30,0xa440bdd25aa20586f107ef11004b8841d0d8e2af2395c9ff95bc16dc50489a68b82198656c0b3d17a52f3c5e58a97951c19462bb8bc31760⟩,
⟨2767,0x1b50d64e9bb37426612588c01f20e807003681900b805b82a413007102b8140082005,30,0x5f00c231cae04446150c9b09b819f856797aa2bd85984bbf850909be0f3872a808b0afa48a832d86a302362bb869d0b162c405e94bcf1796⟩,
⟨2767,0x6b2737424b070036813008703881a80ae041,77,0x148820c24ba46bc092a1e9a0c9403e16ee0c1e13703f796e20c5820e87598e5717ba45287690be016dc0f846118b7a17cc11106138acf1f3e5ea049b97a92f4e29d832d85070a0a137c35197802c405e94bcf10912454332c64d152f2a38328c5770d3a2f0c5dfc28483ce002e046c72a808b162c15f46e48e000e1228147168dc213f856c01ef97961c1c24f44a388b1⟩,
⟨2042,0x66ec16c036,3,0x203c3fd1782⟩,
⟨6055,0x6b274de0f907a03a01c00da06002e016e0a904381c40d405702080d8060020,26,0x5a581810cec2e845c10b7a16de4fb853b065b2c4058c4bd2979e2f2c005ca8e0ca3199632685770d3a1b92380070715b0⟩,
⟨991,0x359224b070036813008703881a80ae041,57,0x15e52cac15fc2e68471187e308c4358b4b167806045d08b8216f42dbc2cf03e118ec1a8820206150bca5e9c3fd1783159e3708716894713f828145018709091222c4ad80e0e2c625984b3d17a52f3c5e5864d0c7c0afa2c5872a811b002e54bca8e0ca301162bb869d03df⟩,
⟨991,0x1ac912583801b409804381c40ae041,31,0x17ac26e064d0c48251c49e8bc61846196c5f30c270d46221c6eb8dcd07be0f385770d3a2c4059e8bd2979e2f2c15f49150b161caa022c08d8017⟩,
⟨1137,0x9981fe0fd0708344192060,4,0x29ee34d0a5814ae⟩,
⟨1438,0x13307201fe0fd07403601aa0d0064822010e060,5,0xd3428f853dc8130ec4⟩,
⟨2225,0x26608003fc1fa0f907403841b00d5064822010e060,16,0x2872559ca0e8d352a7c504cb9d175f2ed05c34b87170b0b3c11c4a97952a⟩,
⟨2767,0xdebe7404ce24b0f006682000e106e03681b00c904c0104060005,8,0x1a5a458489b8152286648a858b0d5c⟩,
⟨6055,0x1bd7ce8e6eb2ee24b05401d80ae04f02080f807003701800a0040016,16,0x6ca0e2c2c18742093e17ac40888f50c9857ccb0996200afa48a858b0a34⟩,
⟨2767,0x1ac9cdd092c1d00da06482a013008704081c40d405702080e0040019,63,0xca440b0742106c5e9c51a0c2107c22f74a581161295c3b1cbc70787159e5c34b6494112ebc32649fb93e127f403b425e93de127a22c402b805e05280b10119006801a056c070715df2c0c5e94178057d0236005ca978d5c2a545470651808b1cba395c57e179e1c5a5e5863c0af918f8332c64d03df⟩,
⟨6055,0x6eaf37426612583f41f20e807083601aa0c904c021c10207102080c0040018,24,0x6fc308c26e0be000ea01dc1090085086c0f7416208b12ba45e942be90912454005c6ae0e5d1cae2bf02839780⟩,
⟨6056,0x1ac9d376744150071035010407403801b80c0014005,17,0x3250fde35b039100570dd604bc09307d8040e1e1c70716062f4a5e78bcb0df9⟩,
⟨6058,0x1ac9cdd092c1d00da06482a013008704081c40d405702080f8070020,73,0x36507101d0861087d52a0405d897f0d782af23efca400b39137e46008ba919725be378827384dc287c17ac4088a50149a1930af996202f4a2c58a950dc91c003838ad80e5d2f0050089f0975b2ed05d709fd13de2a5e395c57e178e2f5024f4bd38c7818f8332c64d0e2d15f20f7ca8e0ca301165e78bcb177f0a12137c567922a002e046c178057d⟩,
⟨2767,0xd64e6e84960e806d032415009804382040e206a02b8104070020,56,0x102c0fd03a1013017ba0eb48b094ae1a6034d494e060f09b804a03120736106c2914bd5178e2f5050449f093de127a5e9cbbf84df0a122b3cad816062f4a48a8178057d0236005c6ae152a2a38328c0458e5d1cae2bf0bcf0e2d2f2c31e057c8c7c199632681ef9780⟩,
⟨6058,0x69b82000ff07e83e41e40e807083601aa0a8048818006c028,12,0x2a1634d06980d2d1a2450449f08751127a54a88a30787⟩,
⟨6059,0x1ac9cff04001fe0fd07403841b40d806b03001740b805402801360780300104070030014009004000c,24,0xe980c74930126a24564a70bb40d302eb85b3cb649411282a37ecad80e0e2f3a5e7872a952f2a5454707169796⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨6058,0x1ac912583a01c20da06402a0102071035015c0820380180080032005,63,0x5cec698176b25380c7430887430c4820d832604af27c25074bd58c9901da12f4bd511462f100f84509977d146a50ccbbf878716de015c02f0299052808c803400d02b603838aef96062c265880bd2922a05e015f458b0e551ab854a8a8e0ca30116397472b8afc2f3c38b4bcb0c7815f231f06658c9a⟩,
⟨6059,0x1ac9d3766e849610007f83f41f20e807083601aa0a804c01c40d403801b00c0030005,24,0x2a1634d06980d2d1a240eb4a0883c2015a4f843ec09370f0e56c0b0317a52f3c5e586ae152a2f005dfc284893d⟩,
⟨6060,0xda86b274019d10fe04001fa0f406e02a00d004902080f4050005,14,0xbb017a1aec37883a5943e102229405268e0e2f4a5e78bcb0e55⟩,
⟨6059,0xd64e6e849610007f83f41f20e807083681b00d506402a013008703881a808203801b00c0040018,54,0x9d012ff0f003d449c089141f4651e4abc9490230050f88cc93d4124029d832617ac2e005bccaa5975c2eb64fdc9f0940227f424e43c30ba102862dbcbd596062c405e94bcf1796162c005ca97952a1b92380070715b02efe1424bc48a140a0a137c2be922a⟩,
⟨6061,0xda86b2753b9ba12588842000fd07083601aa0a804c01c40d004902080e006e0300140080030005,33,0x8ab17ba466c6bc0816063a0c94194807c09b81d080940624106c1930bd617682c405e94bcf1796162c3954a97952a2efe1424bc48a140a0a137c2be922a⟩,
⟨6062,0xcdd092c26c0b604c02040ec05702080f406e018,6,0x26184dc095e17ac2be922a⟩,
⟨2767,0x6b2737424b074036815009804382040e206a02b8104070020,67,0xa5810c83ad227c31606980329253801f030784dc0e8404a031208360c985eb870e953e27f25d70b9c17ad17420b645b7978e2f505eacbbf850709be1424bd50acf2ba4584cb1017a524540bc02be8b160236005c6ae152a2a38328c0458dc91c003838ad80e5d1cae2bf0bcf0e2d2f2c31e057c8c7c199632681ef9780⟩,
⟨6059,0xd3784001d00e106e03681b00c9050024410e060,6,0xb8617391d8e34b48b08ed3⟩,
⟨6063,0x1ac908003fc1fa0f007403841b40d806b02e81700a004d82440f0060,27,0x52409b61180287c49808cb926a24564a70bb417441a2434c0bae16cf2d925044a0a8dfb2b603838bce952f2a5454707169796⟩,
⟨6064,0x13307802000ff07e83e41c20d806a8280122060,6,0x69a150b1a2434c0696952a⟩,
⟨2767,0x35939ba12583a01b40a804c021c102071035015c082038,41,0x157929205644a1f153e2ed04604bae97382e725ec09ef13e123345074bd786ae0d721b9856795b0245437e4a978d5c2a545470651808b1cba395c57e179e1c5a5e5863c0af918f8332c64d03df⟩,
⟨6065,0x1a6e08003fc1fa0f907083601aa0a8048818006c028,9,0x175d2e724fe8bd80751127a54bc8a30787⟩,
⟨6066,0x6eaf3fc1f908003fc1fa0e106d03601aa0c005d02a014009b0300104070030014009004000c,17,0x74c063a4980935122b253834c0b9d97682d9e5b24baf975c2ec03954a97952a⟩,
⟨6067,0x1ac911083f41f20e907303841b00d5,13,0x143b23364600a47958a2af25e587000e0e2b6054bca951768⟩,
⟨6065,0xd64892c1d20e106d02a0102071035015c0820380180080032005,64,0x1ad8367019297b30e8620d8b9c064c2f6012bc9ef13fa2f64326407684bd2f624518bc403e114265df451a94332efe1e1c5b7805700bc0a6414a023200d00340aef96062c265880bd2922a05e015f458b152f2a38328c0458d5c1cba395c57e179e18f031f06658c9a29a637247000e0e2b6038b457c9796⟩,
⟨6066,0x37af9d106402a00e206a034015c0820300100044014005,14,0x40028704282d2814b00c308782dbc3c380ae2ba45818b188c9a⟩,
⟨6068,0x3593a6ece884001fe0fd07c83841b00d50540280122071035018008203a01c00c0014005,8,0x2eba5ce49fd17b0126e24f4bd4152f⟩,
⟨6069,0x1a42cff84001fe0fd07c83841b00d505002440c0036,7,0x5d74b9c93fa2f6024e449e952f⟩,
⟨6061,0xd64e6e84960e9070836815009804081c40d405702080e0040005,51,0x4f789fd17b02eb85ce0bd697b50f0c050c5b7978e2f680f841d697b214285dfc283850509be1424bd896062f4a48a8178057d023654bca8e0ca30116357072e8e5715f85e7863c0c7c19963268bc00db029a637247000e0e2b6038b457c9796⟩,
⟨6065,0x6b273a224b07f83f41900a803881a80d005701c00c0032005,24,0x18462f8049e8b7716ea12f402982270a8e0a645b7878700d0034070715df2c0c58c4bd2979e2f2c3268178057d⟩,
⟨6070,0x1ac90fc84001fe0fd07c83a41c20da06c03541900ba050026c122060,17,0x11972456460094e14791a2434c0ac0973b2f665c00b64975f2eb85d80a97952a⟩,
⟨2767,0x1ac9cdd092c1b40a804c021c102071035015c082038,73,0x32906901d2c2739381224c51e46f11180287c4668a0e812c1c4a35e0ac695812f665da0b8096cf2e705ce4b9e17b027bc4fe8bdb014316de5e24bda0a1409be5ec435706b90d781b98bd694d31b602b3cbc016062f4a48a8178057d0236005ca978d5c2a545470651808b1b92380070715b01cba395c57e179e1c5a5e5863c0af918f8332c64d03df⟩,
⟨2767,0xd64892c1b40a804c021c102071035015c082038,59,0x136c1f085980b1e3fb43f7170d1f880c94baf0d8e1ad84fe839106eb27bc24f445880570588534037480ad04f0049816707d802a01e14bc18acf2c0c5e9491502f00afa046c00b952f2a38328c0458d5c1b92380070715b01cba395c57e179e1c5a5e5863c0af918f8332c64d03df⟩,
⟨6055,0xd64892c1d00da054026010e08103881a80ae041,44,0x2f5e0f841d697b217422dbcbd397a524540bc02be8df90116046c00b951c1946357072e8e5715f85e78716979618f02be463e0ccb19340f7c50286920a0a24f44a385072f001e143c3977f0a1214e43da8acf⟩,
⟨2767,0x6b244960da054026010e08103881a80ae041,47,0x5ed41f083ad2f64534c6d817a70f0c141c50a177f2f00141426f85090f0a251c29c87b50d242b3c63c0e2d1cae2be457e0e5d2f4a5e78bcb0c7c24540bc02be808b0236005ca8e0ca3199632686ae03df1b92380070715b0⟩,
⟨6055,0x92c2800a8040010407403701800b0050020,5,0x742106c191c32d8b16⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨6071,0xd64892c1fe0f9074036815009804381c40d405702080e8070020,40,0xc3217043a1878716de22c449e97a705320b10119081100d00340289064d0ce83838aef960619340bc02be8e55002e54706518d5c2ade022caa003df0cb6046c5678b162c405e94bcf1796⟩,
⟨6071,0x6b2737424b07f83e41d00da054026010e071035015c082020,63,0x35e00bb0ba1167252406f10b6f230050f8458919927a82438490140212721e1c3c317682efe5d70b798a14127a1424a0a8dfb15a4251c29c87b5140a280c4fd17b714ec167032d979d2c405e94bcf17960afa48a858b011b002e54bc6ae152a2a38328c6e48e001c1c56c05678e342ade022caa003df⟩,
⟨6071,0x35939ba12583fc1f20e806d02a013008703881a80ae041,34,0xabc94902b2250f8a9f176823025d74b9c17392f604f789f0919a283a5ebc35706b90dcc5edcbcb15b0245437e4a978d5c2a5454706518e342ade022caa003df⟩,
⟨6072,0x1ac912582a013008003e01c40d405a02080e8070030017008003c005,11,0x15f840885120c9a19d0b1017a52f3c5e582be8b16⟩,
⟨6073,0x35939ba12583e41d00da054026010e071035015c082020,61,0x143b27a837884950fa106523d34416807c101e1e18bb407450c1e5dfcbae16f31428137028494131bf62b4829c87b5140a1c244fd17b80c5820e84ac0a760b38196cad80e0e2f3a5880bd28c9a0afa48a858b0e550236005ca97952a2a38328c5678e342ade022caa003df1cae5edcbcf1796⟩,
⟨6074,0x35939d108003e41e80e807083701b40a8050024410e08003881a80c005701c00c003200a,33,0x119a28264600bae8b392e705ce41440d2d09a8316c11382cf1742151c14c8b6f2f561e1c03400d01c1c577cb0316312f4a5e78bcb0c9a002e54706519540⟩,
⟨6075,0x1ac9ce884001f20e807083701b40c9054028012208703881a80c004101d00e006000a,12,0x2eba5ce49fd8d2d126e5ea08b097ab2f2c56c000b9540⟩,
⟨6076,0x6b274dd9d108003e41d00e106e03601aa0c8054028012208003f81c40d406002080d8060005,20,0x10ec2f7462d8d121a5a5cecbaf8b6e27f6050c3ec09370f0e56c070716062f4a5e78bcb1786⟩,
⟨6076,0x6b274859d108003e41d00e106e03601aa0c8054028012208003f81c40d406002080d8060005,21,0x87617ba316c6890d2d2e765d7c9fd89390f0c2e840a18b6f2f1c5ef0ad80e0e2c0c5e94bcf1796⟩,
⟨6074,0x35939ba12583e41d00da054026010e071035015c082038,45,0xa600c66211426e07450bd62044429898e05b25ea04ac17bc2f76285026f97ba2c405a6cbd2922a05e015f458b011b002e54bc6ae152a2a38328c567956f011655001ef8e572f6e5e78bcb06e60d781ae435717b9⟩,
⟨6071,0x1ac9cdd092c1f20e806d02a013008703881a80ae041,31,0x5ef0bd58a140f0e22b84a387b513f45ee835706b90d781b98bdc8e572f6e5880bd2979e2f2c046c00b8d5c2a5454706518acf2ade022caa003df⟩,
⟨6073,0xd64e6ec4ce0c004001c40d404101800a404800c,18,0x3f70a16064a214c6b607360e441bac9ef093d2c401ba43ec16062f4a5e78bcb07b5⟩,
⟨6074,0x6b2753a0e1068832410007f03881a80d0030,6,0x5ee8876295c316cbcb0e0e⟩,
⟨6071,0xd64892c1f20e806d02a013008703881a80ae041,42,0xb8617391d8e34b4bdd0e5711625ee43730057058819d00a80278024c0b383da87d82f1c1e14bc197b72c0c5e94bcf179619340bc02be8b161caa046c00b8d5c2a5454706518acf2ade022caa003df⟩,
⟨6073,0x35939ba125832015009804001c40d405702080e0040005,30,0x30c85c10e861e1c5b782990464204403400d00a24193433a059c0cb63838aef96062c405e94bcf1796193448a8178057d162c3954045811b⟩,
⟨6075,0xd64e7441fa0f907483841b00d5054028010007103501800ae0380180064014005,32,0x1b3835b0bd9817a2e700a2069684d418b6089c167854705322dbc3c3806801a0577cb0316312f4a5e7864d152a2ade36c0a698dc91c003838ad81796⟩,
⟨6076,0x3593a9d0f004001f20e106e03601aa0a004882000fe07103501a00c0030,7,0x21d85ee8c5b1a2434b4bcb0e0e⟩,
⟨6056,0x35939d107e83e41d20e106c03541500a004882000e206a030012008203a01c00c0014005,26,0xac694182f665d74b9c17392f78395c9f097b4126e5ea05b70b6f2f3c54bca95156f1b60534c6e48e001c1c56c0bcb1786⟩,
⟨6068,0x1b50d64e8033a39bacd1892c1fe0fd07c83a41c20da06a82e8150091040012408203801800a0042005,33,0x129c0c1e51302ca8a7610a6562cac697ac2f665da0bb697382e6e5ec09ef13fa2f6c5880bd2979e0afa48a858b152f1ab854a8ab795401b60534cbcb06e6⟩,
⟨6054,0xd64e6e84960f907483841b40a804c02000e206a02b8104070005,54,0xbd309581c4a214cac697ac2f665da0bae97382e725ef072b97b42f1c1e1c3c301432f505e2450a04df0a125eec35706b90d781b98bdc96062c405e94bcf122a05e015f458b011b2a5e3570a95151c194638d0ab7808b2a8036c0a698dc91c003838ad81796⟩,
⟨6056,0x1ac9cdd092c1f20da054026010e071035015c082020,59,0x3d247a697b32eba5bcc30797382e725cf031617bc1cae5ed41f083ad14ec5ec832d82f00afa2c586ae152a2a38328cab7808b2a8036c0a698dc91c003838ad805072f0024e43c30a14115c2b484fd011b2c405e94bcf1796128e5e383c3977f0a1214e43da97a62f6e2b3c1ef8017⟩,
⟨6054,0xd64e6e84960f906d02a013008703881a80ae041,44,0x2b1a5060bd9975d2e705ce4bde0e572f6a1ab837317a82f1c1e1c3c3177f1428142456908ae128e14e43da8a0513f45e98b1017a52f3c5e5808d80172a5e3570a95151c19462b3cab7808b2a800f7c6d817b7⟩,
⟨6054,0x6b244960f906d02a013008703881a80ae041,13,0x7b502a01e14bd314d32f6e5e5808d80171b92380070715b0⟩,
⟨6056,0x197608003a01ca0e106e03601aa0c90500244114060,8,0x2e745c34696902622c252001ee844c⟩,
⟨6068,0x37af9d1cbb04001e80e807283841b80d806a82a014009104502000e2068033818009003f01d00e0060024,24,0x25a64660a4408ab2e745ce05ee8d2d102c378862d888e11081fbc39d872d0dd21e1c5b70b6f2f505818b3d1786⟩,
⟨6069,0xcbb03d01d80e807283701b00d50680324114010,7,0x466096891802e164098a4003dd⟩,
⟨6070,0x22107603701b40d0067033418804c,4,0x17b25368b8b9711⟩,
⟨6071,0xec07303841be0dc06d034019a0c8062029813e096047022010e04c,7,0x4a440df17062f6c4a5000d0017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨6068,0x1b50d91e7472ec0fd07403941c20da06c03541740a8050027c12208a04382000f207603881a00ce06002f012008c04101f80e8060024,42,0x7f40d2c2f6e0b10a44082c1e9a09945ee8a13126e1e1c5b70b6f2f6a1d005f38de20e38223862d883a1b2c21fc4bc8e572ae25ed0b03167a2d0e5a6cbd2979e2a5e54a84fe0d9c2f0a5e182260ef0⟩,
⟨6075,0x2000fd07603841b00d50680310140060,9,0x143e23365da08c097382e7234b4a97952a⟩,
⟨6076,0x4420f407603701b40d806a834019c0c405f02dc1580a6050027012c0910470220098036,7,0x5bc04950fdb23344664bdb1180⟩,
⟨6076,0x69bb3a20fe07c03d01d80e606e03681b00d606a834019c0c405f029814009c04b024411c08802600e806c02e,8,0x2a6224b0bab16ef2f7820783f78937⟩,
⟨6077,0x22407603701b40d0067033418804c,4,0x17b25368b8c1712⟩,
⟨5907,0x22907603701b40d0067033418804c,4,0x17b25368b8c9713⟩,
⟨99,0x1ab40e9072832418e08703380a404e009,6,0x39e82bb1f86018c7e40017⟩,
⟨99,0xe9072832418e08703380a404e009,7,0x1cf815d0fc200c83f240318017⟩,
⟨100,0x1c20dc06c03401920c6062029814009f04d822010e060,8,0x1a585ce80e3170d2e1e408c00d0017⟩,
⟨629,0x6d43647a42ce8e5d81fa0f807483941c20da06c03581aa0c9054028013e09c04d824410e08003c81d80e206803381800bc04602080fc074030,45,0x6304ea1e183f58939125854c4bab16ef2f6c2f74bc717bc1f803d44032074017ce1c70447083a1b2c21fc4bc8e572ae25eec8b083dd2cf45a1cb4d97a52f3c42446fc952f2a5427f06ce0a7608983bc0a479582⟩,
⟨629,0xda86b2737424b07e83e01c20da06b02a013008704001d80e206803381900bc059024011808203f0180090042018,55,0x7043a002c425223bb87a686e904ca5c14b6a89370f0e5d04b9e9742029e2dbc98d82752f683bc02fd8a140a0e183c26e06ae19845e00b0317a52f3c42449150df90034005ca8e0d5c13f837f0bce95b01c1c330c6bc17961b385dfc28486e614ec16882ca857d⟩,
⟨698,0x3920fe07c03d01cc0dc06c03581aa0c405f02dc10e036,10,0x490119a233254c48c017552de65c2cb85170f⟩,
⟨629,0x359224b06d02a013008703881a80ae041,69,0x6320463b1c15d15712f76378862d888e11081fe839d82c429001e54374827302a01e14bc1827514ec1b986ce0d7810a619d06c48d850e1e293464b8c99169415485c18cc315a019746d209fc1bf85e98567979d2c0c5880b3d16872f4a5e78bcb0c9a1bf22c5872a811b002e54bc6ae152a07be5470651808b1b92380070715b0⟩,
⟨699,0x3757a40ce883f41d80e106d03601aa0d006202e81600a90520280136091043818008203f,14,0x3a7083a1e46395c8cd157123025b90bdd8e8b2a5e54a83f38ed2⟩,
⟨699,0xd64e6e84960e906d026010e08003881a80ae041,55,0x30c0610888a22d0316c15d914a14262db85b797862b04523c9a292e20d5c1af03730d78115c214c3268cc21706330c6c48d85149a19744fe0ad01b844d7c6d816202cf45a1cbd2979e2f2c32689150df9162c022c08d951c194635701ef8dc91c003838ad80275⟩,
⟨1250,0xcdd092c1d00e106d03601920a904c021c082021,14,0x839970a2290451c76391611dc2138835706b90dcc42449150edb⟩,
⟨1853,0x35939ba12583f41d00e106e03681b00c905482801300910438200082030,29,0x15712f56395c309062c0b8017ac4fd0ad220f00f788a411471d8c3b848b0844c2b6042449150d5c1db6196c2710b162c405e94bcf1796⟩,
⟨1854,0x6d436460fd07c83841b80d806802a4140060,5,0x173b2ebe34b49a8956f⟩,
⟨2222,0x6b240f207403881a80ae041,8,0x15a03690ad816872f4a5e78bcb0df9⟩,
⟨2767,0x6b241fa0e807083681b00c9054826c10e071035015c08203d,36,0x26d846189711198201c419c9bd1241287650fcbb417441d665d7cbae175b28324d44ab7933d1c5a22b85280a4d2f2c42446fc952f2a5454706518dc91c003838ad80edb⟩,
⟨2767,0x1ac9cdd092c1b40d8064826010e08003881a80ae041,58,0x40b0bdd065201f0a5704dc0fd63b1c316083a2e1a5e3872b975e126e22c4bbf93512ade4fb849e8509142838b44a38539140a1c2456906590c9a2b3c53b059c0cb6138876d96202f4a5e78bcb057d24542c5808d80172a5e5470651808b1ab80f7c6e48e001c1c56c013a82bb⟩,
⟨4034,0x34dd9d10d404d81d00e505802a411008703b00e0064016,5,0x740094224dc80a0eba⟩,
⟨4034,0x6b2737424b06d032013008704001e40e206a02b8104070021,63,0x542877712ca140c3f6074596b72d505b40b7216e62dc65b887e10ef00bf6183c26e12e20b2a29d88a50d7810a6137c2848b6f1b0a23dc52684d5193215485c188ae0cba584cb1017a52f3c5e5864d057d245437e458b011b2a5e5470651808b07be37247000e0e2b600aec37306bc0d723b483570275⟩,
⟨4035,0x1b50d6483f41f20e807083681ac0ba0548244114087,11,0x41e08a411471d6650641ec156f267a5e58ad80ed2⟩,
⟨4034,0x1ac9cdd092c1b40c804c021c100071035015c082021,19,0x3f084fe0dfc1f861ab835c979d2f2c328c848922a01160f7c6e48e001c1c56c013a82bb⟩,
⟨6054,0x19a208c026012005701c0080014005,5,0x29407c20114284977d⟩,
⟨6068,0xd64e90b3a223107c83a015208702080fc05801f,13,0x90e268050083f58e570c321890316179e2f2c29d899e96f3⟩,
⟨6068,0x1ac9cdd092c1b40d804c021c100071035015c082038,53,0x29407c208c82c184dc2f685dfcbd30fc314284904a1f97682eb84d441ec156f1c5a22b82f5881114a02934245064d2bbe0bc084880172a5e54a81ef951c1946022c6e48e001c1c56c013a82bb0cb6046c2ce0fc2159e48a858b057d2c405e94bcf1796⟩,
⟨6076,0xce888743500f9074032017c0a904380d8022009,6,0x49b8b6f121801681620017⟩,
⟨6078,0xcdd092c220098048014007e0300100060010005,10,0x26e0075070c0864042857d24540f842839780⟩,
⟨699,0xd64e6e84960da06c026010e08003881a80ae041,59,0x18b03078e572472391469a873e0892112062d97be2f785cecbaf975b28320f84bbf93512ade3f0c49e85070a1238b456909470a7227f050289fa2f6829d832d8fc2159e5748b1017a52f3c5e58848922a162c046c00b8d5c2a540f7ca8e0ca3011637247000e0e2b6009d4bc002bb⟩,
⟨699,0x6b2737424b06d026010e08003881a80ae041,10,0x32e89fc18f0330c15d8c7c1bf2332c64d03df⟩,
⟨2767,0x1ac9cdd092c2000ff07e83c01d00e106d03601ac0b804c01e0082021,6,0xbd786ae0d721b989150d5c⟩,
⟨4034,0x22d0fe07b035010007f83f41f20f007403841b00d506482a410e060,14,0x9b6118628764b808cc12ec201c3ae87cf93de11623b6ca95133d⟩,
⟨6068,0x7f02000fd07a037017609b,3,0x50fc920923f⟩,
⟨6079,0xda86c8c3c019c0cd04001fe0fd07c83c01c20da06c03541900a9050026c120060,19,0x43688c010ab232e49a89159120253853e0698073e2e465d78bda17682eb84d48a95152f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6080,0x6b2449622911088743501a008003fc1fa0f907403841be0d806a83201800a90508260120087,32,0x1e824f787a8900e17c03b7c97f8fa0180255e4a3c94902ace5594a299180287649cc8cb926a29ee4458a8012392f2c56c0915152f2a544cf4b801768⟩,
⟨6076,0xdd5e74737424b10e87f03500f907403841b80d506402e81520a104c024011008703e014008203f01c00c0040018,24,0x25d8403818e874e0ff8284c5b7838e2f78015c02f005a010a5ef81d695d22f4a2c5800b87e7267a29d82d1057d⟩,
⟨2316,0x69bb3a221d0d403e41d00be054822010e036,2,0x49b890c⟩,
⟨2316,0x6eaf37424b10e87f03500f907403841b80d506402e81520a104c024011008703e015c0a004101f80e0060020,27,0x4bb0807031d0e9c1ff041b090c14262dbc02b805e053208c806817bc162c1f9c99e977f2f4c005c17815df2f4a29d82d1057d⟩,
⟨2316,0x37579ba12588743f81a807c83a01c20dc06a83201740a9050826012008703e015c0a004101f80e0060020,9,0x23201a05ef8162090c2ba4577cbd28017⟩,
⟨6076,0xda86b2446221d0d404001fe0f907683a01bc0ba054826c110087,16,0x2b2255e4a2612e22726403883c1067247a4de875997962b60424499e976d⟩,
⟨6081,0x1b50d64e6e84962310d404001fe0fd07c83a01c20d806a83201520a104c024010e05702080e0060020,41,0x1479290e52408c0119709ce08c816217bc287617ac528048a0c982430aef96202f4a5e7872a97802e005ed0bb4152f2454316c69a97c02db65d78bae175b26a45e5858b0d5c2a54504499e95b0⟩,
⟨6082,0x6d4359223110e87f035010007f83f41f20e807083781b80ba054826c110087,10,0x833900e26ec4bb0a1d97bc1d665e58848933d⟩,
⟨699,0x35939ba125836813008703881a80ae041,73,0x37e184613705f0007500ee086416217c2010a24f41d68507128e14e4be08c5b1a6a5f00bdf8fc32f683f0856797682e885b6cb6796c928225064baf975e2eb85d6c1ec133d26a431e06e10e2d1cae2be457e0e5d05765e00ae917a52f3c5e5863e057d212248a86fc8b160236005c6658c9a2a5e3570a9503df2a38328c0458dc91c003838ad80275⟩,
⟨6081,0x1ac9d3783a415208003881a80ae041,18,0x9a28d7816de36144e909fc15a037086d816872f4a5e78bcb0c9a1b92380070715b0⟩,
⟨698,0x6b273760fe07c03d01d00e607083701b40d806b032418808804382000e206a034010407e030,12,0x5741fe876389582f74395cbcf17962a385e38bc18a76⟩,
⟨6083,0x1a6f08003a01c20dc06d03601a00c9050022010e060,4,0x2e745c346968ec7⟩,
⟨698,0xd64e6ec1fa0e106d030015208704001e40e206a030015c082030,44,0x1860308444514b018b65f0cab882ba29001b9876d8d9c1af0214c3268cc316de36246c28a4d0cba27484570da413f838d0b10167a2f4a5e78bcb0c9a1bf254bca95151c194637247000e0e2b605e38be09783⟩,
⟨6084,0xd91e6ec45a1fc0f607203500fd07c83a01c20da06c03541920a904382000e206002b810406001b,26,0x3f7083a102c298044485a5111030ac6190c2117ba52c0a570c5b1cae3b1c7e10edb2cf45a6cbd2979e1bf25e38bc1956f⟩,
⟨6085,0x1b50d91ea7433819a07e83e41c20da06c03541900a9050026c12008003881a00c0030,14,0x610887a29f0316c69817bf0e7c5e786fc952a2e765d7c9a8956f⟩,
⟨698,0x1ac9cdd892c1c20da054821c100071035015c082030,67,0x3788447143b1b2c4f506c70e5712544ffca010ed6121c4d007cf87fa128e2b4c43486e62f8a2e845b797c41f865ed0b8697682e885d7cbaf175c2d9e5b24b79941926a20f60ab7933d18f038b415d17c12c4059e8bd2979e2f2c31f02be909124542c586658c9a2a5e3570a95151c1946022c6e48e001c1c56c0bc71783⟩,
⟨629,0x1ac9125836813008703881a80ae041,73,0x14f325a246605ee8d78230005e00bd0b39050e2d2802982c418b65f0869a97c017425efc5b78fc31f845ed0bb417442db65b3cb64941128325d7cbaf175c2eb60f6099e935218f037087168e5715f22bf072e82ba2f1c5e0c15d82751b92380070715b02c625e94bcf179618f842449150df9162c046c00b8ccb193454bc6ae152a07be5470651808b⟩,
⟨699,0xdeb892c15009804001e40e206b02b8104060005,14,0x28905c10a120450bbf87670fbc577cb100b16111c372cb3d0dca⟩,
⟨6079,0xf084001fc0fd07c83d01d00dc06d036013607a,11,0x50fc71c941d2f68503cbb4175d2ec25ce0b9c9737⟩,
⟨6084,0x6eac4960fe07e83e41e80e807083701b40d804c02000e206b02b8144082005,26,0x22704d7193233bc068053919ec0eb43730d351a5a5efc224093d12c6395caef969b2f4a48a86ae0dcb1b9a375c62d956f⟩,
⟨6086,0x6b2444a10007f83e41d00d806a8340192087,9,0x15792b225200a9f0fbd2eba5c30bcb15b0⟩,
⟨6087,0xd64892c1fe0fd07c83a01c20da06c03541a00c9060026010e07a,35,0x3ef09ef15791c7652008c311802ebe5d70bad953e2aca559c939919729ee445889b950024725ed069a8d2d2ed25ce4b6c16c62f8c5e58ad8122a2a5e3570a95156f⟩,
⟨699,0x359224b06d02a013008704001c40ae041,42,0x14b80450a121ed435e177f0ed237605b797c72f8831e071682bb2bbe31f0178057d162c005c6658c9a2a5e54a81ef951c1946022c6e6887218b6221c6d8088e0236372cb3d17a52f3c5e586e50275⟩,
⟨6088,0xdd583f810007903a01ac0ae041,10,0x4f78c9719442b3472b96872f4a372c6e689fc⟩,
⟨1853,0xd64892c2000fd07403841b40d806803241520a004c021c10006b02b8104070030,19,0x5dfc6ec17a62f861cf4aef97a52f3c5e58178057d002e3570a95151c19463b6c2710dd7⟩,
⟨6089,0x6b2737424b0cd03e01c20da050826012203f01c0080038014,13,0x4c0089c170066103ad226e1130aef97a52f3c5e582be922a⟩,
⟨1250,0xd64892c1b40d8064826010e08003c81c40ae041,58,0x49e862418b4183ca8012391a6a5ce8b868ec72f1c3760bbf97a62f921cf4ab897c80bd6293424516c90cb2196c76304e21db656c0aef962024540bc02be8b16002e3570a9503df2a38328c0458dcd1bae316c4438db0111c046c6e5967a2f4a5e78bcb0dca04ea0aec71a09fc⟩,
⟨1853,0x37af9d0125826010007902b8104060005,8,0xa24170428481142efe577cb100b16⟩,
⟨1250,0x359224b06d026010e08003c81c40ae041,14,0x27114be16de376039e801707be21c808d82752cf45e94bcf1796⟩,
⟨699,0x1ac9125836813008704001c40ae041,49,0x11461bb05f005b78d351a5a5d78bae175b2f8e5b6ca08941528325f101ec156f267a31e071684e2057636c062d888e10e4221cad8167a2f4a5e78bcb0c7c162c046c00b8ccb193454bc6ae152a07be5470651808b1b94372c6e68275⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨338,0x359224b08003fc1fa0f907803841b40d806a832415009804381ac082030,41,0x7704220f682838c2117ba5ed088e80e700c05e38aa596ed0ea83760a0113f702a44f78357047129604584a5717c729a056c0ae917a52f3c5e589150b16002e54bc6ae152a14523734bc00dd7⟩,
⟨1250,0x1ac912582a01300710358124082005,9,0x754028605b0aef96062f4a5e78bcb0a29⟩,
⟨338,0x1ac9125836815009804381c40ae041,35,0xa5c02285090d781ed4bbf87691bb02dbc27101522bbe5e94178057d1bf2022c08d80172a38328c13a8e5d1cae2bf0bcf0e2d2f2c31e057c82bb18f8332c64d03df⟩,
⟨1250,0x359224b0d006682000ff07e83e41c20da06c03541a00c806002a4130087,22,0xbe011371a6a34b46ae141928225d6cbaf17b42ed05d70a0a933d26be380070715b02f2c54a8a97922a⟩,
⟨6063,0x6b2433819a08003fc1fa0f007403841b40d806b03441900b8050026c0f0060,24,0x21b44600855919724d44480915950025385ebc69814112b605c8cbaf17b42ed05d70a0a8e2d2f2c54a8a97951c⟩,
⟨6080,0x353b9ba12584401c20d105082600920300100070030005,13,0x14e418422f7404f865f09b80eb4283857d212248a8bc01144⟩,
⟨2316,0x1babd37e6e849621d0fe06a01f20e807083701aa0d106402e81520a104c021c0f805702080e0060020,19,0x8c814c97c00bd61228326090c2ba4577cb1017a505e015f458b001718b64510bc70b6f⟩,
⟨2316,0xdd5e9bf37424b10e87f03500f907403841b80d506883201740a9050826010e07c02b8104060020,15,0x1d410902962f800eb429c890c16de5e38ae917a505e015f400b8c5b⟩,
⟨338,0xd64892c1b409804381c40ae041,60,0xa725e98284977f1bb024308a217af09c43f08bda17682e885d7cbae175b2db65b3cb648acf282a50641ec135f267a054863c0e2d1cae2be457e0e5d0576375c13a952a1ab80f7ca978ccb2a38380070715b02bbe5e94bcf1796193431f0651922a05e015f46fc8b161caa022c08d8017⟩,
⟨629,0x359224b07083601920a804c021c10007903881a80ae041,51,0x2f60a3e971717ba5ce05f38de21a40223844211610e760180099978e0c2009cc3c297830b2a1b986bc065c10a619646c48d850e1e29344570da413f85818b10167a2f4a5e78bcb057d245437e458b011b002e4a6c0a90d5c1b92380070715b0⟩,
⟨699,0xf084001fa0fa07c83a01b80d8,8,0x283a5100a0997682eba5ce0b9c95b8⟩,
⟨629,0x1ac912583841b00c9054026010e08003881a80ae041,34,0xbdc0836128e18902d1093d0cb652d43730d351a420aeca68156f1c5a09d4ad816202f4a5e78bcb0c9a0afa2c5872a808b0236005c927924c249605489150d5c⟩,
⟨629,0xd64892c1c20d806482a013008703881a80ae041,30,0xbae93fb2db04f7888b0471228834d469082bb29a038b472b8af915f8397413a95b02f3c5e5858b008b253649dc927924c249605489150d5c⟩,
⟨991,0x359224b078036c1900a804c02000f206a02b8104060005,6,0x283055202a019744fe0c9a⟩,
⟨1250,0x1ac90f084001fa0f9074836c1b009b,17,0x14182b1a5074ac51440249c5da0bae97382e725e587000e0e2b60493c92595b8⟩,
⟨2316,0xd6483f41f20e9070836c1b00c004f027013609804001c40c0030,19,0x4938bb40de22dae220c88b0c5b228834d469084e21b6059e8bd2979e2f2c4930925956f⟩,
⟨991,0xd64892c1c20d8054026010e08003881a80ae041,32,0x283a5100a0997682eba5b5cb6c1116228834d469082bb121855bcadc0e2d07be5e586fc8b160116046c00b929b24ee493c926124b02a448a86ae0275⟩,
⟨2316,0x32ee24b06402a013c09c04c0104060005,4,0xa7205402811251⟩,
⟨1250,0xd6487842000fd07c836c1b009b,4,0x9c40aec927924b⟩,
⟨629,0x6b244960e106c02a013008703881a80ae041,34,0x5b78787173c1f54bd903e122881b9869a8d2109c424307168af91cba0f7c13a8e0e2f4a5e78bcb02f00afa022c08d8017253649dcaab124c249605489150d5c⟩,
⟨991,0x6b240f207103501680b0041,7,0x27706d20af913f85e58ad80df9⟩,
⟨2316,0x1ac9125832015009804001c40d405702080e0040005,3,0x5ee40a8011b⟩,
⟨2767,0x24b0a0036c1500980400104072030,4,0xf0a19703da89fa⟩,
⟨2316,0x6b244960c8054026010e08003881a80ae041,11,0x1aec4860150159e5880bd2979e2f2c046c00b8152⟩,
⟨2767,0x35921fe08003fc1f40f907683a41bc0d9,8,0x2b165584ac515462f2c380070715b0⟩,
⟨2767,0x1ac9cbb092c1fa0f9070836c1b20d0050026010e08103881a8082030,72,0x173c2dbc44107f5016810d857083e11fa43b7887b939e1df230c0a7b8c2321a234d0a7993de1b1c55e4a01139828362b3c423107726fc50745280de228804938bb4175d2eda5c70b5616b82e765ce0b9c97372e7834bcaef967a2f4a424400b929b286049dc927924c249649249150d5c1b92380070715b0198656e0ab794c11cae2bf0bcf1796⟩,
⟨6072,0x6b244960ff07e836c1900a804c01c40d406802b80e0060005,4,0xa0c5ec40a81556⟩,
⟨6073,0x4960db0540260082039,4,0xa0c1e1429c87b5⟩,
⟨629,0x359224b07082a013008703881a80ae041,23,0x2dbc3c38b9e0faa5ee072b8afc1218530471683df198609d4707179e2f2c3268045811b002e5558bdc8152⟩,
⟨629,0x1ac9125838415009804381c40ae041,21,0x232052e035028306bb2f001d506eb8a2904ea5ee4aef97a52f3c5e58178057d002e49dcaab0152⟩,
⟨2316,0xd64892c1c20d804c021c10007903881a80ae041,41,0x10772e7645208a38d201dc24584356861016de5f042ca97830dcc214c32e0659170629344ee08ae1b4827f0ad816202f4a5e78bcb0c9a0afa42449150df9162c046c94d943024ee05486ae0275⟩,
⟨6072,0x36a1ac907e83e41c20db06c030015209e04e026c130060,12,0x222c4510b6d8d351a425d8027113512ade5e58926124b⟩,
⟨2316,0x359224b070836013008703881a80ae041,18,0x4860af91bf85ee0bce979624542c58045929b24ee05486ae02751b92380070715b0⟩,
⟨6080,0x4961e10a004001fa0f9074036c1520980400104070030,25,0x6ad0c2045202ca907720c4214c326937e25d82940a2017682e765ce0b9e057d21222c5894d943024ee493c925922a⟩,
⟨6080,0xd64892c1fa0f907403841b60d0054826010e08002c0104070030,26,0x22704c00a0c183c2450ad30caa193432d86e61a5e5f00aef96202f4a5e78bcb057d162c4a6c926124b24543570adc156f⟩,
⟨6084,0x37ae24b06d832013008003881a80b005702080e4060005,18,0x5ef8c2310d62cf00c08b7e17422dbcbc1893d0cb8251c4fd16202c6259e8927922a⟩,
⟨6089,0xdebe6e84960db04c02000b005702080e0060005,12,0x974183c227065501a8141835d97802bbe588094d9277⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6080,0x359224b070826010e08003881a80ae041,36,0x184245a059e03e10302030c5d086ba16de5e3856997832f92316cbe017c42c625e94bcf0b160236005c0a90dc204ea56c070715b80116530471683df19863268bcb090c⟩,
⟨6090,0x37af9ba12583fc1f20f407403841b60c805c02600b005702080e0060005,26,0x53b064c27be17ac49b858216de12e814c844e01da08c806a05060d765e00aef962005e015f458b12772aac493c926122a⟩,
⟨2767,0xd64892c1fa0f9070836c1b20d004c021c1020710350104060021,3,0x2b3c35d06e6⟩,
⟨6091,0x8c015c0920380100064014005,3,0xa6411900d0⟩,
⟨6092,0x35939bb12583fc1f40e8070837817007103501600ae04902080fc060005,24,0x1ad80c945a000810302049c5bf07fd27bc4f7c2d10a762c625e94bcf057d2b7038b41ef8c9a2f2c022c5d09783⟩,
⟨6093,0xda86c8f37624b08003f41f20e806d82a413008702b812408203e01c00c0040010,29,0xeb3228e5b9c402176c2f12490850a081114a028583260ed207c21408be595df2c405e94bcf122a05e015f458b0017253650c093b933d⟩,
⟨2767,0x359224b070826010e071035015c082038,45,0xb3c184206048b40c5b07c22b3c35d17cd2f98030c5d08b6f2f1c5e0cbe516312f4a046c00b924f249805489150dc91c003708ad80e0e2b7055bc04594c1267a38b41ef8cc31218326813a8e5715f85f00bcf1796⟩,
⟨629,0x1ac9125838413008703881a80ae041,46,0x79303e12dce41e00618ba126c04e545b7940227be5e0c3fd05020a0c251c29c8acf1cae2bf0be0133d298255bcadc0dc21c5a0f7c661890c2b603838bcf1796193442440458017253650c093b924f249805489150275⟩,
⟨2316,0x6b2758e0fd070836c1a009b03001640ae019,9,0xd3509c455bc2a68cc3193431f0926124b⟩,
⟨629,0xd64892c1c209804381c40ae041,42,0x69a84e2298238b457c8e5d2f9224308b083e116de0a50be582320a72035028306bb2aa85e006ec0dd704ea3570aef97a52f3c5e58178057d0116046c00b92772498492c91517902f185e18aab0152⟩,
⟨2316,0xd6483c010007903501840b4041,2,0x27409fc⟩,
⟨1652,0xd64892c130087038815c082038,26,0x56997c10ce81a7894d92772f0656e0716890c1bae14181e700170236395458b057d02a42bb869d02751bf23268bcb008b⟩,
⟨2767,0x35939bb07e83e41d00d806482e015208704001c40a004101f80e806c030,28,0x17ba3ed040b0de20fdc220041d0d8e2af2395c9ff95bc26a04cdcbb013401db656c0b3d17a52f3c5e58bc20a762f1c5e0cadc07fa⟩,
⟨2771,0x37afa6f125836c19009803881a80c205702080e4060005,4,0x17045f105b78aee⟩,
⟨338,0x6b2449609804381c40ae041,51,0x4facade0e57193619f8bb90cc326802b3c76d8ad318a05f043fd093d2f72251c50286741c5a24302d10a761bae5e0c32d85060d3c2bb81e70d3a04ea493092792772536054800b96202cc25e94bcf1796193415f49150df9162c3954045811b⟩,
⟨629,0x359224b07c038413008003881a80ae041,72,0x125e1fe88e2156312f855c46960d2d22c246688cc83e023040fc8a40152a0c20136c5b7951c2f00165453b06a90d741b9828385081b3835e042986590aa42e0c6618d891b0a29344ee0ad1115c36904fe0dfc2f3a5880bd2979e2f2c3268651857d1bf22c58045811b1ccc5cdc73c16ef2eac3990bbe0e6902a442449150dc91c003838ad80d5c⟩,
⟨1652,0x6eaf37597712587e01f20f407083601740980400104070030,23,0x4fe83f58e5710221864312062c0c9a196c28b85830a2428502838a342f005880bd2857d24542c58bbf977d⟩,
⟨1705,0x1ac9ca4892c3f01e00cd04001f20f407083701b40ba05402601000710350104070030,24,0x1a5a44dc8b08b6f07c0142015e82aa059c09e03ec07852f0619d0b0317a52f3c5e5891502f00afa5df06ae1540⟩,
⟨1705,0x6b2729224b11807f03f01e00cd03f41f20e106d035813008003881a8082030,14,0xbc005070f0a14e43da86a92f6854a81ec151c24545df0adc156f⟩,
⟨629,0x1ac9125838413008003881a80ae041,31,0x193429c8a500a04490835d127725361aa4ab782752c405e94bcf179619462c58045811b1cd05cdcbad97671cf05b18732977c1cd20548848922a⟩,
⟨1705,0x359210007f83f41f20e106d03541920a804d826010c060,24,0x1cbe44dc8178d2d2a7c11c4a6817962b605a84b8517372d8c399484897b42a545d9c9ef13fa2a8056e0bad8e78⟩,
⟨2428,0x337426612587802000ff07e83e41c20d806a8104042019,4,0x2f6014903730d5c⟩,
⟨2767,0xd64e6e84960e106d02600e206a02b8104070005,33,0x17aa2f5a046c35483d81cd035704be05072f005df0734909127bc4fe8adc175b2a8054706518e2d15f2395c57e179e2f2c397413a97371cf00548915008b⟩,
⟨2771,0x6b240ae04901c008003200a,8,0x2b20a642a395df2f4a5e78bcb0c9a⟩,
⟨2428,0x6b2737424b0708368130071035015c082038,45,0x1ee126e1db05b78ad300002b3c4be05072f00577cb0317a505e015f408d97372efe5df4bbe0e6927bc4fe8aa015b82eb639e035483d81cd04244a8e0ca31c5a2be472b8afc2f3c5e5872e82751ab80548045922a⟩,
⟨2767,0x66ec1900b605401a806000a,4,0x5b21fe83c29783⟩,
⟨2428,0x1ac912583841b409803881a80ae041,33,0x5390a0e25f0bc00acf0d524fe8aa003d82a38328c178057d023639a0bad8e782ef839a40a910912454357072e8e5715f85e78adc0e2d15f209d4bcb008b⟩,
⟨629,0xd64892c1c209803881a80ae041,44,0x2af250189220b6f14ec2b4c3260539283a2940bc1850224841ae873f9277253625f07168e5715f22bf072e82752b605880bd2979e2f2c0bc02be8b160116046cbad97671cf05db8732177c1cd20548848922a⟩,
⟨2428,0x6b2737597712582600c205701c0080038014,13,0x44e0aa812e828385832f00577cbd2979e2f2c32682be922a⟩,
⟨974,0xd64892c1c0098038815c082038,34,0x1e3079c155026d86190fdc25f02f5881109141934aef8c9a05e0395404585a20cb61a88bbe0e6902a44244915011b15dc34e858b16202f4a5e78bcb057d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6058,0x6b27377978ca4892c4601f80d403f41f20e806d03601700b705482600e206102080f0060020,32,0x15da111016203e0201c452098312c8105a4b8841d15791cae4ffcade1350269a56c0adc0a141e4e5df02d1065b15dc2c58b1017a52f3c5e582be9782⟩,
⟨6058,0x6b27377978ca4892c4601f80d403f41f20e806d02e016e0a904c01c40d406102080f0060020,31,0x452041683e0203220f014b02c410de0a005bd0b6f297e330cbd515b02cf40bc050a0f272ef8168832d8aee162c5880bd2979e2f2c15f4bc11783⟩,
⟨629,0x6b2449609803881a80ae041,37,0x50224ee4a6cbd517c10ff41e14bc197800a0e14204a385390f6a28144fd03ce1c5a24303510aee1a7409d4bcb0c9a1bf2022c08d8e682dc45d6c73c177c1cd20548848922a⟩,
⟨1652,0x6b2449609804001c40ae041,44,0x89c12282a6864d0ce812e828b94be0b762dbc28908722bbe5880b3d17a52f3c5e5864d0c7c162c046cbad8e782f205e307408dcf28640f3829c84f92a5e5470aaa0dd704ea5df07348152212248a8651808b⟩,
⟨283,0x359224b04c01c40ae041,49,0xb6f05a81d50354890507b04fe863c0e2d1cae2be457e0e5d0ce83570a9783ce1428332ca8e05392864555027c8dcf1bae28a413a977f2efa5df0bad8e681cd239e00a9011b2c0c5e94bcf1796193431f065182f00afa4244915008b⟩,
⟨338,0xdd583f41ca0e106c03541920a004c822810e07903881a00ce030,21,0xe5710fe11c462d90231ea25c2c9ef0ff823004174b6194801db04800b3d17a51a8e54bca951193⟩,
⟨629,0x1ac907c03d01e00e507083601aa0c805b02a0140099043813009003801b00c004801e,18,0xb5f88ab1ff02f741620f4a16dc0998308893c0ea224dcbcb0e001c1c56c08c98b6f⟩,
⟨629,0x6b241fc0f807a03941b00d606a83201500a004c822810e08003b01c40d0067024011808203f01c00c004801e,32,0x125854c4b77175a2d7c41608d091f41e9609d43a00be70e3822386cb087f12b0395cb3d17a52f3c37e469d0d47232637f0bce97962b6038386ce0a76⟩,
⟨974,0x23107f83841b00be050027c132087,2,0x7ac129c⟩,
⟨1652,0x19d1078032016c0a80320120060005,3,0x24dc0a78b6f⟩,
⟨974,0x4001fe0e106e036017c0a004f826410e060,4,0x2e7834c01e7129c⟩,
⟨629,0x1ac907e83e01ca0da06b02a0140099045021c10007603881a00ce064024011808203f01c00c004801e,36,0x1a5a316cb9e088a20b01cec8fa01330ce81e1c30883ce2ae209d470016062cf45e946fc952f2a54464c53b001716de05486fe179d2b60383868c951c1a74351cbcf1796⟩,
⟨629,0x359224b07e83e01ca0da06b028013208704001d80e2068033819009004602080fc070032018009003c016,37,0xa13104850cc41e090a0e3812847cf07401d744038a478f751ed64b8876b91f204ea2dbc0a916132f4a5e78848922a1a74547068c8d471bf85e74bcb15b01c1c29d82d1057d⟩,
⟨629,0xd64e6e84960fd07c03941b40d604c82000ec071034019c0c8048023010407803801900c0048016,53,0x11bd1ff024dc162079504cc1e181d3978807e4284c307977f16de160ca19177d24005df0b5f0e681cd239e013a85950b441b9842986591c005818b1016872f4a5e782be9091245437e458b05691a3254bca950d3a1a8e464ca8e0dfc2f3a5e58ad80e0e⟩,
⟨1705,0x12583d01e40e507083701b40d806a832414009904381c4082031,12,0x1dd80f8477a88b41ff03a84b5c16c31db0480046e042b⟩,
⟨1705,0x36a1ac912583f41ca0da06a82801320870388120082031,17,0x148f1eea3e147b591f211a42dbc35497962b602c5868c952f2a5434e86a388dc⟩,
⟨2316,0x337424b0708284132010,5,0x125107c247888f39130⟩,
⟨629,0x6d435939ba12583f41f00da06b026410007603881a00ce064024011808203c01c00c8048016,20,0x16de22e0900177c1cd039a4354890c085609d4848922a1a3254bca95151c1a74351c6bc1796⟩,
⟨3928,0x1bab07e83941c20d806a832418009904501e40e20680338104078030,9,0x6e602a41964b1017a51cd04800a95152f⟩,
⟨629,0x359224b07c0368100071035015c082038,45,0x11e00d5222dc7ac0e682d9248005b7978304ea35e026a8c9916942e0c6c48d850e1e23dc52689dc115c36906fe179d2f3c5e5864d1091245437e458b0dc91c003838ad80d192a5e54a8a8e0ca31a74351c08d808b⟩,
⟨1705,0x359224b07e83e41c20da06b0324132087,17,0x16c9245647e8a0591e223ce534079c97962b6048a8a97952a23265470ab791f9⟩,
⟨3928,0x35920fd07c83841b00d50500264114087,14,0xac695792830523cbb00f7520b03ce8bcb15b02a5e464cab791f9⟩,
⟨6058,0x34dd9d1cd1850018009e04000e0060020,3,0x183c3091783⟩,
⟨6061,0xcdd668c496110070828413207102480fc060005,8,0x10a0e1821e060f121815f437311e7⟩,
⟨6064,0x6b244960da04382000e206a02b8104070030,32,0x2a00ae8bd68b6f2f5417582f5864d0cb647b88f111e70dcc3d6035480172ba45880bd2979e2f2c42449150b16011634e8a8e0ca31a32351c08d8275⟩,
⟨6080,0x1ac908003e41e80e106e03681b00d605c026c128086,16,0x2af25634a4794181bf645fcbad8e681cf056c0707179d2f2c4244a8e0e34⟩,
⟨629,0x1ac91258368100071035015c082038,28,0x145e1fb81f0890c0856203041891e223ce44c0bd80f582f8047e4ab78275212248a868c952f2a5434e86a3808b23265470651811b⟩,
⟨6064,0x3593a6ece883f41c20da06c035813208703c01a806c028,10,0x75603d81b843b5c49b87872b6038387169796⟩,
⟨6061,0x66e8496110070828413207102480fc060005,14,0x3a82190bac0a5821e17ad24a22430178057d0dcc44c08f391e2⟩,
⟨698,0x1ac91258368100071035015c082030,37,0x78505745eb432d95d22c405e94bcf0b16002e1b985b797b023dc3d6084889470f6a1aa4be0156f140a464ca95152f2a3834649150e2d13f809d4bcb0d3a1a8e046c0458ca3⟩,
⟨629,0xd64892c1b408003881a80ae041,29,0xa2f112e0f84486042b057447888f391301eb05f00ab78e2d13f8281413a9796212248a868c952f2a5434e86a3808b23265470651811b⟩,
⟨698,0x3593a6ece88320150071035015c0820300100044014005,6,0x3ec17b20f0e5e94bcf1796⟩,
⟨6064,0xd64892c2000fd07083681ac0a905082640f006a,12,0x23c05b248fd03d81b8456c0707122a2a5454707169796⟩,
⟨698,0x1ac9ce88320150071035015c0820300100044014005,8,0x16de2e7815d17b21c1c5e94bcf1796⟩,
⟨629,0x6b244960da03881a80ae041,33,0x7b50f0a054048602ba2f6047b83730f580d52005cbe011f91c5a2be44560e5d04ea464ca95152f1a325470bcb0ca305e015f4848922a011634e86a3811b⟩,
⟨6066,0x92c1ca0e106d83601920a004c824410e060,19,0x408ca3e8f511e644f787fc170c2e024174b6197392e7834808b090912a52493c9150ed1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨6084,0x92c1e00e106d83601900a805002641220870320180090030,14,0xb9c8d202d8045b47fc093d1e96053c33a1556249e48a800b8ed1⟩,
⟨6090,0x69bb3a20d805f02c01520a004c822010e036,5,0xff81f063d2c49b893d⟩,
⟨6084,0x12583c01ca0e106d8360140099048821c0c8060024010407e030,26,0xb720fd61e463bc840f074e10581ff041b17ca22984b888f907e72f88284c5b797b21da250c093b97852aac29d82d1057d⟩,
⟨6090,0x337624b070836c1b00c905002640c0036,9,0x173c1a404174a5a87fa127a4244927922a⟩,
⟨843,0x1ac9125821c0f2071035015c082030,55,0x2f747da08161bc45f048f9032906961e143fd87972f942dbcbc717830d605f1030805950dcc214c32c96202f4a5e782be909124542c5869d0d4702364a6c93b827515a229343878d8919862e0c4ee0c9a13f82be46d20df91af0361445717961b92380070715b0⟩,
⟨843,0xd64892c10e07903881a80ae041,31,0x5ec889803e116de0568459042b069635e05c18cc31b0a27704570da415f227f0bcb0c9a1bf234e86a3811b1b92380070715b0253649dcaab0275⟩,
⟨2769,0xd64892c1f20f4070836c1a20c905f02e008203f,13,0xe5727be25609ef093d296a5340ad8179e2f2c493c926122a⟩,
⟨6084,0x37ae24b070836c1900a104c82000e205002080e0060005,21,0x83c0fee21bcbd68b6f2f54204432a864d2ba459e894d95561428168832d86e6162c58802be9430⟩,
⟨6061,0x35939ba125821c100071035015c082030,39,0x21a06e10b6f05745eb448615b01c1c5748178057d2aac005c568865b0dcc2c584348d302c405e94bcf0d3509c4493090c156f249648a88fc95b8011638b41a5979604ea34e86a3811b⟩,
⟨2769,0x1ac9125821c100071035015c082030,38,0x48497c10ff41e1443517832f5a251c3da97c415a2196c43496202f4a5e7858b00172b7047e43730d3018b634d4271124c243055bc716834b2f2c022c69d0d470236492c13a922a⟩,
⟨6061,0x4960db04801c4082031,3,0xf840ad042b⟩,
⟨6081,0x359224b07e83e41c20db0688324132087,18,0x921119b2ed03a5cbae13de282652d476c14d02f2c56c0927922a2b7055bc8fc9218⟩,
⟨6082,0x1ac907f83f41c20de06e02e815209b04c821c0f006a,17,0x17c22ed05b9cbae175b2ec04d446e10ed71b92380070715b02ade48607169796⟩,
⟨698,0x6b2449608703881a80ae041,35,0x1ed43c2815012180ae8be117c11cae2bf056897ad22601b9869a8d3009c44860ab78e2d0696005cbcf179605e015f40458d3a1a8e046ca1815562498492c13a922a⟩,
⟨843,0x35921e007e836c1b00a004d82000e206a030015c082030,22,0x6c48d96115c222872b8dfc18b655c4ab78d2c1a425e747000e0e2b6059e8bd2979e2f2c34e8926124b⟩,
⟨2222,0x1ac906001e40e206a02b8104060020,7,0x293432c88ae2c405e94bcf1796⟩,
⟨2769,0x35921fc0fc03f41f20e106d8360136099,12,0x2b1456349271413283047e4ab795b82f2c380070715b0⟩,
⟨843,0x6b243f81f80f003f41b60d8060026c132071035015c082030,12,0xdcc0d2c4570af91bf82b44ad80e0e2f3a5e5869d0d47⟩,
⟨629,0x359224b03881a80ae041,26,0x6fe03df1bf0330c1a5815a2f065df0bb3975b2e6e39fc7348e78057409d4ad80e0e2f3a5e5864d109124542c58045811b⟩,
⟨698,0x37561e007e83841b80d806802800f407903701800ae041,5,0xacd19ec55c46960d2d⟩,
⟨843,0xdd583f41d00e106e03681b00d0050026412808a04381e80f206e030015c09004101d00b8058028,9,0xf8b16de1d0c8f9170c20b05ce4b9e02ba⟩,
⟨843,0x6b244960da04381e40e206902b8144090041,35,0x3ab076313de1dae2dbc22407421bb024308f7034b0fbc56c0bcf1796212248a8514881b1088372c6e68dd704ea3464a950d3a1a8e022c8c9951c1946046c62d8db0⟩,
⟨843,0x1ac9125836810e080038815c082030,31,0x4780b6491fa28163d608fc956f1c5a0d2c6d8088e10e4221cad8167a2f4a5e78bcb1091245437286e582751a3254a8a8e0ca31a74351c08d808b⟩,
⟨991,0x6b244960fd06d035813208704081c40d6041,33,0x11e02d9247e81ec135f0e84050c5b78dd823dc3d603548e2d15f239747000e0e2b605818bd2979e2f2c42449150a291036211068c952a2a3834e86a38017⟩,
⟨2222,0x5f810007f03c81ac0ae03e,4,0x14ce32886e58dcd⟩,
⟨2769,0x1bab07e83841b80d806482c0140099048821c0f407903701800ae041,4,0x2e780ae87829161⟩,
⟨6082,0xd64892c1b40c904381c40ae041,31,0x3e107b588b407c22b44bcf0dcb1b9a54a846e0dfc1eb02430215834b07be375c13a8d192a38328c69d0d470236022c848922a2f3a5e58ad80e0e⟩,
⟨843,0x6b244960da04381c40ae041,42,0xa3c970407b8523c7590e981d483dd47b58ed723e41da46ec0b6f2f8421786fe0f5812181e8821588b711b80d2c1ef95b01c1c5e74bd2979e2f2c4244915008b1a74375c13a951c194634646a3811b⟩,
⟨991,0x35921e007e83701b00a003d01e40e206e030015c082030,12,0x18b60ae84450af91c003838ad8167a2f4a5e78bcb0d3a⟩,
⟨6080,0x35920fd07c83841b40d806b026c132086,7,0x5f008fc956f2a5e54a88c9951c⟩,
⟨698,0x359224b06d01c40ae041,41,0x3e0085645845b783df057421786fe17c023c050c8bbe16c62e6e373c7348e651cf00d2ca950d192a3856c0707179d2f4a5e78bcb0ca3212248a80458d3a1a8e046c6e58dcd2efc5e006eb8275⟩,
⟨843,0x1ac91258360140079038815c082030,33,0x13de2008417476c0db02e782dbc44703df10bc2be4b3d17a52f3c5e58848808b1a74351c08d8dca1b963734927924c249648a873f8dd71bb0555815d0275⟩,
⟨843,0xd64892c1b00a0038815c082030,12,0x1a421388ab78e2d06965e58915008b1a74351c08d82ba⟩,
⟨991,0xd64e6e84960db03d01e40e206e02080c0040011,19,0x189049e860f0890196c32a888a15f227f07000e0e2b605880b3d17a52f3c5e5858b129b⟩,
⟨843,0x6b244960d8038815c082030,59,0x2f809ef14f71d58539076b976017ba1d085798e570cbe050c6d80afc16de220844397c118b634d427111f92ade38b41ef890c22601b981a595d22c0c59e8bd2979e2f2c42440458d3a1a8e046c514881b108837286e58dcd2498492c9151554002e39fc6eb978e1bb0555815d0275⟩,
⟨991,0x1babd37892c1fa0e106e03601600a004c824410e07903881ac0ae041,7,0x2dbc568885e2f4a351c6e58dcd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨139,0x359224b06c01c40ae041,24,0x1a421388ab78e2d07be2430bd6842b11b80d2cbcf1796011634e86a3811b249648a873f8dd71bb0555815d0275⟩,
⟨139,0x1ac912581c40ae041,19,0x21785b78dfc241037e00458dd82aac0ae813a8d3a1a8e046cad80e0e2f3a5e94bcf1796⟩,
⟨283,0x6d43647a40cdd092c1fc0fd07c03b01c20df06d03601aa0d006683241800be05d028013008703b01b80d004c0230100030010,45,0x7250eb624e038e1148235636389b314a8294a3e9486b10231f7a3f48785119a23325c2cb5a11822eb05b1cb7897b62e264a5088311c40a0644e41ee83e12f4a5e78848922a2a5e54a8a3e05072f005e14bbf8509⟩,
⟨283,0xd64ea7737424b0f003f41c20da06c032414009804382000f207103701a80ae030,58,0x8c011972e16140c76092941db630843ad84430160046cbbf8a080a1229d86610b4a0aa416945300c961944395ca3e157128d433d85ee8d2d1a5837885f38c5b111c2228b03167a2d0e5a6cbd2979e2f2c15f40458d5c1c6837247000e0e1b4837e4ad800172a5e54a8a8e0ca3⟩,
⟨629,0x1ac9d4ee6e84961e008083f41c20d806a832414009804001e40e206f035015c060005,52,0x7c202d089c144928f820602818bdf13f42f743f6177f252824f44ed01250258141c26f85091842308c4d10d891ad834b02a90c321b2c5ee84228c961cae55c4a3516872f4a5e78bcb057d2454022c6ae0dc91c0038386d20df92b6054bca951780⟩,
⟨283,0x6b2753b9ba12587801fa0e106d03601920a004c021c10007903881a80ae030,24,0x1ad821d46180bdd184252b862d94f81a5a34c013a811b2cf45e94bcf17961ab836906fc95b0002e54a8a8e0ca3⟩,
⟨629,0x6b2753a1e107e83841b40d8064828013608704001e40e206e03401800ae030,44,0x1db24a5053b122b14aa490464b143d2046395c8cd8fc02ae24604bdb17bb24d851f05ee8de217ce316c447088a1c003838ad8167a2d0e5a6cbd2979e2f2c54bca95151c19465b54b64973c2e185ce4bb41738⟩,
⟨698,0x6b2753a1c808083f41c20d806a832413008704001e40e206f035015c080030,32,0x1db6408c3ad947c0f6c2f74bbf89da024a04b02848d891ad815486cb17ba192c395cab8946a2d0e5e94bcf17961b4837e400b8de41b92380070715b0⟩,
⟨843,0x36a1b23d4e83541920c503c81c40d0005,9,0x1251b0a04b05ee8d7828f85200bd2979e⟩,
⟨629,0xd64ea743c20fd07083681b00c9050026c13008704001e40e206a030015c080030,43,0x306c94a0ed01842408c6140c5b11063788915943e232e466c8c097b4057437906f382752ed05c30b8e16c92e705ce4b9b973c2cf45e94bcf152f2a540d2c00b8da41bf237247000e0e2b6054706519796⟩,
⟨283,0x1ac9d4e892c1fa0e106d03601920a004c021c10007903881a80ae030,30,0x6b6087518602f744450c21295c316ca7c0d2d1a6051a855a811b04ea3800707167a2f4a5e78bcb122a011635706d20df92b6054a8a8e0ca3⟩,
⟨629,0x6eaf4dc10107e838413008003c81a00ae040,10,0x2a90509192c5dfc72b8ab62ae251a8b4397a5⟩,
⟨698,0x69b82300c004c02400f207102b8100014005,7,0x14e8bd304ee0dc25dfc5478ab6⟩,
⟨991,0x669049612804c02400f207103400c0052005,2,0x1e100b3⟩,
⟨2142,0x12587f42000c105e02a4140040,5,0x12ac153c4cf0b7f176c⟩,
⟨2769,0x364608003c81bc0d406802b80c0052005,9,0xd8913b41cec3db01332c0c5a1cbd2979e⟩,
⟨4408,0x34dd9d112587001fa0e105d0280080028,4,0x253e1e283c38ab6⟩,
⟨6074,0x6b241e008003c81a80ae019,4,0xcba154829d0c9a⟩,
⟨6081,0x359224b07e82000f2071035015c092005,22,0x6118b7717c006040c00e57169824f464b0ca6132c2e30b1896872f4a5e78bcb0c9a1c6836906fc95b0⟩,
⟨283,0xd64e9bc4960fd07083681b00a004c021c10007903881a80ae030,5,0x11b16de5e38be08017⟩,
⟨6082,0x3593a6ece884001fa0f406e02e814008003c81c40d40570280100060005,18,0x54f143e0f0e3788568888311143800707167a2f4a5e78bcb0da41bf256c0a228ab6⟩,
⟨283,0x6b244960fd07083681b00a004c021c10007903881a80ae030,35,0x22386f10ad1287c44e0bb416fe2e705cf06968c5b2f8451142828ab604ea5e0c08d977f0a125ee8b3d17a52f3c5e580458d5c1b4837e4ad800172a5e54a8a8e0ca3⟩,
⟨629,0x66e813c098048013c03000f,6,0x1f0837e0a0e183cbc00509⟩,
⟨6082,0x359226712584001fa0f406e033814009e04c02400f207103701a80bc057028013c09a030,28,0x287c2178a228785156a09d42a904b70e4a132838e0377168c35b05fa0de211045914b3d17a52f3c5e580458da41bf256c04c6893d⟩,
⟨6082,0xd64ea744961e008003fc1fa0f407083701b00c905002600f2071035015c060005,24,0x24a04b06c48d6c18605f086108bdd253833d82389161296052b862d8d301a5a5e94bcf17961ab836906fc95b0⟩,
⟨6084,0x1ac9d4e88c43fc10007f83f41da0e906f02e813e08a03c81c40d4005,22,0x9c08bdd20f004949448d85025851306bc158d2b165628ac117a52f3c5e586e48e001c1c36906fc95b0⟩,
⟨6082,0xd64ea744960fd07083681b00c9050026010e07903881a80ae030,54,0x6c70fbb186037906f393de1842220823894b018b63ef4be2129c1bc448aca1f17b4232e466cbb411812e185db4b64973a2e705ce4b9b973c2f840d2cb3d17a5212248a86ae0dc91c0038386d20df92b60005ca97952a2a38328c72e8e571be4046cbcf1796⟩,
⟨6084,0x353a1e00a404001c20dc06c02800d006002c015c092005,7,0x2cf0610818129f0316c6980d2d⟩,
⟨6092,0xd64ea741fa0e106c03541a00a004081e40e206a0300144092005,15,0x5eeca7994881af035e85ee818916ea3160bcb0dc91c003838ad80e5d⟩,
⟨6092,0x1ac9d4e83f41c20da06c034014009b04382040f207103501800ae049,45,0x1260245641d077b8ef918365408a800d8e18422d0059e0b5103025f308488dc91c00383872b8df22d925b3cb9e171c2e6e5ed0bb417382f882e3064d00171b4837e4ad816312f4a5e78bcb0e5d2a5454bca8e0ca3⟩,
⟨6082,0x6b274de24b07e83841b40d8050026010e07903881a80ae030,28,0x17ba2fd0a7201891ad830845a00b3c0302316cbe60b8c16de5f08bc70e0e2c625e94bcf1796193448a86ae0da41bf256c000b811b⟩,
⟨6093,0x3c210007e83c01b80d806a832414009d,15,0x52409b61181287c4980936119724d454bcb9c96cf2e785d10bb41738⟩,
⟨6094,0x1ac907803541920c503c81b00d4005,11,0x5d46ce0d782af2520059c97961b92380070715b0⟩,
⟨100,0x6b274dc24b08003fc1fa0e106c03541a00c9062028013e09804381e40e2057,32,0x5743b4c94700642898529498a158d2b1656287de97bb1c003838ad815df2f4a5e78bcb122a05e015f404580172eda5cdcb8617391a5a54a86ae129c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨100,0x3593a6e12584001fe0fd07083681b00d0064828013008703c81c40d4057,34,0xbc38806156e4df8a22943e103037886bc17ce2900019091597cd2f685da0b6497382e7834b4bcb122a1bf2022c6ae0dc91c003838ad800172a5e54a8a8e0ca3⟩,
⟨100,0x1ac9d37092c2000ff07e83841b40d8064828013008703c81c40d4057,40,0x232e460491597ce25383788698143e2f685cecbb416c42dfa5be8b7d96f9255a4fb09f0144527bc0ae8238916100c8577cbd2979e2f2c48a8178057d1bf2022c6ae00172a5e54a8a8e0ca3⟩,
⟨6095,0xdebe9b81fa0bd0360100060005,13,0x324024e01f040305d62f0e5dfc55b8ab624d44df8a228a50⟩,
⟨6096,0x353a2250ce06681fe0fd07683841be0da06c03541780ba050026c0e2051,12,0x21b846045ee90ab232e2f889158c2125385400a97952a⟩,
⟨6097,0xd64eb1f4dc24b11883841a00c004f826010e07903881a00ae030,24,0x1e280f783c400670a125e1c062977f05742adc55b15df2c0c5e94bcf179605e015f4848922a011638d000b96b8⟩,
⟨6098,0xd6483c01da0c503c81b00d4005,11,0x5d46ce0d782af2524059c97961b92380070715b0⟩,
⟨6099,0x24b0e003fc1fa0e106082e014009f,2,0x956928e⟩,
⟨6100,0x6b274dc24b11883fc1fa0e106d03401740a004c025410e07903881a00ae030,14,0xbc8178c2fa22accbe9922b232e4668915008b2a38328cb6496fe⟩,
⟨6095,0x6b274dc1fc08003f41e80f006e03140f206c0350100060005,6,0xa1f17d22f9e5e94bcf1796⟩,
⟨6097,0x6b244960fd07083681b00d0050026010e07903881a80ae030,37,0x17902fa25e309158ab324d45114a1f0de22f9e4604bea17b42ed05b24b9c17392e7834b4915008b1ab836906fc95b0002e54bca95151c1946397472b8df202365e78bcb17c2⟩,
⟨6100,0x34dc24b07e82f413c040,7,0x178c2eb06112efe2ad89351445⟩,
⟨6101,0x1b23d3709f83c00e106c035419c0c806002e814009e04c02040f207103781a80d006002b8100014005,24,0x1b1230c04f48c21131a2db849e80d70aa414e86f984ba0a123444308977f15660ae855b15df2d0e5e94bcf0e5d⟩,
⟨6102,0x49619b07e83841b00d5062030417c0a0,8,0x255a4668b7e91812d905b18a97952a⟩,
⟨6101,0xd64e9b84961fc0f003f41c20da06c03441900a004c02040f2071035015c060005,45,0x10c82182437c55390ab2df65b30b549181232e48acbeb17d52fa42208a298de2287e50f8bda167a2f4a48a8178057d1b4837e4ad8152f18b653e0a8597d4253834c06ae152a2a38328c72e8e571be45e78bcb008b⟩,
⟨2488,0x1bab13f08c445a22510e87401fa0e106d03601ac0d506883381900bc05d028013c09b04382040f2071,31,0x45e44dc09b70382525078713de127a560481990bc21904bb86f99479224043688c090ab232e48ac6fc801a002e54bca9516b82d925b3cb829701⟩,
⟨2488,0x6b244961e007e83841b40d8050026010e07903881a80ae030,40,0x10bc5ec429d0ab70a0a50cca1a09b82e465dacbb517692ece5db0bea97d42538542ca7c0d302454022c6ae0da41bf256c000b952a2a38328cbc180642f84395c6f9179e2f2c397408d97d1⟩,
⟨6101,0x3757a6e12588c41fa0e106882f41740a004f826010e08103c81c40ae040,23,0x4f787770df329ee4a24778116622d041e015d137e288a577cbd282f00afa424491500172daa4a7072b8df2⟩,
⟨6101,0xd64e9b849623111287f01fa0e106c03541a20a004f826010e08103c81c40d4057,35,0x3bb894613de1be653dc778116622d00ae8be9919a23025f486f1143e2faa4a70aef97a505e015f46fc808b002e395c6f9179e2f2c5b54b7f17b41cba54a8a97922a⟩,
⟨283,0x359224b07e83841b40d8050026010e07903881a80ae030,27,0x5f488c08de2232e50f891597d42faa5ed0bb416c92e705ce4b9e09b82fa25f0872e811b2a5454bc9150df9011654706518017⟩,
⟨2488,0x1a9d133092c19c07f03e81c40c0051,6,0x5e10e3f17c4316861094f7⟩,
⟨6082,0x6b244cc0fc04001fc0e807103601a80d006002880f0060005,14,0xc88bc21ad8308c71f8d961850290c447167a2f4a3948bcf1796⟩,
⟨6097,0x3593a6f08083f01c20df03c81c40d406002b80c0036005,37,0x15fc05ca06c0396871c14be35b062b881c1b025f085a505a6110232586510e572ac433d8b4d82f0003427e83db093d1290276870b8da41bf256c06f88e522d0e5e94bcf1796⟩,
⟨6101,0x6b274de0fc07083440f2071035015c060005,19,0x2d000c08b8c1ad82dbc43f089018b658c4bd28c9a1b4837e4ad80df11ca45e78bcb178e⟩,
⟨6102,0x1ac9d37e7444961c807e03601aa0d004381fc0f207103501800ae030,44,0xe841cb438e0edb14be35b0811834b18ae20706c08fc00b4c2dbcbe109b8192e2d285c18881192c3288b4d857d1b923800707001713f41ed849e894813b4385c6d20df92b6037c472916872f4a5e78bcb178e⟩,
⟨6103,0x1ac9d4e88743900d806a83401920a904381e40e206a,11,0x3ef49a4034b2f2c37247000e0e1b4837e4ad80017⟩,
⟨6104,0xd6481f40f2071035015c092005,15,0x32786b60ca603102e3070716872f4a5e78bcb0c9a1b4837e4ad80df1⟩,
⟨6105,0x353a17c07083741aa08003e81d00e203c,5,0xbf617ba28f8a758cee⟩,
⟨6097,0xd64e9bf3a224b08083f01c20d806a828010e07903881a80ae030,33,0x146b0eb6395cbeb97d62e185ce4b9b8d2c2fa215f40458d5c0f6c5f545b797d8002e5f64bc709fa13b436906fc95b02d0e385c6f88e522d285e94bcf1796⟩,
⟨6097,0x6b274de24b07e03841b00d5050026010e07903881a80ae030,53,0x11812336512055493ec1408285026f85050eb61e1472b97d72fac5c30b7f17392e6e5cf069697d12fb20d2c5b797d52f1c5a502be922a011635706e48e001c1c27e850287b613b4385c6d215b02d0e5e94bbf85092f7437c46fc97d81ca45e78bcb0017⟩,
⟨6102,0x6d435920da06c03401920b805802a414c087,5,0x16e21f323eb4bcb15b0⟩,
⟨6106,0x1ac9d3767440fe07d03b01c40da06a034017808c03a,12,0x14be1cb438e0d960fde35b040e0d812d365e94bcf1796⟩,
⟨6082,0x1ac9d3767441f807f03c81c40d406002b80e8060005,22,0xbe108832fb4325c5a50c96194459e84fd093d1290276870b8da41bf256c06f88e522d0e5e94bcf1796⟩,
⟨283,0x1ac912583841b40d8050026010e07903881a80ae030,60,0x186035b0610887e111453e062d8d301a5a5f645b7173b20d25bf455393ec28d6395cbe1132909be141455b0787126e5e0cbe897d82f0c5dfc3db0948140a27e828489da2f74385c6f88e520236005c7000e0e2cf45a1cb4a17a52f3c5e582be90912454022c6ae151c194636906fc95b0⟩,
⟨6097,0x6b272ee10107e83c01c209803c81a80ae040,6,0xbc00507156a5ee8a350e5d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6107,0x6b2753b97711807f03d81e00ce06681fa0e106d036014009b04c01e40e206a030015c080030,28,0x26d8524086d1184287c42ac930119724d448ac94e0879184253e062d8d301a5a5ed0be8952a2a5e5e78bcb151c194636906fc95b0⟩,
⟨2488,0x1b50d91e9bc4960fe07e03841b80da06c030414009804301e40e206a034015c060018,41,0x3e0089239bca12906f24d0140894a0d2c16de26e062d8b831102325872b8d5c2e6e39e0bb18e652f1c142049e87850f6c1fe8bc005072ef839a4848922a1290276870b8df11ca45a1cbd2979e⟩,
⟨2488,0x1ac9d37892c1c20da06c028013007903881a80ae030,49,0x106f15444ab0a3589b80f0a2ad4bec97800f6c28144fd050713b45ee870b8df11ca45f6cbc716872d285e94bcf179601163570a8e0ca31b9238007070da41bf256c073416ca2df25cdcba197671cf05b18732977c1cd2046c848922a⟩,
⟨283,0xd64892c1c20da06c028013007903881a80ae030,33,0xd6c04ee09ec14b91381ca437c4bdd053a0a0e50c8bc0178313705dfcbbe977c2df239a473c011b2c0c5e94bcf179605e015f4848922a011636906fc95b0⟩,
⟨2488,0x6a741fc0f407903c01bc0dc06c03541a00c906202a410e04e,19,0x4e4060d8fa01f3c3be08071198233446009a417492e385c2cb85102020463f006108edb⟩,
⟨6107,0xd64e9bc49610107e83841b00d5050826010e07903881a80ae030,39,0x110c43c89b80f0c5e20058034b14105dfc1d68b6f09be14142848ab52f825ee895e92c32ae251a872e96062f4a5e78bcb057d2454022c6e48e001c1c36906fc95b0002e54bca95178e⟩,
⟨6108,0xd64ea744960fd07083601aa0d0064830014209e04c021c0f20710350100060018,26,0xbeb970b22fe46003ad91970160140c1d68ab52c0c5e94bcf152f2a545dfc284834b002e36906fc8dc91c003838ad81796⟩,
⟨6109,0xd64866c1b00d006482e0152087,7,0x3af4b7216c92d8c5e58ad80edb⟩,
⟨6108,0x1ac9d4e892c2000fd07083681b00d5068032414209e04c021c0f20710350100060018,27,0x5c30beb97692ece5ed091e17dd26781e1405803e10a04140c8a112622fb85818bd2979e2f2c48a86d20df92b60005ca97952a⟩,
⟨6108,0xd64ea7449610007e83841b40d806a83401920a104c021c0f20710350100060018,26,0xbeb875b2e180f7cb9c97372f0034d455a9239227c4a18bee16062f4a5e78bcb122a1ab836906fc95b0002e54a8bbf8509⟩,
⟨6110,0x6b274de24b07e83841b40d804c021c10007903881a80ae030,29,0xd6c10ea30c06108bdd111452c0a570c5b2fb82dbcbe097ba1c003838b3d17a52f3c5e580458da41bf256c000b978e2fb6046ca8e0ca3⟩,
⟨6111,0x4cc0ff07e83941c20df06c03541a00c9060028413606002000a003c010,15,0x5ed4a7993451a685df43ad94f70c1e1844a801239212254bca950ab5⟩,
⟨6112,0x7842000fd07283701b00d50680324188087,10,0xac1143e23363ef4bb411812e185ce0b9c952f⟩,
⟨6107,0xd64e9bc4960fd07083681b00d0064826010e07903881a80ae030,67,0x2ec459d088217c40c446180be007663084a7b86102fbe540091c8d352fc029346bc0d6c13d2278025d04d709a813582270057127a0340032803e01da0b382a9053a2fb80d2caef95ec2c8a59e8b4397a524540bc02be808b1ab837247000e0e1b4837e4ad806e6002e54a8bc717db023654706518e571be45f78bcf1796⟩,
⟨6108,0x1ac9d37892c1c20a104c01e40e206a02d0124080005,18,0x1f08502228449889430ab5075a030c0798b8c2bbe5e94bcf17961b4837e4ad806e6⟩,
⟨6111,0x6f5f3a224b0708300142098038814009e04d02000c0030005,18,0x19208160bce1fb026e005e07000df81088077010a137c1d695d20afa48a83730ab5⟩,
⟨6113,0x4600f205701b8080032005,2,0x768552⟩,
⟨6107,0x3593a6f12583f41c20da06c026010e07903881a80ae030,52,0x64820582f387ee0b1e139c308005e07000df81088077010a0f84281050324c44a18bef97e12efe5e984a4093d18422f7423894b0295c451062d97db16de5f7072b8df22fbc5e38ae915df2f4a5e78bcb0c9a24540bc02be808b1ab81b9808d8017⟩,
⟨6110,0xd3704601c20c005082600f207102b8100014005,3,0x451815d0ab6⟩,
⟨6110,0x69b84961180708284130079038815c080005,14,0x3285520a740f8428192b82284498894317de2f060bc02be86e6⟩,
⟨2191,0x3593a9d12583f01c20da06c03241800b8050826010e08003881a008003c01b00c0050018,27,0x55e49a29346111e4b807cf880512705e2050400b509be14141d6875b156a56c0bd2857d2454005c729179e2f2c5e14bbf8509⟩,
⟨2191,0xd64892c1c20da06c026010e07903881a80ae030,56,0x71e021444504490fdc49043ac923c2fac02d4bee8f9f07c21e143fd05020a0645089311286111e24f43db0948140a27e84ed17ba1c2e37c4bea8e5216de5f6cbee178e2fbc005cae915df2cf45a1cbd2979e2f2c3268915008b1b9238007070da41bf256c0373011b⟩,
⟨6102,0xca4892c33411807083681740a104c01e40ae040,16,0x52805642a9053a07c0141cbbf1780156a44dc91e122a05e015f4373177c⟩,
⟨283,0x6b244960e106d036013007903881a80ae030,28,0x52805642a9053a07c045082811252156816d893417d62ef85b187348e65111e1b9808d95df2f4a5e78bcb02f00afa4244915008b⟩,
⟨2191,0x6b274dfa4007083701b40d8068032414009104381c40d606803000c003200a,17,0x13492e765eac69687681cba019c44715b02c0c59e8bd2979e2f2c37286e58017⟩,
⟨2191,0x6b274dfa40ce8092c1c20dc06d03601a00c9050021c0f207103580c0032010,17,0xee107bc1da076307de1b60223c1ee95b005e015f4848922a1ab80f84bbe977f⟩,
⟨6107,0x6eac4960fd03c81c40d605702480c0032005,19,0x2f80611893d1cae2dd45bb84bd1be4220806b88721748577cb3d17a51b94372c29d0552⟩,
⟨2191,0x6b274de24b07e83841b40d8060028013008703c81c40ae030,27,0x223c8b08b6f2fb60f8450405092efa0314a19977f1500577cbd2979e2f2c022c71a0a292f205e306ed011b002e54a8a8e0ca3⟩,
⟨6114,0x34df9ba12583fc1fa0f007083681b00d506803241820a004c021c080018,28,0x26d851f0ac1137a23025f0c553919a1db24a38be9929c0a065f34b9c96d52dfc5cf0ba2143e2ed05ce06968d5c288a54a8a35152f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨6115,0x69bc49617007e83841b40d806a83401820a004c021c0f20710358100060018,45,0x11531540374c9ef138117c02f741f08c2316ea10f05bb888217482dbcbf10e39287c50e8bb417612dfc5b24b9c17372e7834b46fc8d5c1b94372c6e6952f2a545e38a3514450a0e5e00bbf8509142814146eb8a29⟩,
⟨6116,0x2e007903881ac0a0030,5,0xda91104221c6e50dcb⟩,
⟨2191,0x3593a6f12583f41c20da06c028013008703c81c40ae030,54,0x9b6147c2b044de88c097c3154e466876c928e2fa65f4071c922b2f6850f8a1d17cd2ed05d10bb096fe2d9e5b24b6a8b6f2e705ce4b9b973c2fb634b4bf1944528d4223cbc7122a1bf2022c6ae0dcd18b65f9008d967a2f4a5e78bcb00172a5e54a8a8e0ca3⟩,
⟨6096,0x1a6e12587001fa0e106082800d6028,8,0x253e1da83a18a2910362110a198dd8⟩,
⟨2191,0x1ac912583f41c20da06c028013008703c81c40ae030,33,0x670fc65f40b7f173c1a5a1424a35177f156e3760447952a1c003838ad8160605e015f46fc808b1ab854706518dd918b65f9008d967a2f4a5e78bcb0017⟩,
⟨6099,0x24b07903a01b40d806803241300870358100050018,13,0xfaa26781d1c3aa0a8014285dfc28285091452206c4220dd7⟩,
⟨6099,0x6b274de24b07403841b40d8050026010e07d03c81c40d605d02b8144090028,38,0x5ee8d0c17c40b10a800c23044e395c62d0c4a09ae328849e89ef13141548be98b6f2f1c56c0aef968701163570a8e0ca318b612284fd0a421be2385c6e516942f4a5e78bcb0dcd⟩,
⟨2191,0xd64892c1c20da06c028013008703c81c40ae030,45,0x16e41d643a2c76903e12efa4cf01e000c528665dfc3a18ab71bb05f4c3ef0db019bc22384390df11ca4223caef922a011638d05148dd9103621106e50dcb1b9a5e40bc60dda18b65f9008d967a2f4a5e78bcb0017⟩,
⟨6099,0x92c1c20a104c01ac080018,7,0x140c931128615005dfc2848dd7⟩,
⟨6115,0x19d008c038414209802b80e0014005,4,0x2f4c4518bbf86e6⟩,
⟨2191,0x6b244960e106d036013008703c81c40ae030,24,0x2f4c183c8a1128615005f8c25d044e01a0154829d17d30dcc223c00b95df2f4a5e78bcb02f00afa022c6eb811b⟩,
⟨6117,0x1e007e83841b00d50680304140060,3,0x34b4a35152a⟩,
⟨283,0x359224b07083681b009803c81c40ae030,55,0x4a8072b8747194429403ef090513de2908447098a1c2e37c472917e515005f5850a177f28645df42a9053a2ef85b18b9b96f909f239a47328e78111e316cbf20dd71b9a372c6e50844103628a408d95df2cf45a1cb4a17a52f3c5e58848922a01163570a8e0ca3⟩,
⟨2191,0x6b274df9a412587e02000f907a03841b80da06c032414009804381a0060029,13,0xad140a0f08a0997ab29a056c0b0317a52f3c5e586ae0017⟩,
⟨2191,0x359224b07e83e41c20da06c03541a00c0050026010e0710350100060018,36,0x2b1a5ecca0c13fc27c224e016c888f2eba1f60b9c17390eb634b439f179605e03570a970dc91c003838ad817801410141426f8ab50afa48a8bc28ab62efe1424a95156f⟩,
⟨6118,0x6f5c4960c004c02400e2068028013c09a04001800a4030005,21,0x324102c1fb01c009fa041802b403001262ba4581826f857d24545dfc284807707c2141cbc00ab5⟩,
⟨6118,0x6d4359224b07e83e41c20da06c03541a20c9060026010e0710340100060018,46,0x9bf0805287620586f108821864395c7e117682e885d7cbae140d26a24cf43ad97e618422f74a5814ae22c25340ad8167a2f4a5e78bcb0df91ab8005cbc40a080a0a137c55a857d24545e3855b177f0a1254a8ab78c5b⟩,
⟨6119,0x11283d01b80d806a831017c0b805b829812c036,4,0x233224a88c096f0⟩,
⟨6120,0x1ac912583f41c20da06c034418009804381c40d406802b80c0052018,71,0x2f4485f17182e245aa4bf392871e9a16cc13a881e06ee308441607ec29c84598a79872317882f746bc0d6c02f005e859c8287192e2d289f0874000a624e049e8132057a0b64b0316312c8a5e94bcf0c9a05e054b800b8a080a0a137c55a857d24545e14bc7152a18b62dbcbf30dc91c003838ad80e2d02365e58a8e0ca3156c5dfc284808b⟩,
⟨6063,0xd64892c1fa0e106d03601800a004c021c0e206a034015c060018,63,0x466c8c0143b1672378814388821694378c72b829601865f14bd7976807c25b3cb64975c1f860f609a8933d1b841d6cbf40b6f2fcc58c4b3d17a52f3c3268178057d212248a86fc8d5c2a5c37247000e0e2b60005c28397800a0a2ad4bc70ab62efe1424a95156f18b6223c716811b2f2c5470651808b⟩,
⟨6085,0x33fd9d10fe03f41f20e106e01c40da04d,5,0x137e100a50ec40b0de2⟩,
⟨6118,0x6f5c0d80300168074018005,3,0xc9009385e7⟩,
⟨2191,0x6b244960fd07083681b00c0050026010e071035015c060018,67,0x50ec9bd137e100a5f98be284dc0c764a046980fc200ee5cecbb417442e642f741f0975f2eb85d6ca06906a296052b87e183d826a24cf45b7875b173c1f546d817af111e55bca9517a52f3c42446fc8d5c2a38328c716811b2f2c37247000e0e2b60005c28397802f10282028284df156a15f4915178e156c5dfc284808b⟩,
⟨6063,0x6d4364797607a03a01b80d806a834019208a03e81c40da010,4,0x1af05ed46c08de2⟩,
⟨6085,0xda86c8f4df9ba12583f01f20e807083701b40d806a83401920a004c024410e07103501a0060018,35,0x140c89c929429ac30846078c281bce2238bd78d2c2e745c70b8808812e1a5c2872b8ec72ae0397476997ab089859e8bd2909124543570a9705072f005e38729179e⟩,
⟨6120,0xd64e6904960f907083601a00c9050026012008703e81c40d406801800bc052011,29,0xd271cba51c859c888e1f881bf06c08d8e1ad81cb83918a0504b002b403001262c0c59e8bd2979e1ab837247000e0e002e5340bcb15b0⟩,
⟨6085,0x1ac912583f01f20e106e03681b00d506803241800a004c021c0e206a0340100060018,38,0x4228e57111c55c072e97c30cc43b6c99e875b2fd01fb005b03e12f8a59e8bd28d5c2a5c37247000e0e002e141cbc004df156a15f4915178e156c5dfc2848e522f3c5340bcb15b0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6085,0xd64892c1f80f907083681b00d606803241800a004c021c0e206a0340100060018,49,0x3d926f41104968888225cc210840287ec2fcc35e06b6007d03222fd8b858bdd09ce3ef4a759274291a5f14a68167a2f4a54b8a8e0dc91c003838ad800170a0e5e00bc40a080a0a137c55a857d24545e3855b177f0a123948bcf1796⟩,
⟨6120,0x24b0b803d01ca0e106e03601aa0d0060028013009103e81c40da0670248100060018,34,0x94a05031a58465cb9c118118425c5cb8c0b7717a021bc8638842291020143f60bdd10382fd86ef0de21ab85e20504050509be2ad42be922a2f1c2ad8bbf8509⟩,
⟨6121,0x6eaf4dfa40cfe83f01f20f407083701b00d006402800e206c03501a00ce06001800a4014005,15,0x5d74b9c93fa1a5a37d872e888e0e7624e009902d92c0c59e8bd28b6f⟩,
⟨6122,0x1ac907e03e41d00e106e03601a00b805002040e2060,7,0x50446968df61cba56c0bcf1796⟩,
⟨6121,0x3593a40ce883f01c20dc06c03541a00c806002800f007103601a80d006002000c0014005,23,0x395c6cb0870111c5fa899e8dc20eb65fa4ad8167a2f4a54b871697851ad806205b78ab61c1c3948bcf1796⟩,
⟨6120,0xd64892c1f80e106e03601aa0d0064030014009803c01c40d406802000c0030005,37,0x884087821081f087ec2fd020706ef17e92cf45e941780d5c2a5c38b428397801410141426f8ab50afa48a86b60d7803102dbc55b177f0a123948bcf17961b92380070715b0⟩,
⟨6085,0x6b244960fc07083681b00d6068030014009804381e00e206a0340100060018,27,0xcd803e817816ea2fd85ee84e729d649d067717e816de5f14b1f17a52a3838b400b9780156a5e3855b177f0a123948bcf1796⟩,
⟨6085,0x359224b07e03841b40d806b03401800a004c021c0f00710350100060018,57,0x44911104f784228ebb0fd8509472b9350016c55c072e975f2ec20f84693970e2e144c2cb738ec71d8c198876d933d16de1d6c5cf07d51b605f14b3d17a521223570a970e2d2a3837247000e0e2b60005c283978009be15f49150505156a5e3855b177f0a123948bcf1796⟩,
⟨6120,0x37579d1cbb03f01c20d106483000e206802000e8060005,16,0xfd8210005b088218420f846ef14b022c22240b3d17a52f1c2ad87290c5b⟩,
⟨6121,0xce885c018007d03881b40d00670280100074030,5,0x8420fd8221040e0dde⟩,
⟨6120,0x35939d1cbb03f01c20d106001c40d406802000e8060005,22,0x1f09168016c30843f60c3010842208bf48d6c03102dbcbf40e0e2cf45e94bc70ab61ca45e78bcb0c5b⟩,
⟨2191,0x359224b07083681b00c0050026010e071035015c060018,56,0x2af240ac7d00fa52e1a4038baf12e0281a370c4028874016c30845ee83e1296052b88b08edb267a2dbc3ad8b9e0faa36c0bf417c51ca4223cbc71788156c2820bbf850509be141c28497a52f3c15f4915151c194638b408d97961b92380070715b0002e5e0055a808b⟩,
⟨6085,0x6b274df9d007e83e41c20da06c03401920a004c021c0c0057,23,0x11450282c40dc2504cbe197ab29a056c0aef97a52f3c5e58a9700172efe5d74b9c8d2d2ade54a8a8e0ca3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<96 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7c00f4bdf003c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xf601e803c807800ee01d803a80742fcc01cc039007100e001bc037006d05745f8cbd3006c00d601a8034806800ce0198be5806500c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c0114022004300840104020003f else 0x17802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d011802280448088010e0218042808401060208040808000fe01f803e807c)) else (if page<4 then 0x1f403e407c00f701ec03d407a00f301e403c407800ef2fc203b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e97df01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1018002fc05f00bd else (if page<5 then 0x26c04d4bd60134026604c80988130025e04b8096812c025604a80948128024e049809281240246048809097a90240047c08f011d0238046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e04180828104123e040c08101012fb65ec408000ff01fc03f407e00fb else 0x2dc05b40b6016b02d405a4bef17dc02d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ac17d502ae05580aa815402a619d039e81512f9e5f08bf401502f92053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004fc09f03df15a204f409e013b027404e409c0137))) else (if page<9 then (if page<7 then 0x350069c0d301a50348068c0d101a10340067c0cf019d03385f48be7034b033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c48188030e06180c2818403065f04bec17c4030406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f else (if page<8 then 0x3d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a9 else 0x44c08941120223044408845768220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e0818102820402b2080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e9)) else (if page<10 then 0x4cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227 else (if page<11 then 0x54e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a027304e409c4138026f04dc09b4136026b04d409a41340267 else 0x5ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3856982cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780ae403182b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8)))) else (if page<18 then (if page<15 then (if page<13 then 0x64c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d42b3c17482e8 else (if page<14 then 0x6ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327 else 0x74c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e1413a838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b48368)) else (if page<16 then 0x7cc0f941f203e312180f881f083e02f6a0f781ee83dc07b60f681ec83d707ac5ebc1ea83d407a60f481e883d0079e0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7 else (if page<17 then 0x84c1094212042308441084210041f083c107420e041b0834106420c0417082c105420a041308241044208040f081c1034206040b081410242040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e7 else 0x8ca1190231846208c2118022f845e08ba117022d845a12f8116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427))) else (if page<21 then (if page<19 then 0x94c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c0237846e08da11b0235846a08d211a02338466 else (if page<20 then 0x9ce139827284e409c6138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7 else 0xa4a149029185220a42148028f851e0a3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027797e209dc5f4cbd704ed111e13b027584ea)) else (if page<22 then 0xac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154cbdd05520aa215402a7854e0a9a15302a5854a0a9215202a385460a8a15102a185420a82150029f853e0a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a02938526 else (if page<23 then 0xb4a16902d185a20b4216802cf859d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b30565 else 0xbca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a6))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xc4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e6 else (if page<26 then 0xccc199433206630cc2198032f865e0cb6196832c97aa0cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f17a70c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a03138626 else 0xd4e1a9835286a40d461a8863b06a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06730ce419c4338066f0cdc19b4336066b0cd419a43340667)) else (if page<28 then 0xdd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a8 else (if page<29 then 0xe501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e9 else 0xed01d9c3b317d00eca1d903b187620ec21d803af875e0eba1d703ad91380eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac3950729))) else (if page<33 then (if page<31 then 0xf501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b50769 else (if page<32 then 0xfd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a9 else 0x105220a04138826104a209041188221042208040f881e103a207040d881a1032206040b8816102a2050409881210222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e9)) else (if page<34 then 0x10ca2190431886210c2218042f865c15a43c9c33a885d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c9f70846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a else (if page<35 then 0x1148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c4490891112022380a9088d1118222c08d888a1112222044397e4110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a44340866 else 0x11ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e00ad08b7116c22d445a08b3116422c0bd688af115a22b045508a91150229c45308a5)))) else (if page<42 then (if page<39 then (if page<37 then 0x124a249049189221242248048f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d2680242c48509091210241c483090512085f2848189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e6 else (if page<38 then 0x12c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e1fe849b0935126824cc4990931126024bc497092d12585f9c495892a125224a04938926 else 0x1348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b28964)) else (if page<40 then 0x13c8278c4f109e113c0277c32e89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a5 else (if page<41 then 0x1442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a283050597da141428245040a07140c28145020a031404280450009ff13fc5ee44fe89fc13f627e84fc89f813ee27d84fa84e813e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e5 else 0x14be297852e8a5c14b6296852c8a5814ae29584570a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a452fb229105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a22))) else (if page<45 then (if page<43 then 0x153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f25f58be88a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a60 else (if page<44 then 0x15ba2b7056d8ada15b22b6056b8ad615aa2b5004597c815a02b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e217854f17d4 else 0x163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade)) else (if page<46 then 0x16be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20 else (if page<47 then 0x173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c217cc17062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b60 else 0x2e265ef4bdb0bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f20bdb8bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f)))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then 0x1832306060b8c16182a30506098c12182230404dc0c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb else (if page<50 then 0x18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a else 0x1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a)) else (if page<52 then 0x19b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940019064f8c9e193a5f1464e0c9b else (if page<53 then 0x1a1c3434bd40d0c1a163f0857d8d0a1a120f3868417ab1a0e3418bd90d0511621678be18d041a0634086808d0019fe33f867e8cfc2fd433ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd9 else 0x1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d3208e234c46980d2f1a5c34b46960d2b1a545eec69497e51a50349c39f0d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a5ee068a0d131a2434446880d0f))) else (if page<57 then (if page<55 then 0x1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a else (if page<56 then 0x1b8e37186e28dc41b865ec06e117d71b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a else 0x1c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf0cc437786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc8)) else (if page<58 then 0x1c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dcbdf8e362f8e38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e07 else (if page<59 then 0x1d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee5f0073b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e45 else 0x1d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a5ef07560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b09d23a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e84)))) else (if page<66 then (if page<63 then (if page<61 then 0x1dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887ac0fc31dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec2 else (if page<62 then 0x1e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f00 else 0x1f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f41)) else (if page<64 then 0x1f7c3ef4bf00fbc1f763ee87dc8fb81f6e3ed87da97dd1f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f181aa47c58f8a1f123e207c38f861f0a3e107c18f82 else (if page<65 then 0x1ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc82f8c3f1c7e30fc51f883f047e00fbf else 0x207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e40188029004200640088009000))) else (if page<69 then (if page<67 then 0x20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a130b20a641488289050209e4138826904c209641288249048208e41188229044208641088209040 else (if page<68 then 0x217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f else 0x21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf)) else (if page<70 then 0x227e44f889e913c227644e889c9137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff else (if page<71 then 0x22fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140 else 0x237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187115646188c29184230646088c09180))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then 0x23fa47f08fd91fa23f247e08fb91f623ea47d08f991f210ce47c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf else (if page<74 then 0x247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe else 0x24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984be6926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c2496138892512492490491c92312452488490c92112412f68490091f923e)) else (if page<76 then 0x25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b else (if page<77 then 0x25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb else 0x26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb))) else (if page<81 then (if page<79 then 0x26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c07b04d2c9a5134926904d1c9a3134526884d0c9a11341267e4cf899e933c else (if page<80 then 0x27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c else 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc)) else (if page<82 then 0x287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd else (if page<83 then 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d else 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d)))) else (if page<90 then (if page<87 then (if page<85 then 0x29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd else (if page<86 then 0x2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498bd995252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd else 0x2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f415d953c)) else (if page<88 then 0x2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b else (if page<89 then 0x2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb else 0x2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb))) else (if page<93 then (if page<91 then 0x2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b else (if page<92 then 0x2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b else 0x2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb)) else (if page<94 then 0x2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb else (if page<95 then 0x2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c else 0xbd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 42, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6122) : wantedMask i=outRhs i := by
  by_cases hh48 : i<3072
  · by_cases hh24 : i<1536
    · by_cases hh12 : i<768
      · by_cases hh6 : i<384
        · by_cases hh3 : i<192
          · by_cases hh1 : i<64
            · have h := outPg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases hh2 : i<128
              · have h := outPg64 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := outPg128 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases hh4 : i<256
            · have h := outPg192 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · by_cases hh5 : i<320
              · have h := outPg256 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := outPg320 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
        · by_cases hh9 : i<576
          · by_cases hh7 : i<448
            · have h := outPg384 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · by_cases hh8 : i<512
              · have h := outPg448 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := outPg512 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
          · by_cases hh10 : i<640
            · have h := outPg576 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · by_cases hh11 : i<704
              · have h := outPg640 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := outPg704 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
      · by_cases hh18 : i<1152
        · by_cases hh15 : i<960
          · by_cases hh13 : i<832
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · by_cases hh14 : i<896
              · have h := outPg832 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := outPg896 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
          · by_cases hh16 : i<1024
            · have h := outPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · by_cases hh17 : i<1088
              · have h := outPg1024 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := outPg1088 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
        · by_cases hh21 : i<1344
          · by_cases hh19 : i<1216
            · have h := outPg1152 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · by_cases hh20 : i<1280
              · have h := outPg1216 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := outPg1280 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
          · by_cases hh22 : i<1408
            · have h := outPg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · by_cases hh23 : i<1472
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := outPg1472 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
    · by_cases hh36 : i<2304
      · by_cases hh30 : i<1920
        · by_cases hh27 : i<1728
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
        · by_cases hh33 : i<2112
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
      · by_cases hh42 : i<2688
        · by_cases hh39 : i<2496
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
        · by_cases hh45 : i<2880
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
          · by_cases hh46 : i<2944
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · by_cases hh47 : i<3008
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
  · by_cases hh72 : i<4608
    · by_cases hh60 : i<3840
      · by_cases hh54 : i<3456
        · by_cases hh51 : i<3264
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
        · by_cases hh57 : i<3648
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
      · by_cases hh66 : i<4224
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
        · by_cases hh69 : i<4416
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
    · by_cases hh84 : i<5376
      · by_cases hh78 : i<4992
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
      · by_cases hh90 : i<5760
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
        · by_cases hh93 : i<5952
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
          · by_cases hh94 : i<6016
            · have h := outPg5952 ⟨i-5952,by omega⟩
              rw [show 5952+(i-5952)=i by omega] at h
              exact h
            · by_cases hh95 : i<6080
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6054, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank36467) j)) : ∀ i<6122, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
