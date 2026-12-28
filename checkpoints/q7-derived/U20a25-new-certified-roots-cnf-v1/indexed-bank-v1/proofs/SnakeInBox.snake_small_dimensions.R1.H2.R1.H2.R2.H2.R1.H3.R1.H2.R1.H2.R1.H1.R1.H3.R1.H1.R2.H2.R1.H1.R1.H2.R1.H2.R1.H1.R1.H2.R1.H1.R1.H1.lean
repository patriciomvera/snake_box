import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<96 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1c0201807040302b301c02019061106022eef02bb780840110f1008100a022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0907025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,525) else (if page<2 then (0x8010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010132d658280817081a1736090231b8374009411f2e0702318a018008391f1816070202a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c10e1118070f060201c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d031503050900,521) else (0x33ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040301af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201f008070315050203f131f9041f0e2f4010080201c304190304019d5b30e672020c2f180f0a100b0301ef381801a807211718080433b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b0220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0042510030c060133a155081311033c07022f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c050238010220200202180102300103101008050400,558))) else (if page<4 then (0x36a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a080230a302a3473907091f1138090304862f8602ea211f09272101020d1018130e0101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f091808300c050800,587) else (if page<5 then (0x3860d0102071206071108070b0231a93001873a070106240801018701c92f2fd501fc03091834401f080415230f012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f07012d5a01b52eef02eb1830180f0713370c02319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b09180318090133e9600711070d04072e160a01039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d3712807210504338450204709172807025a30a403d10907020110080536d7070819010e111f080201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120232e002ce01840806140e19080301f82f8602cc023520370702111f08170d0233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac09760302021107032d33fb01b345040401c137071014050600,642) else (0x318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e3721070230a302b33740091f081a1709025a30a402ea40091f08071011093b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706025a32f31b10580807132709023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070231e128120e441c18070204872f8503b318072216070333c6280f0622081107025b30f201fc03090414174c0d022a100d025b019d31d57d0608070a091d0a0301f85b30fa1b10114f070228060a0c0231f320700303049d2eef02f0431828011609080a0231e12820441c11072b0801028f021d11020a0229080101805b150c03091728080130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d08072005021f01402830050332f003a641071424060331b87a064017050301b728081804023485120807110f060201c11e02042e33e776060417060401ef010801bd2001b608120807120e09022ed902a301900817080938080335a3070a05021127070301da071f030403050202021b060401d603050210080719080332fd28580827050433f8300801a7040501c01f0811040302850804032d080724050900,651)))) else (if page<9 then (if page<7 then (0x338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d90328030533d91b0c044c0d026508012d018633c80c044c0809630901018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c0a02019f2f8502cf026227105c08015b018631ad01f0030c090810201f17011807551001018732a701804b0c07020709530a01018732a701804b0c0702070a520a0102ba33bd14532450060133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220070333f20c0702071101024809012d2d2e2d3284141101f807031e17780d022d34b2042054111f070235aa07010502041d070235a60b010705050301e131802d01f00e0a07270a260d0b0802031c100233a34c030c1018060202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070230fe02ce7d07040634cc04080713050331bd0198481f050438380808010e0c0201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07193c050900,647) else (if page<8 then (0x3e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d7502806010504061210060b00,385) else (0x1c038020501e0180703020c060101e001180605050301d7190f030233060201b623182007180602019c2f8502bb01c00f210603049c442eac03912218012f0f050c0b04019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b0201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180810070400,523))) else (if page<10 then (0x5b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f03020c080700,586) else (if page<11 then (0x30010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30081107051c080800,467) else (0x3aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f38018621050536ef1008070811060336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050430bf02b71001a8040501b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0133ef0f071208071917080230a403e102380710060234f20e1118040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a080101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030104822002023808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d031c0207060236cc4d1f0203040d0701083802022020020204a20103620103201808090400,450))))) else (if page<18 then (if page<15 then (if page<13 then (0x3982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c41060401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d010202033030080131f3120e3e3a260601032119040f24060103af300c02220a0600,444) else (if page<14 then (0x423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b41040436da113c0309180c0700,439) else (0x1c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c06084137090601200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120e0900,382))) else (if page<16 then (0x1bd12111f09050601018d33201807050311080030a302da40080199050132af01032eef02ea4003032eef038a20080189050131e601022f31b901800301318208040309040305073f0a022f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a015a01f930fd110707110f0a150a035a01f930fd1807020f0f0a1005140c022eea1b01bb0196193128017709012eef03aa08137605012d03ad31820c0c040305073f0d0c045d0e012eef03aa083e4b05015a01f930fd1807200a15021207030c0702114711012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a203043180202071040201b5442eab02d2070a07090f1918116f0d022eef03aa1b030330a302f32f090c0e6e08100900,611) else (if page<17 then (0x32914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030332a2374003021030020230b801c00197030320200202200103101010030101e230fe02ca0709111f48180702380c0233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a12020408110a00,460) else (0x39901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c01028f432eac03b3370a1f1804080a0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d03032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b4006022020020233986702033010020233ae06126e040333fb0104019d32e0020432ca370920110500,499)))) else (if page<21 then (if page<19 then (0x1804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c3804060e10140700,420) else (if page<20 then (0x3288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b601807803031210160800,422) else (0x2f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050131df403a400602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01a201a93f05130d07032eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b917390503019d2f8601b10a01b60a2010080709016f0d01121b53030101b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030201b52eef02cc020d0f07020305070821081147100232a73831030202ea40092d2b2806012eef029501801e170b1f1604061f0b01019d2f8603a3077019060130fe02ea070218200811160713270c0230a3028b01a8181f200907032f85028b43250b370e083f030608180d0130a303a317086110180700,558))) else (if page<22 then (0x2d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050133d970070f13050220010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a030320010308010334ef0110030230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108023298710b05205717070132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083808190400,452) else (if page<23 then (0x1fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a20200606010180601f060338060230fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d403700760190700,395) else (0x202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e10050131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe0102071823201b0800,473)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x4001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f0303202002020408103f0a070f0208010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c1d0700,483) else (if page<26 then (0x34881b023c5f200a0702018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090132e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c0602019d2e30e30180221e48070335aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f040432ee1031601f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701028b0198283f0703070404080a0132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c1f0a00,551) else (0x432eac03ea03032eef03905a030330a3039a0848040331d9023b03032eef03b302042eac02eb4803040390230204329c0602043288010531db010502043703032eef03bb020432880c2f0303202020030134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800103400818030102eb1f0302050e180307500a0201b5019d1731ba0e2a070307071107570a160f0134b1370203018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f4011072039090132e95f210f52022507025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f05050706020180601f0309053007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac0180470830050232f003a740030421172108010180400b34031e060135ec10102638051c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a2017200800,507))) else (if page<28 then (0x3f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c848020231ba2513070307071877090132b801037131b102032eef03902303032eef02f03f03042eef02f03d0204086f07016a010127041418096706013f0406070711080a65090132b80103432eac03b303032eef039023370402712dfe03bb03032eef03902b0303328a010430a402f03d0204082f070231e40718050c2d060231f0054a0a040301b432ee112f181802080803400315180307264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030101b5432eac6b01e30c280188080231d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030331ba20180703070718080332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204328804084f040230aa019f10340f0611070332b80908460402404002022f8503ea2020210500,427) else (if page<29 then (0x3d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040036de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c03008070302240700,409) else (0x3398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a13070458190801329118680302019d2f86018b01c31c271a60080201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a96043c02270600,414)))) else (if page<33 then (if page<31 then (0x33fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432ca010432914f37030302fa2130030333de4f07090402300808030133ab0801f106081928070230a402a301af0f211906022d34a30711101a070529024f080c0236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b4010532970c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff10020333ad070920040231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c63d43280400,449) else (if page<32 then (0x19d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f07012d35b8020331d9018f020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080133d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a08290400,455) else (0x1f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c040201022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf4020630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5108022c0a00,407))) else (if page<34 then (0x1ff030607110f060201f7080622040302e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b654304052eef01082eac028b018523180504432eac028b01a808100604019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050201b5019d31d930110f2848080334a77c07080702181801070a01018733d0050c0e050c0b06010e22070f3b06301100018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d12070130010202e943308701ff051309019708033e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d592e0a00,524) else (if page<35 then (0xe161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c6010532911837300709060101800103400808030134a220204838050301f9328f030204010e03150908201f0a06311000028e33a11b1008490f09080201f00f03020438060135ae180409030c29070f030e080901370f01019c319001804718050201ff06030731050132e102ca070711090404301f1011300d0130fe02ea0702401f081a2709015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f0907045a318f01e40318090335080802bc318f01e4031809030c29200f0702081020100135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232f31b104011162107025a32f00303110709031d18200f07020817100231ff01f00f031e050333b301f00e01051c07070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e21030332ae5807091817080812073f0b022f8501db3001cf060a2011300900,578) else (0x36d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18040531da350a0e090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae1837030230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f08020390235703024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a33703032f8a02c93014330503019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b81018040332a9180a1504031030020231f201d429020c0c24070234a2093769040334ac3505051748060334a2404821171006010180010340020e310400,450))))) else (if page<42 then (if page<39 then (if page<37 then (0x1941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b3504012ef002ea06030f290739080233c806061b211110362a090133f501fe01050c1016061c280a0101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb203957c0402712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb0403330400,528) else (if page<38 then (0x35ad7e15141605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f60360800,495) else (0x210020201f807050c013006012d35a4060807042f070132f102041e01710829080101b633c60906013069070235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a060202e832932807071a06032d33a901ff0819050334ba40291018050301b4339501401916060434a20f3148040534ed3601060f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e02170a370a00,539))) else (if page<40 then (0x1f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070101f807050c11050233d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301f807140d0f050233d401f8071110010e11080101ff03020c0720060233cd7c07071811080908015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad01810411310501081030370400,522) else (if page<41 then (0x1fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca0202201306015b019d32d20207050403020a180c0c0101eb0201fa020109082b07090133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030102f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b30050133d970070f0905032c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae1065190f20380700,499) else (0x1ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d040032a1019b0408550309033509012f33ff0184067203030e080235af7c06030401fc0303060830060133ac04086503091325080101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606203b0800,507)))) else (if page<45 then (if page<43 then (0x1c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0131c2110130070712070201f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f5108011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e480901061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b34804042ffb01c106083a0e28202109010110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c040301ff030608102006012dfe01b1018237072019091f220a0202d230f6040d0f491f0f13170a01039a0206010508040408040a02056502144005000180010132e15201f807141c12780801172ed9018a01c03f05040831400a0102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe01090810203e0700,573) else (if page<44 then (0x33ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070130fe03da1a030235ad7e07050914060201ff05030911050201a00f02070a050235ad0184010b100716070132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060132f301831020040233d851019304180502019e32a929061f050333cd7c07071805032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050301fd0f3005020218070201c03f030e04032d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e400600,534) else (0x1d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040201e333cf086f040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e17410600,435))) else (if page<46 then (0x33930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c020218010308080202180103080103040404450400,348) else (if page<47 then (0x35b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a05022c33a01c070208300514060808070a090f0220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050200702081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e223f050132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08402130480600,397) else (0x2bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f06013201ae0b070d031009160a02080c0206050203020a0305041e07090806013b100101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187070120490600,485))))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then (0x1e0100f030501e01e020601f00e0105043806020f03060a0e01051a08030e09071101091622080202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d0701339f0a0202120204030507051b220d0231cf01e01e06013806030f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d129087d4c0700,425) else (if page<50 then (0x10021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703101010030104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c020738404e0800,346) else (0x401011e0102180802020602020101f80106111001570700349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920510700,370))) else (if page<52 then (0x180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e0501349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04022eac03902337040334d001045b34ce020433f6010433d47a1807015906002d2ec5018003012d5b34a22068040b12080101f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c01015b30a302cb01021c07020f2908110e0807131001080103021010030135ad7e06010b0d0a07015a019f31d304180702080729081127090e011801021e0208570400,396) else (if page<53 then (0x31e920281001971009201803040e0c020e11090f11180708062b0a0130f61803040504030c290f072a0c010703090804291807021f0302043807030e28090131104401a801020409080709030c20220f021801c818070903050729190a021f0908010e0a181808025b33ca2304120c18070803011e05041a1e010612090233e8071119070315070332ef18070502020f29080401a001901f090f19100f08033199505004018c07180b0620040c01030b0f0302e60406030f2907080a09021f050c010e0a170111070a0202e6010204110709030c0904019e01c902151003050741090332ef1807050202080729180a035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030133cd03110705040818181f10110c0132eb0e3249040301ff0302040810060135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f05b0400,528) else (0x40418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070201c90711070908181808022d34a604180504082709400a0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a090306070a070603201805090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c081806220502018733cc0418060318170b020103380d0102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f31080101a91f060b33112c07011f090b042c122b600800,522)))) else (if page<57 then (if page<55 then (0x35aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b080402020618610400,338) else (if page<56 then (0x2d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f31080230fe02cb031c07042d0808210e0b0134b1094031060806012c31805501f003050720220e08070c01358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010132fa2b4f10040108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a7010431df02284f0f050201e333cf018707016906006f2ee50202592ee30180030101872c33a418071119072207030c09680e0001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a00,426) else (0x2f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e03010408020202060803012d018633a90c100f110f220a0a03040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020333b40c0241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e56a0300,385))) else (if page<58 then (0x2d35ab020101800501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d1035050101e1020104050c0c02023d210b011b6b01e01f0504381313090130fe02cc0204110707020305070928110e021b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af094031050130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e0261730400,461) else (if page<59 then (0x5602eb0e010910080608027901c02e0208071f020101870a0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f050507100106070233cc04180702023b0213090101c0201807040201c0201e030301c038020401e0180603033506030111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020201807b0400,460) else (0x328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090201873198147501a801060c050a24110e130e0202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030a07070208070f021d09040703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f070302ca4603071001030b0803308d02d70a201005050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108060101870800,559))))) else (if page<66 then (if page<63 then (if page<61 then (0x2ca46030711030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010101cf0107019f291108071f060202c9100f11080710070333cc0418090335070f0802018733cc04110707041c11180a0307090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e0100803050401e010090204410101870800,452) else (if page<62 then (0x1c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090102be0117020f050301e010090604031b01830401ca22040807040401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a08172006032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f030431d02817030707170703328801cf11071921060402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04080a01870700,530) else (0x73011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405030a0e020807082107036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f070301b007110720110e0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f0f01870800,441))) else (if page<64 then (0x5501d60110090f060301e01008030401e103180904030507053d0a0102a40b071e12050202aa110601210f30070101cf10190601052b07010f0c0d0b041929070102b6010702af050901211728070101b70a040c040b20070201f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060202bd100206110e0208071906032001c01807051406032d32fb01df0305338701d0020501c31c02050a0e0208071108070331c401b60a1f120504070402a507073a01070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060131f202b10e013003150919090102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f1107170118070101c020020501d7091e010513060102a71806010e050330fe02ce041807040d070331a701e00e020807060301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070707101201870a00,507) else (if page<65 then (0x19801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020131a402a501061110030507420a0110100202180103080802021e01030e010306024003015a33951102023e01870700,525) else (0x2020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6291118071101880c00,500)))) else (if page<69 then (if page<67 then (0x1a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050302d90f1217040330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a0601080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e030140040c01890400,458) else (if page<68 then (0x1e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020002bb30070927018a0600,421) else (0x10100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c0300c03018d0500,385))) else (if page<70 then (0x31d802cb0711071819100f090140010320020e030102c0300c0309070602400103200402021c03080429030c070101b907201906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e0202301002018f0400,416) else (if page<71 then (0x2a81804031130060102a10303152905040402c70904031904061e090102b937040c040301ed1804031904060604140a0102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290070920050101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101001910400,395) else (0x380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002ad0f0409030839070102b0250308043506010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad180403113001940700,424)))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then (0x2ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090110010232813001970a0f0709030c110f100c0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080201970400,415) else (if page<74 then (0x2de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d0708043001990700,361) else (0x1fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e0403112707014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070201e1030d1404030c29080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818019b0300,425))) else (if page<76 then (0x8083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f060318060104111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f05040810019e0700,445) else (if page<77 then (0x2a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3001a10400,368) else (0x191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c03014001021001023008020202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a0901a60800,415)))) else (if page<81 then (if page<79 then (0xe01013c010237199202053919910208360502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e0601319902b3041807042d070134e3010310010302ba010402ab09020308200202021e0202041c020201f8070315040301ff030213182006010c030507150c0318080102ac030504080808181709012e30c1028a02280f11070133b30102400102081001a90300,426) else (if page<80 then (0x4004020202020c0301019d31e0300709050102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070101ff05040118050301f00f090316021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b00900441a940202441a9302020e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041001ad0300,413) else (0x2d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a11070701210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e01b10400,419))) else (if page<82 then (0x1fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032001ba07003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e1107023801f90605020a0e020f1101b80b00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d01b70800,489) else (if page<83 then (0x80103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff030608102001bc0700,410) else (0x2ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c02021801030808020218040401c50400,313))))) else (if page<90 then (if page<87 then (if page<85 then (0x208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af1107011001c90600,338) else (if page<86 then (0x1c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c0102180802020404020131a802a404100305090308010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c030120080801cf0400,315) else (0x3389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022001d70400,366))) else (if page<88 then (0x2060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb0201e40400,307) else (if page<89 then (0x1de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f9040002040401f70400,287) else (0x1bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e102a70200,278)))) else (if page<93 then (if page<91 then (0x34e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c402cd0200,278) else (if page<92 then (0x189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f70200,278) else (0x5f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e03970200,252))) else (if page<94 then (0x4c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016303c10200,216) else (if page<95 then (0x2b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f03e10200,226) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c90200,195)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6122 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6122, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6122,0x6b241fa0f907603841b00d50680334140060,18,0xae9144d28ac56f8a3014cb28fc3578bed15f52ae45e84bbe97ac2ef83588ada156e⟩,
⟨6122,0x6b274df9fece8092c1fa0f907083601aa0d005002600e206a03401680b004901800a0010005,28,0x6d828800168711031604d03b08dae278a54d870d97ea18042e5402a16242cec5fa4bf10d592adc380471c8e472bea3648bed17d2⟩,
⟨6122,0x3593a6fcff67404960fd07c83841b00d5068028013007103501680b004901800a0010005,2,0x5e117ea⟩,
⟨6122,0x6b244960fd07083681b00d0060028013008703881a80ae030,35,0x5fa81588561171e3308be60adb144a5f2c52994760f3e1dc46ac8cbf15ea364873308a51c0238e4afa80680a06592cbf497e2002e5f6872383090b3055b8aaf8cca⟩,
⟨6123,0x6d43647a9d0d403f41f20e807083601aa0d106482a410e071034018009e030,28,0x2630530c9988dae28fc306470d889b1c38224c7490c021a7453c4b5f97e92fc438c8ab9156e19025e88bd197882f585e809ca95b4⟩,
⟨6123,0xda86b274de1a807e83e41d00e106c03541a20a9050021c0e2068030015c060019,19,0x6502b08b8f2fd659d8bf497e2197e005c623953b1aca5dfcbd193952fb456d0ab717d2⟩,
⟨6124,0x7f01fa0f907083701620ad,3,0x51f89df13c2⟩,
⟨3386,0xd64e7441fa0e106d03601a20c0050026c10e07803881a80c005702000c0050019,48,0x238640008ec81d9209c42a0bf61147240a4b1869d10ab1e322e3c5df97eb2a763594941977f2f585e20bbb17a32f405e7ca281395271e4e046fc877115b4434871915721c0238e472395f50034005cab7155f199456d073317da⟩,
⟨6123,0x353b9d012584401c20d106480c0032005,8,0x12830081fc94f123423204be097c3⟩,
⟨6125,0xd64e9bf3a024b07083440e206a02d00c0032005,15,0x150158856117842e3cbf597d22c2e59d8bf497e22fb40c242cc0c81⟩,
⟨3386,0x359224b07e83841b40d8060028013008703881a80ae030,59,0x195496305db180a01e44ac954e2a7608c42a78d6501280ab0036977f2eec0fe437c17a32f3e3c809ca8df90f3e5f2c56d97ed2f8251d8be18d3a19025fa8ada156e2c2e589065f90d224d82bd46c9155f199439984528e011c7257d403405032c965fa4bf100172fb4391c1848598⟩,
⟨6122,0x6eaf53a26612584041f20e106601f40e2030,6,0x624888d1d1e300874915b5⟩,
⟨6126,0x1ac9d37892c1f20e807083681b00d606803241520a004381f40e2030,30,0x8e114bf2a5c5fa88ec904e1fbe5088a0f0ef9272856d4bd197991ab45d48ba9974f2e583c147820f192bea5f88bed0d922ae4557cbe91381⟩,
⟨6127,0x1ac9ce8892c1f80e106d03601a00c0050021c0f0071035015c060019,68,0x21fe445c83d91d817e641388e1975e2eb05bc4b9610a926324c683aa8e1b0e6622a86e60cc51d242224691952e16b230081500b95264e2d8002a0dae1b440ac42b08bc203382e3cbf713811bf25f483b88ada2cec5afc65f90d224d82bd46c915721ccc557c6650e011c7257d4034164b2fd2005c72383090b303a34bf117da⟩,
⟨6128,0xda86c8f53b9fe07a03a01b00d5068032415008703e81c40da028,12,0x2ea64c647ff132b297e1d846d70c02106436dc60d8e1b⟩,
⟨6129,0x69bf3a011808003e41e80e807083701b40d8068032414009804381800ae00a,10,0x511145600da5e8437c177d1a68358800b97c3⟩,
⟨6130,0x6f5f53b9fecd103d01d00e106e03681b00d506803241740a8050026c10e06c0300130060028,26,0x3b0807722320dd05f7951d17fc4b642f8126d1ac24760bbf11c02eb65d54b8717512ea45d40ba797541ffc52fc6010017⟩,
⟨6131,0x7a03a01c20dc06d03601aa0d006783241880ba050026c10e060,11,0x4b649368d6123b05df88e0170e2ea45d40baa0ffe⟩,
⟨6130,0x1b50d64e9bf3fd9d012583841b80da06c03401920a004c021c0fa07102b80c0050019,47,0x5e88a2a94252ea43c141fa8093288404d0a110dae2b7c3a3ca6194bf16b25fcc6238c49111a5fc874915b52fe25890bf497e206121660869126c1b24005ca3b17c12f865fc0bf715132bea5f48ab90e66114a557c66517da⟩,
⟨6128,0xda86b274df9fece8092c1c20da06c03401920a004c021c0fa07102b80c0050019,46,0x80911171e600fd41f886f8080c1d8419500770c565bf404086060b4a5d5060105f01ffc54b895c94d01a2a5fc8bf817ee2a2657d4b1897e92fc41660869126c2ae4399845297da2abe3328069801728ec5f04be197d2⟩,
⟨6130,0x39a0f407083701b40d806a834019e0c405d0280136060,10,0x96c926d1ac24760bbe11c12e1c5d6cbae175f⟩,
⟨6131,0x6f5c0fa07101800b404800c,2,0x1a00832⟩,
⟨6132,0x35939fe0e603e41d20e606e034019a0c40488130058028,9,0x110817e41d84ae793a32fb438e472395f5⟩,
⟨6133,0x1cc07283701a00cd06202b412204c,3,0x2fc89e19108⟩,
⟨2185,0x6b274de24b07083681b00d0060028013008703881a80ae030,73,0x3f6263442a470d88aa1b983a484448d23264e4e043b097f52fe85fccbf9152e010804c45ac8c02188e0a805ca8b9707f22d806e90054018c36b86d102b10ac22f080ce0b8f2fe05f48b3b16bf197e43489360d922ae43998aaf8cca1c0238e4afa80682c965fa400b8e470612166074697e22fb45f04be197cc144a294ca3b17ef1a74140c4528af5⟩,
⟨6128,0xd64e9bb481a3ece803a01b40d806803241700a904c021c0fa07102b810003200a,24,0x209c3f7899289571038153c05c806d2e580fe437c0f04156a3c647f495f52c485fa4bf117da002e5f04be197cb⟩,
⟨6132,0xda86c8f3f80f407403701b40d506682e015208a03e81c40da04c,13,0xbf3222e5d70bab90a9262e532c993881c1b5c20c86db8e1b⟩,
⟨6134,0x3fc1f20f207403841b80d806802e0140060,3,0x3588a2a15b5⟩,
⟨6135,0x3593a6ed2003a01b40d005d02e01520a004d824410e040,5,0x17291de03b1c55a8f10⟩,
⟨6136,0x1bab133092c1f808003f81d00e206e03600f0060011,7,0x118873d08a214c25afcbf48e8d⟩,
⟨3363,0x6d43593a9dcfe09984960fc07c83a01c20dc06d03601aa0d005482800e807101e00c005e011,17,0xc022fe8306cbfc085b1d245fd869195f521a449b06c915721d1a5f88bed1381⟩,
⟨3363,0x36a1ac9d4ee7f334426612583f01f20e807083681b00d606802a414007403880f006002f0100050022005,13,0x32a010230082f8152e2572345469196312fd25f88bed155f⟩,
⟨2185,0x359224b07083681b00d0060028013008703881a80ae030,57,0x231010a11542b08bbf171c348c4ac880f0a9e288050b00b9055801b41fc86f82fee5fc09c08df90f3e5f2c56d8889144a2b5cbe08a5328ec5f0cbf796172c4859d865f8cca24d82bd473308a51c0238e4afa80682c965fa472383090b30034c28180171d1a34e8bf117da⟩,
⟨3363,0x3593a6f03881a80b40500248064014005,8,0xa80ac42b08bc22cec5fa4bf117da⟩,
⟨6127,0x6f5c0fa06c02680c005a005,3,0xd00041812f⟩,
⟨6132,0x6b240fa07103601a80d00500278134060005,8,0x1b4431580d2889b2d7e5fa4bf117da⟩,
⟨6136,0x1b50d9189f84961a8074033015208804381f4076019,14,0x6d70ef801a050882aa8e760b74170451a17e92fc416600698017⟩,
⟨6137,0xf0067033410007f83841b80da06c03541780ba050026c118060,4,0x24da4b848780d65⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6136,0x3593a6f12583841b40d806a834418008703e81e00e206a02d0100060019,52,0x2b7c41ac7ef8fe4209c4c948af885c10065fe0bf797522f4442acb9914501bf64e444468c472a74300870b8f1929e653c48d08b8f1a464e046fc87712fda5f48869126c1c6455c87330e011c7257d4034164b2fd25f8800b97da1c8e0c242cc0c81⟩,
⟨6138,0xdebe8fb3a024b04c02400fa07102800c0032005,15,0x176c1ca0079101e08c405c82ac01120fe437c161706121660be097c3⟩,
⟨1283,0x1ac912583841b40d8060028013008703881a80ae030,60,0x171c2efc601089d1836373044c8dc4288450887478e922b6a3a60a2e0ef02a742ad47b60f10234c46a08d097fa270237e4513079f28ee2950be58adc15b42b6cbfc0c8111123a3469d00680a06592cb5f97e92fc432fc184859815ea55c873308a52fb4557c6650e011c72391cafa8017⟩,
⟨2185,0x24b07e83e41c20d806a83401820a0,14,0x93f97ec25e44bb0bd617432ef85decbc00d5c2adc49b06c91461⟩,
⟨3386,0x6c8c4960e607083701b40d806b03541a00c406082800f0040,25,0x141e25a04b4c9368acd23b047709788e5e23825e84bcc97432e1c5df0bbe977b2f0035889360d922ae452b0a308e66⟩,
⟨6138,0x1b50d91e9bc4960e907083681b00d50680304140078038815c080005,28,0xb00a7c1a78b950312306c601152e1a2a34e8a690dae16c037486d80b8f035e54586f316762d065fa46650e8d11123998bf117d2⟩,
⟨6139,0x6b274de24b07083681b00d0060828010e07803881a80ae030,42,0x62388931c5e2e5496c92e1180449b45e1152e25722e3c6b18d621a724bc4bbf97432e1c5e8c6ad144e28ac5fe8be917e224d82bd46c915721c0238e472395f5002e52b0a3088891ccc5f68aaf8cca⟩,
⟨6140,0x1ac912583a41c20dc06d03601ac0d006082800f0040,16,0x29a434e8adf15d21cbc5e84bbe177d1ac457d46c9155f2958518473317da⟩,
⟨6141,0xdeb81f40e2030016809003a005,3,0x2001a00832⟩,
⟨6142,0x359207d03881a80d004901800bc052005,9,0x73a1b4404e80ce0e472c965fa4bf117da⟩,
⟨6143,0xd64e9b849610007083601a00cc064030415009c04c021c0fa07103501a0060018,33,0xc07188e226c69c085802c436880d28c1b18042e38bff08062ffa04b83cf17ca2f8613fc28e84f80a465afcbf497e22fb416609360e321b24005cbe217c7⟩,
⟨6144,0x3593a6e12584001e80e907083681b00d006603201820b8054028012808703e81c40d405702600c003a019,50,0xa0891b6278034e0563076117bc0f64bfe8b9708aa04c415402a0266c2d806d70da2056215840ce0b8e180459d865f8af51b24380471c95f51bcc5f403d017cc1462294ca3b062b0b4a49b03cf00682c965fa4bf100172fb4391c1848598⟩,
⟨6139,0x359224b07483841b40d8068028013008703881a80ae030,67,0x50448db0ac5158c38bc1ec88aa080c4cd89e00858065436b86d107610eb002040d297ef18366000be60606146217c052994762f861e7803417ff01ae54b895c91df1a2a5ff0a8b13a31bcc58c4b2596bf2fd20c242cc0af52ae4380471c8e472bea005ca5614611d1a2224733155f19945f88bed17c42f8e5fec28188a5⟩,
⟨6139,0x1ac912583841b40d8068028013008703881a80ae030,51,0x4c606d713b314b24f009988a6f159a38bc93e92e124da54b895c94d01a2a358c6b112f12efe5e20ba1970e2f465e88bd0144e28ac5fec74688892db25fa4bf1126c1c642bd46c915722abe33287008e391c8e57d4a5614610a06399845297da⟩,
⟨6143,0x3593a6f12583f41f20e907083601aa0ce06082800e206a02f01680a004c02300c0052005,51,0x49fc41a12f225d80c00bd5973f2cf851f8ab48bd02b8e1ce86e90b5a1b5c368870f85c111263a480c58be7180a0a7c4ac813a05a80bc4b2596762d145fa4bf1126c06121660a30956e291037985c795161c0238e472395f52fb454e862397d2⟩,
⟨6144,0x1ac912583f41f20e907083601aa0c1050026012006a028013c09204601800a0030005,38,0x979173f259a55a44218dd2073a0e606d102240316021014f82ae07f228c8290851f09f05f103ce879c2c2e59d8bf497e224d80c242cc14611bcc4e8c71c8e472bea5f68be18523⟩,
⟨6143,0x6b274de24b07e83e41d20e106c03541a20cd0608280130071035015c060005,28,0x3120a7cbff82d4300032f00c90b5c188e549c8d316762fd25f88be90de61a462e3ca8b0e011c72391cafa97da19020c242cc0cbf⟩,
⟨6144,0x34de14803501a00ae0500248110010005,4,0x16d4015014f8cbf⟩,
⟨6145,0xd6481c40d4068028013c09a0300168090018005,11,0x4b46d10a6c18ac0cf444d882c2d7e5fa4bf117da⟩,
⟨6143,0x3593a6f12583f41f20e907083601aa0d10608280130071035015c060005,53,0x147e2f58386cb9f889b25d821583af875a3002311c8d417cd07f228c8290851f09f05f103ce005f00b00ab816a180003123008bff97c30a46348c5c7951627463798b3b16bf2fd25f88bed0cbf24d80c242cc0e011c72391cafa9461190255b8a4417d2⟩,
⟨6146,0x12583f41f20f207403841b80da06c03581820a0,13,0x127f2fd84bc897617ac2e865e80bcf944e294e49b0a561461⟩,
⟨6147,0x4961fd08003f41e80e106d03601aa0cd06082e81700a0,13,0x127d24da35949790d562efe5d0cb8717af2f6049b06c9156e⟩,
⟨6148,0xd64e9b84960fd07c83841b40d806a83341820a004c02400e206a03400c0052005,33,0x81b016e4f1470d947e30065f3050b0a312f8609f828f84f80a460f6c030812e00d0391cb2597e92fc45f6893603090b3055c8a5614612adc5220be217c7⟩,
⟨6147,0xd64e9b84960fd07c83841b40d806a834419a0c1054028013007103501a0060005,31,0x1d8403d13c504540ab0be6147e07f228c4c0185232f821be052994762f861e78c0211a62c2e5fa4bf117da06121660ab914ac28c23204ab71488⟩,
⟨6148,0xe083f41f20e106e03601820b7,7,0x50a8bd617a12e7e5d00b9f1488⟩,
⟨6148,0xd37092c1fa0f907083601aa0c105b8280130018,20,0x2e2843c0bd8051d222e5fb09680a2f25e44bb0c0214612adc522027c17c70b3049b0be18523⟩,
⟨6148,0xd64e9b84960fd07c83841b00d506883301900c105002600e206a03400c0052005,31,0x600439b8c02188e46a009b8b8e00c201603e182ef0522254cc0217ca2f8613e0291812e00d0391cb2597e92fc45f6893603090b303204be217c7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6149,0x1ac903501a00ae0500248064014005,12,0x1b44062c5b002a303240ac42b096762fd25f88bed0cbf⟩,
⟨6143,0x6b244960fd07083681b00d10608280130071035015c060005,43,0x5748ab48e5e2f425cfc56312ec07b202506010b8e300a148ca3b17c30f3c1e80c0218032ffe54589d18de6300455b8b0b97e92fc40c242cc0af52abe33287008e391c8e57d4a5614611ccc2294bed0c81⟩,
⟨6147,0x1a6f0b801f40e206e0340140092030,3,0x385844d8888⟩,
⟨6148,0x3593a6f12583e41d20e106882600fa0710350168060005,35,0x5fbc3ab8c1b09f030083ce15270274311c3a90c5610b0600cbe185231a462e3c0d7951627463798b2596bf2fd25f88bed126c061216607008e391c8e57d464097d2⟩,
⟨6150,0x3593a6f070834419a07d03881a8060005,16,0x18ac3688c018bc20338311c5c7952729e2391cb5f97e92fc45f6864097d2⟩,
⟨6151,0x3593a6f07083440fa07103500c0052005,20,0x171e53cc09d0c470ea43688bfa089b034a1fbcb2596bf2fd25f88bed0c8118363008c0317d2⟩,
⟨6152,0x6b274df9a4070834413009003e81c40d406802b80c0014005,20,0x7f214840618d23171e53cc6238da22fe80694b3b17e92fc45f6865f8c8118363008c0317d2⟩,
⟨6153,0x6eac4961e00ce06682000fc07083681b00d506603041740a8050026012008c038814009e04d01800a0030005,32,0x1a2a0d3cbfc8e2f00c64f0044602240ec021581cc007b2f9a1d5c1fc8a322f86148427c05232c2e5a0cb5f859824d83648bf78c1b1d1a5fa4be2079c⟩,
⟨6154,0x1b50d9188843c019c0cd04001f80f407083701b40d806a83241740a004d82300e206c03381800a0030,11,0x47708e017f9298638bc6d708991b605afcbf497e2⟩,
⟨6154,0xd64e7444962210f0067033410007e03d01c20dc06d03601aa0c906082e81500a004802300e206a034814009e04d01800a0032005,30,0xbfc8e2f278022303b008562f9a1d5c5190a5207f2024c5aa01341b446028b5f926c1b24380471c8e472bea5fbc60d8e8d2fd25f88bed079c⟩,
⟨6155,0xda86c8c4421c008003f01e80e806603101820b8050027c0e206c0338140080030,15,0x4ecc98b13c026622b349698e2f1b5c22646d816bf2fd25f887191788⟩,
⟨6150,0x6b274de24b07083681b00d10608280130071035015c060005,69,0x5ee01020fe41a7809316a804d06d1180b24da4ae4a680d1530145fb4c048c4729e62e3c5df98082f881e70c038c1b22043008c0310b0155c2b18978977f2e865bc4b8a170e2f425e8cbd0179f289c5158c0217d22d065fa465f83090b3043489360af52ae4557c6650e011c72391cafa94ac28c239984528c811d1a5ffcbf117da⟩,
⟨6152,0x6b274dc27e125826012007d03881a80a004f02600c0052005,29,0xe1a113a226c5f3885612b220183e197c3017209f827c052307b6018409700680fde391cb2596bf2fd25f88bed126c06121660be217c7⟩,
⟨6153,0x1ac9d37092c2000da06c030414009803c01a8050018,15,0x42849c88df90f3c1e84be1851f0a4657d472390d224d83998bed17c7⟩,
⟨6154,0x1bd7d37092c15009804801f40e205002780c0050005,11,0xe603ac008901720fe4be086f814a65f0c3cf1617⟩,
⟨6155,0x359224b08003681b00c105482800f006a,15,0x42c097897a121425d0c6fd93911bf257d472390d224d8518473317da⟩,
⟨6156,0x6b274dc24b067032013009003e81c40d405002600c0052005,24,0x171c5ff8be508062f86311c05c84f80a4660201ed80680fde391cb2597e92fc45f6893603090b305f10be3953a⟩,
⟨6157,0x1ac9d37092c2000da06c03381900c1050026012007d03c01c40d405702800c0050005,14,0xc028bbf171c311c3d0180a3012391cbf497e22fb40c242cc180b⟩,
⟨6156,0x6b244960e106d03601a20cd0608280130071035015c060005,28,0xea4226c6d10c1b04e20694c060061025c1fbcc069527234c53c4b2596bf2fd252b073308a519023a34bff97e22fb45f10be39806⟩,
⟨6152,0xd64e9b84960e1068833819809803e81c40d405702600c0052005,33,0x84068020c814f880616b80b50bff0b8e234260205ef153a2cec320460107ef025c13e0be3926c2fa05f28be1852300d0592cbf497e22fb4391c1848598⟩,
⟨6152,0x6b274dc24b070834419809803e81c40d405702600c0052005,25,0x80601725ff81ed8b8e235053ccc0417ca2f8613e029180680fde391cb2597e92fc45f6893603090b305f10be38c02⟩,
⟨6154,0x6f5f4dc24b07083441980c905402600fa07102600c0050005,7,0x2f78c0514f323423204be807a0⟩,
⟨6152,0x6b244960e106d03601a20c105002600e206a02b8130060005,23,0x60145df8b8e30141e80c0498081804391cbf483090b30320474697ff2fc46018c0594ac1ccc5f68452980c⟩,
⟨6154,0xd64e9b849609803e81c40d405002680c0052005,22,0x40317c310b0368827c05231136069403407ef1c8e592cb5f926c06121660be397ef18365fa4bf117da⟩,
⟨1283,0xd64892c1c20da06c028013008703881a80ae030,44,0x188e2e38bfa18051bcc5158bd091a823422b181fc83d92f820250a3b17c30f3c1e80c04980a18366020c0598061d1a5ffc64097fb28c252b028196172fd25f88184859815ea55c873308a52fb4557c6650017⟩,
⟨6139,0x359210007c83601aa0d00668324170087,9,0x17522f443ff8a2b14bf2a265f68afa9572⟩,
⟨6143,0x1bd7d37e5d80e206a034015c0920300100044010005,7,0x210c00023108aa585cb3b0465⟩,
⟨6152,0xd64e9bf37424b07083681b00d0066826010e071035015c060029,41,0x46228d02268bd28e922e9e56d4ada0e981ffc5feca5f9513171e5ffc4ac87c314440168058051f0a420f1803407ef2bea391cb2597e92fc40c242cc155f1994399845297da002e1bf428197c4⟩,
⟨6154,0x359210007c83701b00d50680334192087,10,0x8e0175023b63ff8bfd94bf2a265f68afa9572⟩,
⟨6156,0xd64e7f81fa0f907083681ac0ba050826c122028,5,0x138f2e1c1e748bc1186⟩,
⟨6157,0x6d4364622907e83d01d00cd054812408a005,6,0x98c13272a6c36b80c58b59⟩,
⟨6156,0x6b274de24b07e83841b40d8068030014209804381e00e206a02b8144098028,58,0x1500bc2301a5e886fd8df90f3a5f0cbe083f930185f3051285c125082f9c5cf04ed12b208fc51100f00562158417280d318920f185cb8455171e6028ada16242cec5fa4bf10cbf06121660869126c2ae43998bed0e011c72391cafa80170dfa2b6457a952e18045f48aaf8cca⟩,
⟨6158,0x353a24b07f03d01e40e106f03701b00d506803241880c0050826010e0710288100050018,8,0x186a1dc422e17c3078c148c7190ad9⟩,
⟨6159,0xd64ea744960f907a03841b80d8068030014209803e81c40ae0510260124050005,42,0x4aa079f287a4e8cbd094542efa35acaa195b51d24289473d05c125082f9c5cf0959144403c01728c4718920f185cb84551c72391cafa96242fd25f88bed0cbf06121660869126c1b241bf456c8af5⟩,
⟨6160,0x33a024b0fd04601c20a104c01fc0fa07102b8144032005,12,0x12b211881fc854f1d1c5f04037118628ec5f0c1848598⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨6156,0x3593a6f12583841b40d8068030014209804381e00e206a02b8144098028,45,0x141e1fbe3be48270f190ee26040a2a91d923b65e8c8e017a52f325cb0c070e922ea65d40ba79754261056d47ff180a297e544c5c7980f1d1a6030afa96242fd25f8857a95721ccc5f6800b952e18045f48aaf8cca⟩,
⟨6158,0x3593a6fcdd092c1c20a104c01c40d40570280124060005,14,0xbff82ae0a420f186918bc22fd25f88bed0cbf0612166037e97c4⟩,
⟨6161,0xd64ea744960fe07a03841bc0dc06c03541a00c9062030014209804381f40e205002000c0050018,21,0x398186a200c3b8808901725f0c27c03c60a4657d4b0b97e92fc45f682cc126c1c64005c37e8ad9⟩,
⟨6162,0x33a011007082841380500180064014005,9,0x22a055801e41fc85f02f824618be186fd⟩,
⟨6152,0x6b274de24b07083681b00d0060026010e071035015c098030,49,0xc58114430d470b8771302460448ec11db23803a487469750261056d4ada0e981ffc6028a5f9513171e6038c0618082a5c3008b0b96bf2fd25f8818485981c6455c873308a52fb4557c6650e011c72391cafa80170a062b6457a97d2⟩,
⟨6163,0xd64e6e84960e105082600e206a02680c0052005,15,0x8a802d045a00f60f180340e472c2e592cbf497e22fb40c242cc06fd⟩,
⟨6160,0xd64ea744960f907083601aa0d006683241800a104c021c0e20570288138050019,24,0x30201dc4bd28c351d243a34ba793082b6a56d07ff180a297e54b8b1217e92fc438c857a9572002e544cbed15f5⟩,
⟨6164,0xce80384142010,4,0x7f25f048c317c3⟩,
⟨6160,0x1ac9d37892c1f20e106d03601a00c0050826010e07102b814409a028,39,0x5750a0f14d51df24c20ada951928aa4df4bb017552f385e88ba797521e0a418078c93810ee26050c0810012a26311c62483c6171e301c22d0b952fb457d4ab9155f19942b6457a97d2⟩,
⟨3125,0xd64ea744960f907083601aa0d006683241800a104c021c0e20500268100060028,27,0x60488ec07713022470061a8e8d2ea0223498415b52b683ff8c0514bf2a5c585cbf497e2061216607191572002e544cbed15f5⟩,
⟨6161,0x1ac9d37892c1f20e106d03601a00cc064830014209804381c40a004d02000c0050018,32,0x261044e49be95192f465d80baa97532e9e40047828c4718923c649c083b601c01dc404497c3078c148cb0b97e92fc4005c37e8ad92fa4544cbed15f5⟩,
⟨6165,0x3757a9d12584041f20e10660300142098038815c0a004d02000c0032005,25,0x5c0100632f0037085b135203c42a788a212b25fbc60d97ea1d243a34ada95b41d305890b5f96e02fd20c242cc06fd⟩,
⟨6166,0x6b274de10006d03601a00c9054821c0f006a,10,0xba917a21e0a37ec78c93812a263998bed15f5⟩,
⟨3125,0x3593a6f12583841b40d8068030013008703881a80ae030,25,0x181401281dc4c0b1815302230d45c7980e3020604cc0416172fd25f88aaf8cca1ccc2294bed00170a062b6457a97d2⟩,
⟨224,0x37ae24b0708300142098038814009e04d02000c0030005,3,0x5f0c0700523⟩,
⟨224,0x1ac9d37892c1c20da06c030013008703881a80ae030,56,0x276051f89939331209c42a0bf612832f585e20bd0179f215651406fd93911e324e0474687712ff05fb40701813188e3008a7994f12a262e3cc0713002604320461a97d22fd25f8865f90d224d838c8ab90e66114a5f68aaf8cca1c0238e472395f5002e140c56c8af5⟩,
⟨3125,0x1ac9d37690347d9d007c83a01c20da06c034019a0c905c02a4130087038815c08000a,11,0x56d0746980a2fe05f88bed05232f8654b8aaf8cca⟩,
⟨6125,0x375610107d83e41c207b,5,0xe7a1d243a34ada95b4⟩,
⟨3125,0x6b274dc24b0fe07e83c010007d83e41d00e106d03601a00cd0600284130087038815c09c048,43,0x207005b93c51c3651f8957946822ae550c93d8d6b188e2e3861a952e24d83648aaf8cca15b85f2cc0a0a2614a851dc56d8a16144401b800b83090b305890bf497e22e404e44bed0ab1230c2b6857a95f5⟩,
⟨3125,0x1ac9d37092c1c20da06c03401800a104c021c0f0071035015c0a204c,47,0x3c0878c8b8e17bc300861a977f2ea45eb0bd297a32f445e80bcf8dfb2fda1184231045c08aa3998c0a0a222fa0289852a147715b637e455891862bea391c4ac854f00dc005c18485982c485fa4bf117da0a465f0c56d0af5⟩,
⟨6128,0x347d9d012584401c20a102800c0032005,16,0x728203c2ed807a0c2a08c404498120dfa4618be097c3055860501848598⟩,
⟨3125,0xd64e9b84960e106d03601800a104c021c0f0071035015c0a204c,2,0x6408c35⟩,
⟨224,0xd64892c1c20da06c030013008703881a80ae030,17,0xc3508b45fc029198142f862b6856d80e02c2e5fa4bf117da15ea229400b8503⟩,
⟨3125,0xd64892c1f20e106d03601820a104c01c40d405a0288124060005,30,0x93f12842e1c2e789bd89590f382548078006825fa14701fc84552bea391cb12164b2fd25f88bed03090b30434893606fd29584b2c9539182⟩,
⟨3125,0x1ac9d37892c1c20da06c026010e071035015c0a2030,26,0x559127e2e865cc8b87144e302c544c5c78c35190257d465f8cca24d838c857a801729584608281946101c0399845297da⟩,
⟨6128,0x6b274de24b04f027013009003881a80ae05002480c0040005,12,0x55c5ffc1fc851c1a462f08bf497e22fb432fc1848598⟩,
⟨3125,0xd64e9bc4960e106d036013008703881a80ae030,50,0x7fe13d32b7c508c77c142229e64c04a7c181625084a089ee978d1e322ac893f179f2e865cc8b87145028ac5138a898b8f2fe030d49360e3215ea55c8aaf8cca1c0238e472395f5002e1bf4a5612cb254e4608281946101c0399845297da⟩,
⟨224,0x6b244960e106d036013008703881a80ae030,54,0x78a09131df24a0094109391fbc49f84a9979f2e1c5ce0a28054f1bf64e446fc824b0f3c0ab003403f901ae147497e97c4149c5f1c61a97c928c24bf88c112a7259652b007006fd0a06005cb12164b2fd25f8893603090b30399845297da1c0238e472395f5⟩,
⟨1283,0xd64e6e84960fa07b83a01b00d506482a4130086038815c0a2014,23,0x25642a7846204960fe037b907c05b641bcb1217e92fc45f68ba78eb42f841484be217c01d4843489360c81⟩,
⟨3125,0x3593a6f12583841b40d806002600e206a02b8144060005,50,0x120054f09ac25645cf056105622e3c28194682b6a4e509c793911bf21dc406980682bea391cb12164b2fd25f8865f83090b3055c873308a52fb4557c6650ea32f3e3ad0bd38ea02f865f0456c05212f882b6457a97c01d480380869126c⟩,
⟨6136,0xd64e9bc49607103500c0052019,4,0x5cc1fbc1848598⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1283,0xd64ea7737424b07d03dc1e80e807083601aa0c9054826010c08003e81c40ae051,24,0x18041168a5f83f8237e298c83e04a8094c128c83785032db25fa4bf117da1d484348ba78eb424d85f08be20c81⟩,
⟨3125,0x3593a6f12583841b40d80600280130071035015c0a2030,58,0x6b08d1d2a5c134060102120ac22e545c7850303fe000061a8c812fd232fc18485981b245decbe90e981d1a5f8872b13942ae4557cbcf8eb428d056d49c88df92bea391cbd38ea015b04e3c3b897f80a425f1056c8af52f865f04be00ea41d460380869126c1ccc2294bed0cca⟩,
⟨6152,0x6f5f2ee24b06001f40e2040008803c01a005,11,0xe502cf080300f202e42cc126c2f865f045290ad9⟩,
⟨6152,0x1bd7ca4892c1920c0054826011207d0388140080030,24,0x6b2200c2cf01f203e20000c04022a04660fe037b907c05b6585c93603090b305f0cbe08a522f805f08be20ad9⟩,
⟨3125,0x1ac9d37892c1c20da06c030014009803881a80ae030,47,0x22346238c0229e653c48379808171e2efc44a8c351d1a3a609ca138f272237e43b897f80a425f1056c95f51c8e5fa4bf10af51b2455c873308a52fb4557c6650ea32e9e5decbcf8eb42f865f04be00ea401c0434893617d2⟩,
⟨6158,0x353a10007903841b40d805d028013608603881800a2049,8,0x180435405ca8c811d465c2c75010d2⟩,
⟨6161,0x6b274de24b0f006681f20e106d03601ac0d006082e814007103501a00a0030,14,0x970926d1c5e4ae444a8d631ac42224bf117da24d83648aaf94ac⟩,
⟨6163,0x12584a00d006702480c0052007,5,0x2710e40083014782d4⟩,
⟨3125,0xd64e9bc4960e106d036014009803881a80ae030,54,0x154056105621484be2079c30260000c031811301c2d806e20b8f2ba454586f312f1289a5138c059461295830d4be9164b2cec5fa4bf10cbf061216606c9155f1994399845297da1c0238e472395f51d465cf8bbd979f1d685c2c75017c01d480380869126c⟩,
⟨3125,0x6b244960e106d036014009803881a80ae030,45,0x28f1b88151c15795d21bcc1e84a26944e158c1484a3094ac28ea5f1056d97c7186a592cbf497e20612166057a955f1994399845297da1c0238e472395f51d783a80751979f1d685f0cbe097c01d480380869126c⟩,
⟨1283,0xd64e9bf37424b07d03dc1e80e807083601aa0a904c021810007d038815c0a2011,4,0x171e115428197d2⟩,
⟨1283,0x6b244960e106d036018009803881a80ae030,52,0x20de60205c78bbf1134140ca340e921d1a4c08ada8e9827284e3c9c88df90ee25fe01fc05212f844614be20ad815b62b64afa8e472fd25f8857a95721ccc2294bed155f19943af0751974f2f3e3ad0bd38ea02f865f04be00ea401c043489360c35⟩,
⟨224,0x359224b07083681b009803881a80ae030,23,0x2ac86fd927e28c24608a560503186a5c2cbcf973e2e5a3a8075a00e02bea43489360e3215ea399845297da⟩,
⟨1283,0x1ac9d37e9033a024b08083e41c20da06c0340140071035815c060019,34,0x2ed85a70a66092c2a382af0efe5fb86f30b8f1d1a22a8681888b2b683a60b1216bf2fd25f88bed0cca061216607010e031d48034c00c17c02f825f0c869126c⟩,
⟨3125,0x3593a6fce804001f20e106d036014009804381c40d6069030015c0a200a,16,0x1a2a340cbf88cc2171e31f05ce0de62c485fa4bf117da2ae4557c6650c81⟩,
⟨1283,0xd64892c1c20da06c0300140098038815c0a2030,49,0xb9518042e3ca970d391ac45dfcbd194561ab44e8c9c0877f00ce30d42818c811c72391cafa964b2fd25f8818485981b2455c873308a52fb4557c66517d215b638442918a2528ec291c75200182f805f04be18aa215ea0380869126c⟩,
⟨3125,0xd4e85301c20dd06a81ac0a0005,4,0x18040688a970d15⟩,
⟨3266,0x1bd7d37e74049610007c83d01d00e106e03681b00c905002600ae030,16,0x2fe25facb0b9624061216606c917d20a463a9000c17c02f825f0c869126c⟩,
⟨1283,0x6b244960e106d03601800a004c01c40ae030,51,0x2d685ae0c472a7634746b28d622efe5e8c9be93810efe1f645c78cc2186a379874c089b1142140cb41968a2d7e5fa4bf10d922ae4399845297da2abe33287010e0317b45f4856d8e11144a51d852380182f805f04be18aa215ea0380869126c⟩,
⟨1283,0x359224b07083681b00c004c01c40ae030,33,0x3961892176c5f3861501120250c09046112b2153cc0a006e0dfa140c00c17c00a465f04be18aa22c2e5890bf497e22fb40c242cc10d224d82bd470280e0⟩,
⟨3266,0xd6484001f20e106c03541a00c905c028010e060,9,0x177f1a725e8c6ad14562a265f68afa9572⟩,
⟨2185,0xd64ea744960e106d03601ac0c105001e00e206b0288124080030,18,0xbfb17fc2a5c30087178b95111657d4b5f97e92fc43648a30888919023998bed155f⟩,
⟨2185,0x6b274de24b07083681b00d606082800f00710358144080030,17,0xea3289c3308a898b8f11123204afa90d224d83648aaf94ac28c23998bed17d2⟩,
⟨2185,0x3593a6f12583841b40d806b030414007803881ac080030,46,0x88110f01aac4ab893692e11c5e60086b28c35158c2ab8bbf801725e25e84bd1979f1d465d0cb7897142e1c5158a270de61136228444497d22bea5a0cb5f97e92fc443489360d922ae4557c7010e032958518473317da⟩,
⟨3418,0xd64e9b81f20e903580c003200a,13,0x78000ce4e8c6f30e391c8e57d4b2597e92fc45f6800b8e07⟩,
⟨6123,0x359224b07083681b00a004c01c40ae030,35,0x151c03687810df02b1855717a12f3e51586ad0523002e51d8be18e071c202224b1217e92fc40c242cc10d224d82bd4ab9155f19940380a5614610a06399845297da⟩,
⟨224,0x1ac912583841b40d804c01c40ae030,50,0x1cb0c490bb42f9c93f007900f65c38115008927224e8c230876912b2151c2a7824b01a60ab000c03f92f804bf88c112fd0a0c1bf4bf594ac0a06383c7028a4701c039984528e391c8e57d4b0b96242fd25f88bed03090b3043489360af5⟩,
⟨406,0x1ac912582000f2071035015c092005,5,0xe8d032a0658bf117da⟩,
⟨1283,0xd6483a41920a9,5,0x15be27104e24bed15f5⟩,
⟨2213,0x3593a6f12583841b40d8060028013008003c81c40d4057,29,0xfef0a063b1c8d08b8f032c14641fc877100303a9021f87b52f805f0c27c05210a3e148c2b6859821a449b071908f601c05f1056c8af5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨4093,0x6d436479d112583841b00d506483101800a8050026010e08103c81c4080031,26,0x7fe8dae1ac436ec8d0847207f2034c52904f80f9a04b83da84480ee25fa42cc126c1b242b6474c156e1d1a38a8bf10017⟩,
⟨6123,0xda86b2758fa9d12583e01d20e106c03541920c0050026010e08103881a0080031,33,0x106320065d44ae7977d1abc35888d083f507f25f0406417c31ffa140c0d80e392c485fa4869126c1b243a60ab70e8d1c5438d4bf095f51c8e5f88bed0017⟩,
⟨6123,0x1ac9d37892c1f00e907083601aa0c0050026010e08103881a80ae031,26,0x5b00192033a2eb45c797eb002e59d8bf497e2197e2bd47008e391bb438d4bf097da1c8e38c8afa97d22fa85f4446f08e5⟩,
⟨6123,0x3593a6f12583e01d20e106d03601800a004c01c40d4057,54,0xa6913b0290247108d312a4255e47601fc126d087e5f0c9708a522f824a0c6b28d622f805c2cbd597872ef65c3c7518ea41d403ad0bf590d224d838c86c900e02f845f1056c8af51d303a4871595732adc3a3471508a51c6a5f84afa8e472fc45f68aaf8cca⟩,
⟨6126,0xda86c8f4de10007f83f41d00e106d03601aa0c906202e81600a9050026c10e060,18,0x93692e123b03594b8491c42f005c9c8558ef126ec50886b38d2d1e324348ab9956e⟩,
⟨4093,0xda86b274de24b07c03a01c20da06c03541920c0050026010e08103881a0080031,31,0xfe4be080c82f863ff4bf708d81a6806c05e716242fd249b06c908f62fa45f50be88e981d2438acab70e8d1c5438d4bf095f51c8e5f88bed0017⟩,
⟨4093,0x3593a6f12583e01c20da06c030014009804381c40d4057,28,0x16c006480ce8bad171e3ff400b96762fd25f8865f8af52abe33287008e391bb438c846f08e5114a38d4bf097da2bea391c07017eb⟩,
⟨2213,0x1ac9d37892c1f00e106d03601800a004c01c40d4057,54,0xa6993b0290247108d312a4255e47601fc126d087e5f0c9708a522f824a0c6b28d622f805c2cbd597872ef65c3c7518ea41d403ad07fe956e2ae63a347490e2a1c563a6045297e221a449b07190d922abe332807017c22f882b6457a8e352fc25f68afa8e47⟩,
⟨4093,0x1a3e08003841b80da06c03401600a004d8244110060,4,0x2f003b246b10ebc⟩,
⟨111,0xd64892c1f00e106d03601800a004c01c40d4057,68,0xbb616c42d384d0069e2d980318dbf0480281026b00f1135025647160c02188e54e88d311a81ffa2e38ab70cc6300a3a347490f1011ca23787150e2b1d300db003780d30ada15b02aa00170a0e23bc75e0ada15b623b04528dda1c6a57d472397e12c485a0cb6617e92fc45f6893603090b3038c857a8d922abe332847b00e0⟩,
⟨2213,0x5f810007f03b01b807601b,3,0x2a1c2e085bc⟩,
⟨3270,0x67441800a80388100074031,2,0x3da8771⟩,
⟨4093,0x6b274de24b08083a41c20da06c030014009804381c40d4057,76,0x27be310478b8f1c1d9c5d8085c971a2dfa5decbc00d6125b218ac2d285f0220c2fc8bfa97f21e6854b86238c0207f22e5c5ca8c810892348c51285232f8251d8be18cc6114a5348ae78dae1b9833146e90db0171e06bca8b13a32dc05fa465f83090b3043489360af51b2423d80700e011c72391cafa95722abe3328be900171d303a34ada0e922b6a01bcbf117da⟩,
⟨6123,0xd64e9bf3a224b07083681b00c0054028013008703e81c40d4057,28,0x21836885c780d00a8e034c1f88a520b74170427c0a3414a01fbc66304480ee25fa4bf117da0b3049b047b00e015b22bd40378017⟩,
⟨3540,0xda86b274df9fd12583f81f20e807083681b00c906002a410e08003e81c40ae031,51,0x21088998f3b108c2894a9c906b12de16fca2109e113b65104a11095918a2511cbc917542e525c9c7478c472a74238846c10ab1fd83c64a7894f31ba83fb85e715f52dc05fa42cc10d224d838c857a88f62ae4557c66517d21d245f88bed1381⟩,
⟨3540,0x6b274df9d112584041c20da06c030014009804381c40d4057,65,0xb9e12b25fb43a68d16150034746b0952e18042e54640941e18ce4e5041917a42f3c5e0040190a3114a1ccc42413271b9833145b00dd21b5c36880ce0bc2171e3750bf597c92d7e5b80bf4859821a449b057a8d9211ec03807008e391c8e57d4ab9155f19945f4800b8e981d1a56d074915b500de5f88bed0ffd⟩,
⟨6123,0x1ac9d37892c2020f907081c40d405702480a4032005,20,0x173c5fb44ac810c0298151cb2597e91784348c1848598197e36880ce0e471d1a56d0bf117da⟩,
⟨6126,0x23107083701b40d8068033c19a0ba05802bc14009b048821c0c004e,17,0x176018825dec9ef8d6122584b6493691061e383c5079510242e1c5c68b7e8f34⟩,
⟨6123,0x6b274dfa40cbb092c2020f907083681b00ba054028010e071035015c062019,50,0x27184d0173c3474a340d612f545e00bf708420f3e5faca9707331090311c6010cc516c02e5c5ca88dd190236882b08d2303382f085c783f907e2112472397e9197e49b018485981b24557c66508f62fa4005c74695b41d2456d4bf117da⟩,
⟨6129,0x3593a6fce8092c1f20e807083681b00c905802a414009804381fc0fa057,26,0x2a7824b12b20ab037c0e8f2a740fc878f94f129e63fb8b1217e92fc45f68184859821a449b0a3b17c101a6148cbe18017⟩,
⟨3540,0x3593a6f12584041c20da06c030014009804381c40d4057,42,0x76397291e203f581fc932708aa32046d70d2303382e3cbf893812fd6289429197c114a651d8be18dd41ffa3a4874695b52b685f88bed0cbf24d80c242cc0af511ec03807008e391c8e57d40378017⟩,
⟨268,0x6b274df9d112583841b40d806002a014009804381c40d4057,43,0x72c26b1642048058f0086056107902e3c024024b07e2151c15780d314a416cc2e084f80b5429403d407ef198c11203b896242c965fa4bf117da197e49b018485981b2423d80700ad915ea01bc00d0017⟩,
⟨3417,0xd64e9bc2000f907083681b00b0054828011408703881a80c0057,31,0x32046ac956e30003a340c5819c178436b816d8b8f264e3bc485590a328a04e449c08df92cec5fa4bf117da2abe33287008e391c8e57d47368017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨268,0x1ac9d37892c1c20da06c030014009804381c40d4057,41,0x110827503ca8bf716fd2f003508a970c4718042e5c5ca8c811a462e3c1f883f90892289429197c114a651d8be1810c1ab2375000b8cbf06121660869126c15ea3648aaf8cca11ec038003797d2⟩,
⟨3417,0xd64e9bc49621c07d03e41b00b005481f40e206a02d0124032005,14,0x4ee142212b236b85cf019c1a465f6818485981c0238e472395f5⟩,
⟨268,0xd64e9bc4960e106d03601800a004c01c40d4057,71,0x54b86b08c021a3a32045a004d005500a800ff8212000035642b08bc2171e41f016d905d1cac51a074695b527284e3c9c88df907f0331821f97c314a41484a3a97c12f805e9cbcd179f2ef65c9c7518ea41d403a7c75a010c2fa457d472396762fd25f88bed0cbf06121660869126c1b2423d807017c22f882b6457a8e6d2ae401bcaaf8cca⟩,
⟨111,0x6b244960e106d03601800a004c01c40d4057,68,0x6f4193429986310c5621147980f32076c0760a6b944213b613584ea142212b20fc074914682b6a5bf0bd2974a28b85cacb9391a81de05fdc7b60f1f1e403c401fc801a2f82005cbe194771d78141c9c08df908962b7056d0adb11d80430ab90e6d00de58e0bf497e22fb443489360af52abe332847b00e01c0238e472395f5⟩,
⟨268,0x19ba12583841800a104c01c4062018,7,0x10fcbe184f8078c148c2cc126c⟩,
⟨433,0x3593a6f12583841b00d506002840f2071035015c062019,51,0x1d5485307332ea836fc8330a041ace13c0276895908ce140c0d880f301a61dc4c0a000b1d1a3a4816582ac05b62e3c47288e61c5438ac10d82e50ada15b02aa0dda2bea5890b6617e92fc45f68184859821a449b07190d9211ec2b6457a86fd⟩,
⟨3417,0x19d112583841800a805081c4080031,6,0x1fc8a4c14a411206630ad9⟩,
⟨3540,0x3593a6f12583841b40d8068030015209804381c40d4057,24,0x301860406918b8f1fdc005c65f83090b3023d873307fe1bf206c40860ad915ea01bc070155f199457d4bed0e47⟩,
⟨3872,0x19d1cdd65244960e106002840e2031,7,0xfe021f918514a45f00be117c4⟩,
⟨3872,0xd64e9bf3a224b07083681b00c004c01c40d4057,33,0x10ab171e4e4469193021902375000c0ea41e404e046fc8d59197e0c242cc10d224d823d87008e391c8e57d473301b102182b6457a806f01c0557c66517da⟩,
⟨433,0x6b274de24b07083681b00c004c01c40d4057,40,0x1fd851405c793021a4637509c08df900303a9022497c0088c2894be0981414a651d8be18f201ccc06c4bed0cbf06121660869126c2abe332847b0e011c72391cafa810c00de2b6457a80e0⟩,
⟨111,0x359224b07083681b00c004c01c40d4057,7,0x60502258ada036201bc57a80e0⟩,
⟨139,0x6f5f4df9d012583841aa09803c81c40d605802b80c4052010,55,0x40047a5808b03442e3c0dc8b3e0324583cb3388de2c8659002d38ccd039a176c27804ed09ac13bc012004804a8090007602af025c1eecb2596762d065b3065083090b3023d842d0db617b451d8752001a01a60060be010d224d80db02aa05232c480fe4be097c3⟩,
⟨433,0x35920e106c03241600a90500244114087,2,0x78f8503⟩,
⟨3540,0x6b274dfa40ce8092c1f00e106c035414009803881ac0ae031,37,0x19211bc13b408580da178a2e3c0d8877f01160fe42aa00c80ace38d4afa8e472fc25890b3b17e92fc45f6865f8ca111ec5f50be80e120a463a9000c17c02f825f0c869126c⟩,
⟨3872,0x1ac9d37e9032ec24b07c83841b40d805d02a0140071035815c062019,34,0x6248be7172e064402884ed09c603682b08273171e151c157812e0f760fc43bf84492c48592cb3b17e92fc45f6865f83090b3023d87028ea400305f00869126c⟩,
⟨1009,0x6b274df9d012583e41c20da06c03241600a905002600f4057,29,0x5552a7401b4a7894f3080c3fa478f83f12c485fa4bf103090b3051d82918ea400305f00be097c321a449b09c093a31c72391cafa97da⟩,
⟨4093,0xd64ea741f20e106d02e81600a9050026c122087037015c094049,24,0x16b42d706288c471d24320476715b51d8e5bf0a2e17292e563bc0788168a2fd25f889c093a31c72391cafa97da⟩,
⟨1009,0x359224b07083681b00c005002600e2057,68,0x1d245fd868b152711c654e80288be7180430d427804ef12b2023422302e4047e03c01fc86f81ffa15841588b8f07e24e8c9c08f201ba838e472395f52c4859d8b4196e02fd25f88bed0cbf061216606c9155f199423d80700e031c0a2f68be90adb1c222894a3b0a471d48034c00c17c02f82434893605232f862a880378af5⟩,
⟨3540,0x6b241f20e106d03601920b805802a4142087,10,0xa2e13021de03fa478c93a31c72391cafa97da⟩,
⟨111,0x1ac912583841b40d806002600e2057,80,0x1ad6515074915b425b2549c68b0a610c5654e847184d309e013bc5f38c0200a208fc0468561171e37504ac93a3186a153c5110a200e40285822482ac0190111803718140dfa0fc406980181d485f0051285232f825f50be914762f865f4056d8aa21c2438147018e021c22291c0378e391c8e57d4b1216762d065b80bf497e22fb432fc184859821a449b057a8d922abe332847b00e0⟩,
⟨1009,0x1b00d006783241880b00500244110087,5,0x17512df4418c7af9001⟩,
⟨3872,0xdd584041c20c103881a009e04d,11,0x319c62c0c1b1d243a34a5714ad1d305afcbf48c07⟩,
⟨4093,0x5f80fe079038815c09e03e,5,0xa8018b031447158cc9⟩,
⟨1288,0x1babd37e90b3a39ba12583841b40d806a83401920c105f82a014009804381e40e206802b813c080018,14,0x4fa0e501c54288474694300a103a487fe8a962d985b80bf48e32⟩,
⟨3872,0x36a1ac913f092c2020e106081c40d004f,12,0x1cf430105f38e9212b23a3479014ae13c652b4bf117da⟩,
⟨1288,0x1babd37e7444960e106d03601aa0d0064830417e0a8050026010e07903881a00ae04f02000e8062018,5,0x508146422e046c0bce⟩,
⟨1288,0x36a1b23d37e7444fc24b08003841b40d806a83241820a8050026012208703c81c40d00570278100062018,30,0x69a14e81b883d2ca9707c11cec25483ce05ba0b8213e028416580b3049b046c0bce23425088a180e921ffa2a58b7017e92fc42a786c908f6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1009,0x3593a6fce8e5d84960e106d03601920a8050026010e07903881a80ae010,48,0x2b9e400c69a0d5e1e9654b87468e2c1c5415b4284142228603a487fe8a96153c3c80623953a07e246841fa83f92dc05fa4bf110d224d82bd46c908f600de06c06ed0e322fa4005c7008e391c8e57d4aaf8cca2fb423605e700e0⟩,
⟨1288,0x6b272ee10107803841820a804c01e40d4057,16,0xf9a1e704fa17c41ca01484746856d295a3a60b6617e92fc45f686ed15f5⟩,
⟨4093,0x65dc4960a804c01c4062018,8,0x9e816cc2d508b82f8814842cc126c⟩,
⟨6123,0x4961e107e83841b00d506203041600a0,8,0x23b64bb08e097432efa5e00ab9956e⟩,
⟨6126,0x6b2758fa9dcbb892c1f00e106c03541920c406082a014009803881a80ae031,38,0x5b30dbf09a0281026b09a812b2311c6b3953b1a3a35886b297eb2adc3a347490e2a1c5615b42aa05671ffa1420b6617e92fc432fc6508d9211ec376871a97e12fb4391c71915f5⟩,
⟨1009,0xd64e9bf3a224b07c03841b40d806482a014009804381c40d4057,52,0x1ace35884ac97eb2adc13587468e92048038a87158e98055815b42aa056701a613e0213079c085c0fc4bf701b02c485fa4bf10cbf194249b018485981b24557c66508f601c001bcbea17d02f94380471c97d2002e376871a97e12fb4391c71915f5⟩,
⟨1009,0x6b274df9d112583e01c20da06c02a014009804381c40d4057,22,0x5b0019d0324239446f0196175a2e3c1f88dda1c6a57d472397e12cec5fa4bf117da197e38c80700017⟩,
⟨6126,0xd64892c2000f907a03681b00c90608280080031,10,0xbd08ac628ac2360a898bce2fb457d447b1461⟩,
⟨6129,0x24b07c83d01e40e807083681b00d606082c0140040,8,0x158c4bc4bd0974328ac5138a561461⟩,
⟨6130,0x6b274df9d112583841b40d8054028013009104381c40d4057,68,0x20324ba88ec11dc2382345479901581068210c3ab884829a43710adf15d2289a5e845190ac609f0147c3ce879c05a80b6c65f1800032406245ae0c02188e46988d416762d065fa4bf1126c2fa451845e10d2319025fe8bf888f61c0238e472395f51cda5f6800b8b8f2fdc52b0ab9155f19940fc403780e015ea0c242cc0cbf⟩,
⟨1009,0x3593a6fce8892c1c20da06c02a014009804381c40d4057,33,0x4f8084c1e7021703f92fe43ff46918c812ff45fc45c797ee295855c873683f1002e5f6865f926c0612166057a955f199423d8070006f1c0238e472395f5⟩,
⟨6130,0xd64e5dc4581fc0f0070033819a07083681b00c105802a014009b04c01e40e206a030015c080019,22,0x88c94812ff242e0a44156e2ae64f787468e92250438a87158acb0ada1420bf117da21a438c8aaf8cca⟩,
⟨1009,0x1ac9d37e7444960e106d03601500a004c01c40d4057,26,0x9788ac628c252b073317f21ffa5f00b8597ab2ef65cf8b878ea21d483a8075a03f12fb443489360af51b2423d8070006f⟩,
⟨3872,0xda86b2753a24b07083681b00c906082a414008703881a0080031,15,0x3c80623953a158c53ccb948fe911b03fb02818bce2fb457d447b1380⟩,
⟨3872,0x3593a6f12583841b40d8054828013008703c81c40d4057,25,0xb60033a064847288de032c2eb45c78f201bb459d8bf497e22fb432fc7190af501c001bc7008e391c8e57d4be90017⟩,
⟨6130,0x359224b07083681b00c105482800f006a,4,0x2958602c73317da⟩,
⟨1009,0xd64e9bf3a224b07083681b00a004c01c40d4057,49,0x3f808803aa82e00b8f12a432f05d197c41976332429085221d2415b4a5709e31c542b1874692e625c85f00b9f0ea41d403ad07900dda2fe44e001f896cc2dc05fa4bf117da0b3043489360e3215ea23d8070006f1c0238e472395f5⟩,
⟨3872,0x3593a6ece883e01c20da06c03041740b005302800ea071035015c0800290120064028008,45,0x148129a65ec04a30917158c50c0a120953291055b874904f3050c3a346d70e2b199c09006df8e501b7615b42b38e352fc25890b2597e92fc45f6865f8ca11c64557c66517d42fa05f287008e391c8e57d42a38e54⟩,
⟨3872,0x1ac9ce8892c1c20da06c0280130071035015c052005,64,0x114a38bc749143d1d20254c64c8752050a36f86e215be2ba43958a2d97a1158c5fc4a3094ac1cda3c80b1d83c80eaa395012580480906151c15780d30b6616e827c05aa14682940097042e0fde1edcb12164b2dc05fa4bf117da1942332893603090b302bd46c908f601c001bc7008e391c8e57d4be383f1⟩,
⟨2600,0x1ac9d37674449610107083681820a9050026010e07903881a80ae031,57,0x15d2127456f85179327265c3d987b197292e6a3b1cbfb91ad1cf429847880a28142c0fe465e0b6a13e811045188cbb19923f7872804f80a3e1484749095312b23a342b694ae13c652b474c16cc2fd25f88bed059824d82bd447b0e011c72391cbe217c72700376871915f5⟩,
⟨6146,0x1a6ece8892c1fa0e106c03541a00c105d0280080028,5,0x177f2e8435703b80d92⟩,
⟨6150,0x6b273a224b07083681b00d0050026010e08003881a80ae018,54,0xba1978015563f786b1095314c6259050b09f4171c0658b6616d92fd23648be50dda1c643fb0b948ac614504e0047b0e011c72391cafa8f1007f2110427c059824d8038029097c41ca03a34c01051f2f8e557c6650af52fc45f68bf9079e1e40005c1f8806f⟩,
⟨6146,0x35939d112583841b40d8068028013008703881a80ae018,17,0xe2a300c3a34c0117e22fb42bd4aaf8cca2fe41e78790001700de147cbe383f1⟩,
⟨6150,0xda86c8c1da0e903c81a009a005,9,0x711031c36ec09a0dae2b8e386cbf497e2⟩,
⟨6152,0x49610007e83b01c20d506082a4140040,5,0x148115845220ab71573⟩,
⟨6156,0xd64e9b449610007483841aa0ce06603201820a905002000f2071035015c0a0005,23,0x31586d10c67034a306c7469808300c30086238b8e032c5afcbf497e22fb42bd47008e391c8e376871915f5⟩,
⟨6146,0x1ac9ce8892c1c20da06c028013008703881a80ae018,55,0x4ec0bc615c720963d987ef1808286050887468e921c5838a8715980c2a7446988d40c8130043bc47880fec07f25ca42208ac609f0147c29097e22fb416609360e3215ea557c66508f62f94380471c8e472bea5f10be3938014505fc83cf0f20002e0fc403780e0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2600,0xd64e7444960e106d036014009804381c40d4057,46,0x93692e123b035948e2177f2e1206c8ba197422e7c2360c0412e42adc55ccc028e8d1d24239446f0e2a1c5615b4c010a281bb45fc83cf0f20002e57d4bf117da24d80c242cc0e3215ea3648aaf8cca11ec038003783f1⟩,
⟨1009,0x6b273a224b07083681b00a004c01c40d4057,26,0x2b68e2a2fe43a343cf07700f6e1484a3a8a522f805cf87520eb414505f10be383f12fc45f68869126c1c642bd4070006f⟩,
⟨2600,0xdd584041c20c103c81a00ae038,7,0x394074689f4295a3a60b6617e9⟩,
⟨3872,0x24b08003f41e00e106c03541a00c10580280122087,17,0x13b0223a534c88c94811e545eb0bc416fd2fd65df0bc00d5c1b2455ccab71488⟩,
⟨6146,0x3593a6f12583841a209103c81a00ae029,15,0x2d7015402d4175a311c5c791a823423204b3b17e92fc45f6865f97d2⟩,
⟨6156,0x5e00fa07903881a00ae038,3,0x27d07280e2a⟩,
⟨6158,0x1ac9d37892c1fa0f007083601aa0c1058028012208703c81a00ae029,6,0x790180214501f34bf117da⟩,
⟨6158,0x1ac9ce8892c1c20da06c02a014009804381e40e2057,58,0x4a30ac616b24b40a12002412400d8426b04f30c521678120024504961d542b600d31464012029094752f8201841fc980e2adc55cc746980c14501f34b12164b2d985fa4bf117da0b3049b07190af52abe332847b006f1c205f107078130148e216800b87bb085c1df81f880e0⟩,
⟨5481,0xd64892c1fa0e907083681b00d606082c0140078,12,0x2ba43978ab497a12e7e5d00976155f2958518473317da⟩,
⟨6160,0x3757a9d07e03841ba0d503881ac062005,6,0x46f0d03186a3454b4197e9⟩,
⟨6161,0x1ac9d4ee6e84960f907483841b80da06c03541a20c1054028013007103601280920400188060020005,28,0x1020d200c484ff180447608d311c129a456f8ae9144d2f422b181fc851f1ffa57d4b4197e92fc45f6847b17c42ae452b0a308c81⟩,
⟨6158,0xd64e7444960e106d03601500a004c021c0e2057,43,0x144a110561158a60447178c6619025ff0c08156905a82e3cbf717f1295855c8733180e085c1eec3bf15f52cec5afcbf497e22fb432fc57a955f199423d8070006f1c0438145ed0e0f2fa438401f88017⟩,
⟨6161,0x6eac2020e106081e40d6057,18,0x5050a161978298468b0cc91ca03a4874694ae295a3a60b6616e02fd238087018e05⟩,
⟨6162,0xd64e9bc49610007e83841b00d506082c01520a003c81c40ae005,20,0x3282eb45e28b8f2efe42a8ba112e42adc57d4b3b17e92fc45f6865f90d224d83648be91380⟩,
⟨6162,0x6b273a224b07083601aa0c105802a414007903881ac0ae005,25,0xb8f21542f28975180c14de28585308e501c543a34c0918112bea5b30bf497e22fb443489360e321c0438147081380⟩,
⟨6158,0x6b273a224b07083681b00a004c021c0e2057,18,0xbf893a32ae43998c09180e002e5f6871c8e472bea2bd4aaf8cca11ec038003783f1⟩,
⟨6162,0xdd5e7444481c007083681820ba05001e40e206b02b8100062019,23,0x281048887bb09841df826b09a82700248054b0ac615882b2c2aa056c30225960b6617e911ec5c2c5190a47⟩,
⟨1009,0x35939d112583841b40d805002600e2057,23,0x2b18a3094ac1ccc6048a3a97c02e7c144c7520ea01d68603870783f12fc45f68869126c15ea23d8070006f⟩,
⟨6158,0x24b054027813809804801c4062018,5,0x42e0f380fe428e8ffd⟩,
⟨6165,0x12584601c20c10540284130079038815c062005,16,0x25fa1e701fc80ec00c815502b6180e06121660869126c0dfa4b2c9539182⟩,
⟨6165,0x1ac912583841b40c1050826010e07903881a80ae031,23,0x3fb09c018152e525c2c93f08d8171e05e00bc80172c485fa4bf117da197e49b057a88f61c0238e472395f5⟩,
⟨6167,0x65244960e106082840e2031,9,0x440149a4bf41fc17c023044a5895392cb⟩,
⟨6168,0xce8892c15009e04e01c4062011,9,0x6290be016cc2d504260f3810b82cc126c⟩,
⟨6169,0xce8892c1c20c105402840e2031,8,0x1170293497e83f930304b2c9539182⟩,
⟨6170,0x6b241f20e106d03581820b00548284136040,12,0x157e49f8ba1970e289c4e8ca3097da1c72391cafa92fc⟩,
⟨1009,0x1ac9ce8892c1c20da06c02600e2057,33,0x6407f215502b612fd0a0c383cc0a8e353034606400c0ea4302e460837e83f12bea391cbf096242fd25f88bed0cca06121660869126c15ea23d8070006f⟩,
⟨6165,0x1ac9d36892c1c20d806a830414009104381e40e206a02b80c4032005,44,0x1a3a13406b28b662efe3688ba109fb25ca13584d4142212b238b0623953a171c46988d411a11e405220ab718051d243a3446f0e2b301828a02b68dda2bea5b30bf497e22fb40c242cc0e321b2423d82b60554⟩,
⟨6171,0x12584601c20d105402440d605802b80e0032005,14,0x3c002cb171e090006d04d612b239d8a9d11a6235046840698e05⟩,
⟨6172,0x359224b07083681b00a804c01e40e2057,45,0xd34171e1e0068a87bb1bcc042c681980c1c543a34790181b302260541fc80c80aa815b073696242d985fa4bf117da1c643648aaf8cca11ec4bf803785231d480060be017c12f860fc4869126c2fa85f4047680e0⟩,
⟨6138,0x6b274de24b07083681b009803c01c40d4057,32,0x1902348cbfd0b8f197e0c242cc052300305f00be097c321a449b0bf888f62fdc52b0ab90e662fb4557c66512fe07e201bc0700af51c0238e472395f5⟩,
⟨6173,0xd3769004960b601d00d805c02c,4,0x276c207041d0914⟩,
⟨6174,0xd64e7404cc24b07483841b40d806b03401820b703f81f40f0040,22,0x747953a1a7018ac2d285f02a5c4ae4bfe05981b24557c97f0ea42f805f04be190d224d852b073317da⟩,
⟨6174,0x1ac9d3767404960e106d03601ac0c104881e00e206702000c4052019,43,0x3a3ca9d11a623506078749143d303a2564142812e055e1ea03d3164b2fd20c242cc00182f805f04be190d224d83798bd08ac628c252b074695692fe255c8733155f2bea4bf847b17e22fb428c4a3b0a53⟩,
⟨3378,0x3593a40cfe83e41c20d6068030414009f04e024410e06a030010007403101700a002000a,14,0x699177f2df85bb4ba197422e7e2b2c966883410840b7047b14ac⟩,
⟨3378,0xd64892c1c20da06c034015009803881a80ae010,68,0x158a504474911b614fe4f005b587611090211842c081e1a6418ac2d285f02572477cbfe16e02fd20c242cc0d921d485f00869126c1bcc3a34ab497e21cac4cd8be60a3114a61e7cc0f03f92f825fe86d10dbe2b7c5748a2697a1158c51d8a3094ac2fe255c8733155f25fc23d8afa97da3038148cbe183f100de038057a8cca⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3378,0x6b244960e106d036015009803881a80ae010,76,0x226257a0b9f15251596508879913de158a1d544210e2f0e6621206338c5616cc306c6238c02171c54e8c0291a623503204699079f303c0fe4b5f97e9061216602918ea400305f00be097c321a449b047697ee1bcc3a34ab497e21cac36886df15be2ba45134bd08ac628c252b0bf895721ccc557c97f006f11ec038057a8cca2bea5f6851897fa303851d852983f1⟩,
⟨3378,0x359224b07083681b00a804c01c40d4057,10,0x21f0d322f9828c4bfd00e028ec294c1f8981c⟩,
⟨6138,0x3593a6f12588942000fc07a03841b00d506403101820b805001c40d606802b80c4032005,17,0x174325d45e008ee019423821584c080b8f2fa459d8bf497e22fb432fc6c908f6⟩,
⟨6140,0xd64e9b41f80e106e835419007103581a00ae0380188064010005,15,0x13b415400da0ac223785c70d0330203454b1216762fd25f88bed0cbf⟩,
⟨3378,0x1ac912583841b40d805402600e2057,61,0xc47171c2d682b08cbc16d446a0c0d8c811a745ff01fc8547055e10b83c017fa17b4380c69914d22b7c5748a2697a12ad2379856317ee2fe25184a5615721ccc607047695f52c485a28bf497e22fb432fc184859815ea557c66508f601c051d897f006f0a460060be017c12f860fc4869126c⟩,
⟨3386,0x359224b07083681b009803c81c40d4057,54,0x8ec101c2df84700b7681b22e845cfc798980825c855b8ab997291d1a2b18bde08e5301828a0c0a856d1bb457d4b660e3215ea557c66508f601c051d897f138000de3c401fc80be0aa800602b605232c485fa4bf117da1d485f00be097c307e243489360d32⟩,
⟨3386,0x1ac912583841b40d804c01e40e2057,61,0x11192ff239d09d8177f2f105c40bd2970928fa4698ae397422e7e5cf85610f2030104b90a44156e1d1a60306f30ef02e522b18c088e051a743c401fc80be0aa815b0b1216cc2fd25f88bed0e3215ea3648aaf8cca11ec0380a3b12fe0a463a9000c17c02f825f0c1f890d224d84e00699006f⟩,
⟨111,0xd64892c1c20da06c02600e2057,18,0x9d197f12ae4399869d0d3225fc0fc403788f601c05f6871c8e472bea2bd4aaf8cca⟩,
⟨224,0x1b50d91ea744960f406e03601aa0c904c82180f207103400c0052009,18,0xf68728000036b80d81242237e3a8c75a164b2fd25f88184859821a449b08ea07cd⟩,
⟨224,0x36a1b23ce8892c1c20d806a83001500a004c81e40e206a034015c080030,36,0x1124311c6b394f31902418c7c8103828445d40b841236238047107d981b0002e0380ab715731d1a0b6cc060290171e1f343d817d20ee22b68b2596cc2fd25f886c911d4⟩,
⟨1009,0xda86c8f53a0f406e03601aa0d0064828013208703c81c40d0005,10,0x7c8106320705d40b8411c0238806c078b11d4⟩,
⟨3378,0x6b274de24b07e83841b40d8068028010e07903881a80ae005,19,0x2e900cb0b8f07e25f689360d9200de380471c8e471bb438c8afa97d22ae655b8aaf8cca⟩,
⟨2217,0x1b50d9183f41c20d806a8324140099045021c0f207503881a80d0030,5,0x8a91b5c36fc6dd97e2⟩,
⟨2217,0x1b50d9183841b40d806a83401920ba050026c13208703c81c40d4068030015c070030,18,0x7cb926d2e1c5c2095297801ac43a604fa08a921a438c8ab70e8d30185b30bf497e2⟩,
⟨327,0x1ac9d4ee8f81c20d806a828013208704001e40e206a02b80c0052005,34,0xb820ed1238e255c60107ae1b5c30306df8dbb115422904fa01472d7e47507008e391c8e0b6c13f012e2c9655cc746980c0f9a376871915f52d985fa4bf117da⟩,
⟨351,0x6b274dda6dd1f03841b40d806802e814009b04c821c0f207103501800ae04802000c0052005,37,0xe1b2902057ca3017ac23823b50bbe177d2f00358874c0147171c22a48ea0e011c72391c16d827e025c592cab9956e1d1a60303e68dda1c6457d4b6617e92fc45f68aaf8cca⟩,
⟨327,0x3593a6e12583841b40d806002a014007903881a80ae030,51,0x1ce44ac880f1c5860040a38c02188e54e85c711a623504684640815f00b00b501fc827e025c02cc09d87cd0f3e5f2c56d964b2fd25f886c90ad728ec3a9000c17c02f825f0c0700dda1c64380471c8e472bea01bcaaf8cca15ea5f68869126c⟩,
⟨351,0x1ac9d37892c1c20da06c03401920ba050021c0f2071035015c060005,36,0x200656f883195c92ea80fc484c8fb414c638a85110a20142c3a344548d322db25fa4bf110d224d836488ea0f1600de06c06ed0e322fa4380471c8e472bea557c66517da⟩,
⟨351,0xd64e9bc4960e106d03601920ba050021c0f2071035015c060005,24,0x1ace50884491236188e3ecca7981681902057c0d817e22fb43648aaf8cca00de380471c8e471bb438c8afa97d2⟩,
⟨224,0x1ac912583841b40d806002a014007903881a80ae030,41,0xb5c188e06488d40c8107f22e9074680c6032c06545d68b8f02be5f480a380181d485f00be094762f8603806ed0e011c72391cafa96762fd25f88bed0cbf21a449b07190af51b24557c665006f⟩,
⟨224,0xd64892c1c20da06c03001500a003c81c40ae030,52,0x1f2e49b4b871708254a5e006b1156e171e3a3416a0e98301809f8455012e0f9a1fe800c0ea40efe5f0051297c1190251d8be18adb11402a887018e021c22291c0700e391c8e57d4b2596bf2d985fa4bf117da21a449b07190af51b24557c665006f⟩,
⟨327,0x3593a6f12583841b40d8068032414008703c81c40d4057,37,0x10032b7c418cae4975407e242647da0a6314442858c060e501c543a3469916cc2db25fa4bf110d224d8475078b006f0360376871917d2002e380471c8e472bea557c66517da⟩,
⟨351,0x12583001740a80388100062011,4,0x144a294c2248448⟩,
⟨1009,0x65dc4960c005401c4080031,5,0xcc62f862948be08ad9⟩,
⟨2980,0x1ac912583841b40d806483001500a003c81c40d4057,14,0x1fc815f234223600a38bce11d83a90be003f101c02bd4869126c⟩,
⟨2980,0xd64892c1c20da06c03001500a003c81c40d4057,26,0x5b0019d0324239446f0196175a2e3c5d20dda2bea391cb3b17e92fc45f6865f8e3211d80060be003f101c02bd4869126c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨224,0x6b244960e106d03601800a805001e40e2057,44,0x1a2c33247490d1d2b6c3a606b08d622adc5e007468f45301860083e687bb0efe0fe4512815f28ec2a887028e03148e2e9075217c007e223b047b00e02d985b80bf497e22fb443489360af51b24557c665006f⟩,
⟨2980,0x6b274de0e106c03541920a9050026411407903881a80ae030,21,0xfb3036005a000b8df81d3c5c0c81890832fb45d5084c923423a8380471c8e471bb438c8afa97d2⟩,
⟨3378,0x3593a9d12587801c20d806a82800f2071035015c092005,16,0x32855b874c0e8d032c0654b3b17e92fc45f686c90dda1c6457d45d68cbf⟩,
⟨3386,0x3593a9dcdd092c1c20da06c02a414007903881a80ae049,37,0x45507f00aa083b82db20825c0cbe002121d423ad000c0000002e34c85d696762fd25f88bed0cbf06121660be117c42f00426491a10d224d84750037955f1994376871915f5⟩,
⟨224,0x359224b07083681b00c005001e40e2057,25,0xfc22e543a78b83170311ec40c45d21083171e34e8be90ada15442a9091a00e021a449b08ea006f2abe332856c8af5⟩,
⟨3386,0x1e40f007403841b40d806803241800a904d8264120087,9,0x115f277e4f74b990ed71e083fa491a0f15⟩,
⟨3576,0x3593a6f07083681b00c906002a414209b04c821c0f2071035015c060005,25,0x128324425eb4b8491c1237e55cc9800168260434e80d805032fb44750aaf8cca22e2380471c8e471bb438c8afa97d2⟩,
⟨3576,0x359224b07083681b00c003c81c40ae030,32,0x55c5ffc5c78df80612166037e8ada1d481dc405b00182f804a54911922821a449b06ed0aa21c6457d4b2597e92fc45f681fd8ad915ea48bc070006f⟩,
⟨224,0x1ac912583841b40d806001e40e2057,16,0xc5217c02d985aa087e37e01fd922f244648a0070059824d801bc56c8af5⟩,
⟨3576,0x92c2020f907903a01c20da06c03541920a004c821c0fe07d,20,0x2844510474792422a745530a7897031f903ed07dc175428aa5e9084c90d224d8475091d9572⟩,
⟨2196,0xd64892c1f20e106d03601aa0c906002a014009903881a8080030,47,0x256423107c311280a403f787711d1c5f0c16d83f815b05f0481891662f805c0c56d8ea41d683af06fc0e8d2b683a60749125b288c544cafa964b2fd25f88bed0d922f845f1056c95722f005e90bd5109921a449b08ea123b⟩,
⟨3872,0x6b274de2210f003f01f20e106c03541900a004a01c40d4068030015c060005,31,0x359468a9543069e311c02c0e2f1d305fd0c000895183606245ca8c02238e36b80ce0b8f2fa459d8b4197e92ae4380471c8e472bea3a34bf117da⟩,
⟨4773,0xd64ea744962210f003e41c20dc06c03541a00a004a01f40e206a03400c0052024,20,0x2fd425648e387011b5c36883898b5923803588b2597e92fc45f686c915721c0238e472395f5⟩,
⟨5481,0x448190068033014009f04e0264122087,6,0x88b901b202440907980f0f⟩,
⟨4773,0x6b2753ba3ecd1092c1f20e106d03601ac0d0050026410e07103501a0060029,40,0x8b4226c1fc88582ad2368840781a518365ff460105f024da54b895c92a52d7e5fa4bc0109923a848ec7468f2121a449b0bf117da2e085c14b8497032df65c187dc155f28ee5f040970017⟩,
⟨6132,0x1ac9d63e8f83f00fc07c83d01c20d803881a80d004901800a4014005,22,0x717943d11540dacbf989570ea4203c6d102f002745ff80ce0e472c965afcbf48e321d1a5f88bed012e⟩,
⟨6122,0x6b2753a24b11087e01f20e106d03601aa0c504c81f40e206a03400c0052024,20,0x2fd4496c4ac94d2238e1c046d70da20e262d64b2597e92fc45f688ea15721c0238e472395f5⟩,
⟨4773,0x359224b07083681b00c0054028010e07103501a00ae030,63,0x216044d880f1b88306cbfe95d2180417c0a268f792a5c4ae4aa611c42fd432049528b8e2fe85f50be8012e144c1e7cbe1947714a85f2c56d0adb1e405afcbf483090b303648ab917802f4842648ea123b1c0238e472395f511282bd400b8e8d1e42434893617e22e083ee073300e02fb401bcaaf8cca⟩,
⟨6122,0xd6483201800a803881a80d2040,8,0x15b65f2c5c7879f177e1fb0bed0e47⟩,
⟨2196,0xd64892c1c20da06c03001500a003881a80ae030,45,0xb9e112a51a0717943d12a8256417887712f922894be18a5215b05f045c797c015b63ac87520ebc254a5fa844a17e2061216606c90ad915ea55c8bc017a42f544264869126c23a8557c665123b1ccc0380bed006f⟩,
⟨3576,0x6b244960f907083681b00d50648280132087,17,0xe921bf03de0a2315132bea55c8bd2109923a848ec7468f2121a449b0bf117da⟩,
⟨2196,0x6b244960e106d03601800a805001c40ae030,43,0x2e784ac980305de1f645c78df81ce63a347908ea40efe5f0051297c128ec5f0c56d8aa21c0a380c7088a471128592cb5f97e92fc40c242cc0af52f544264869126c23a8557c665123b1ccc0380bed006f⟩,
⟨1004,0x6b244960e106d03601800a805001c40d4057,55,0x3de4a690e9823800fb068a9476069e1dc402c02d43000306c0618189172a30088e38dae1b520670bf50e011c72391cafa96762d065fa48ea157211ec5f4800c0e8d1e425f88b820fb8171e37e075217c007e22bd4869126c1ccc0380bed006f2abe33284760894⟩,
⟨1004,0x359224b07083681b00c005402800e2057,47,0xa7c5ae0b97188e0b503dd8f480efe0fe45ac8a2502be4700a3b18101544291c1f616fb171e5c18b820df81f703c8400c0ea42f805f481f888ec11ec2250b3b17e92fc443489360af523a801bcab90e6601c05f68aaf8cca⟩,
⟨2196,0x1ac9d37892c1f20e106d03601520a004381c40d4057,27,0x3c805e108f6171e5c107e18df81f703eac00b8d922f004e8cbed138f2132434893611d42abe48ec0378cca1c0238e472395f5⟩,
⟨1004,0x1ac912583841b40d806002800e2057,45,0x89508aa2f081fc0b8f20ee239c91990312e063a9075a08941d304e5092d8ada15444e3c9d18aa407d85e90bc01754213238e472395f521a449b06c911d42f845f1056c8af52ae4557c665123b1ccc0380bed006f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2196,0xd64892c1d00e106d03601920c005c02a014209904a01f40e2040,34,0x7c5103012aa5c2040e87c31e083b5c05807ef300e1dc46ac95f52c962b745510ada245e3c5875200b900305f0094a92232450434893603fb15b25fa4bf117da⟩,
⟨2196,0x1ac912583e41c20da06c03581920c005082640e2040,47,0x200c2e083981cec5088623953a1da60224a7894f32604320447b0d3a1ba8225005c8e8d1f943c58a8995f52c2e5fa4bf117da0b3038c88ea155f24761bf48b883fb2fa42b689178ea400305f0094a922324502b64869126c⟩,
⟨224,0xd64892c1c20da06c03000e2057,42,0x7c88ef014a03c549d1843f1ab223d8bff82ae17842e3c44a00181d485f0056d0aa2252a0fec917922324501bf41f6123b1ccc038056c8e391c8e57d4bf497e22fb43328184859821a449b057a806f⟩,
⟨1004,0xd64e9bc4960e106d036019208703881a80ae030,22,0x7d981680360051cbe9123a002e380471c8dda1c6438d46fc122c01c001bcaaf8cca2fc25f6872395f5⟩,
⟨2196,0x36a1b2312583841b40d806a832418209904381e40e206a034015c070030,29,0x12c624fa5258a3e8d6529e64bc8a44156e11523a34978980c14505b30bf497e21994364884c177a2f005ec084c922c21a449b08ea123a⟩,
⟨2197,0x133092c3c01de0e003f41c20da06c03581aa0c906082e016e0a0,10,0x96314f325a035946b38d5c25e452b4ab70d92⟩,
⟨2217,0x6eaf4dd9d0133092c3f419007f03f01c20da060822010e08003881a0060028,7,0xfc01ec8462112c51a06c91476⟩,
⟨1004,0xd64892c1c20da06c032415008703881a80ae030,58,0x3b080b827800f645668ac4286052b84548e2a1d1a2254be60a3114a651d83cf076612b21f344b20a1611280fb06ed0e011c725fa4bf10e3215ea4260bbd17802f544264869126c002e5c24b8196fb2e0c3dd891d11d41e2c38d46fc122c01c001bcaaf8cca2fc25f68afa8e47⟩,
⟨1004,0x6b244960e106d03601920a804381c40ae030,32,0x115438a86f30e8d1f68357064088a01c0638081f616bf2fd25f886c917802132434893611d4247438d46fc122c01c001bcaaf8cca2fc25f68afa8e47⟩,
⟨327,0x359224b07083681b00c9054021c0e2057,60,0x7e011243cf0a31028e53e02e0095919781f344f18cbb199227d06ed0e0128d03a487281811295c3a607468ac625d8236047b03ec1c725b30b7017e92fc416607190af521305ea884c90d224d85c14b7d97061eec48e88ea0bce1e2c38d46fc122c01c001bcaaf8cca2fc25f68afa8e47⟩,
⟨327,0x1ac912583841b40d8064821c0e2057,42,0x4f18925174838049789282114042c047b0c811f84140c77d8aa4028e38d46fc0f162fc238e472395f52d7e5fa4bf117da15ea426484c10d224d85c14b9517061eec48e891600e023a801bcaaf8cca⟩,
⟨1004,0x6b274de24b07083681b008703c81c40d4057,16,0x1a642e3cbe91780213248b0869126c23a8557c665123a01c001bc00b8147⟩,
⟨2196,0x4961fc0f007783800fd07083681b00d606a83041700a0,13,0x12c62a7649f4a4b147d1aca35709791488295a55b89360d92⟩,
⟨2197,0x6eaf4dd9d0133092c3f419007f03f01c20da060826410e08003881a0060028,10,0x1fc84621e1e225845494681b2451d8be097c3⟩,
⟨2197,0xd64892c1c20da06c02a010e07903881a80ae030,55,0x49b469b11e1286052b844a8a6328ec2e387c5079e0f401d984ac87cd12c82858c0601951ca038a81f60dda2bea5b30b6c97e91c643648bd50e8d11285ec0bc0177a21324260869126c2fc45f6800b97092e065becb830f76247448b007011d400de557c6650147⟩,
⟨2217,0x6eaf4dd9d10fc07001f80f907a03841b00c105c02a014009f03b01c40d006702000c0036005,20,0x1064205045508a51b982b347178e9225a050f44a98701025c1e78b2596bf2dc05fa474694ac⟩,
⟨2980,0x1babd37092c3f41f807e03e41e80e106d0360174071034019c07403001600a4022005,17,0x462113a51a0717943d303a1d4839d027112b20b08380812e2c965afcbf48a31⟩,
⟨2197,0x6b244960e106d036015008703881a80ae030,73,0x141325a048c056693c00ec22e9005c17cc07f2181851897c10bb6294cbe188a90caa49b495c91c4266c53486e215be1e402ab8ae90e561bcc4bc4a268f79295855c873308952fd2166057a8d922f485ea874688942f605e00bbd10992130434893617e22fb4005cb8217072e0a5c24b818f76247448b007011d400de557c66501471c0238e472395f5⟩,
⟨2217,0x359224b07083681b00a904381c40d4057,43,0x2510940128221603b707ef0f8a12a62590c0603ec1bb03c54bf90aa42bea5b30bf48e3215ea3a3444a17b02f005de884c909821a449b0bf117da2e0a5cccb818f76247448b007011d400de557c6650147⟩,
⟨1004,0x1ac912583841b40d804381c40d4057,63,0x3c3c1fc83f008925f0451897c30b801e7865e07cd199a284c1f60dda1992256471a94681d24278ca5614ae1d302b1897308f6112a22a470097e11c72391cafa96cc2dc05fa42cc0e3215ea5ea874688942f605e00bbd10992130434893617e22fb45c14b7d97061eec48e891600e023a801bcaaf8cca⟩,
⟨2197,0x1bab0f003f01c20d806082800f207103581800ae030,10,0x6b10d151902340c45018111c545afcbf48e8d⟩,
⟨327,0x1ac912583841b40d804381c40ae030,54,0x6010b8e08b4471c22a83f92b7c226cbe08aae2ba43798be192f1289a3de470814ac2ae4222473308952bea5afcbf497e22fb42bd46c917a411285ec0bc0177a21324260869126c2e065c10b828f76247448b007011d400de557c66501471c04380c70903ec⟩,
⟨327,0xd64892c1c20da06c021c0e2057,26,0x71a981129582b1897308f6028e0fb0b828f762bea391cbf097e22fb42bd484c122c21a449b08ea155f199448e8070006f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1004,0x1bab133092c1f80e106d03601aa0c905c028013208604001d00e206a03400f0060028,33,0x462113451a074915a71ac4358453188ab2fa451d43cf079c07ae420c8b316d92fd23648bc017aa21323a3481897031d684750be197c12f803a90869126c⟩,
⟨2217,0xd64e9bc4cc24b0fd07801c20d806a83201820a003e81e40e206a02d00f0060008,15,0x35885ce8c8105302eb45318b8f2fa45b64bf497e22fb436487150e50⟩,
⟨1004,0x359224b07083681b007903881a80ae030,68,0x8c40894a340374295c43b495c8ac60c5249b485811fe28ea254c1e207832f8e22a41f609590f9a259050b180c1ca038a86ed15f52c2e5b30bf48cbf0b3038c857a8584212e5ea874688942f605e00bbd109921305f88bed170b1d40478816d90312e063ad08ea155f199448b091d00e000de5f0cbe097c01d48051c869126c⟩,
⟨2217,0xd64892c1c20da06c035818209904301e00d4040,27,0x3a708ba151615724bc4a2714ac2fe43998bed109921303a8086916e620625c0c75a126c23a8557c916123a1c0238e472395f5⟩,
⟨1004,0xd64892c1c20da06c01c40d4057,56,0x7ae109884191660b802e3c65e0ba31976332474914ae158c4b983e688e811ec60301f60e2a1bb422a4afa96cc2dc05fa42cc0e3215ea3a3444a17b02f005de884c90982fc45f6875010312e063ad08ea155f199448b091d00e000de5f0cbe097c01d48051c869126c⟩,
⟨2185,0xd64892c1c20da06c01c40ae030,24,0x11122254bf117da15ea364844a17b02f005de884c909821a449b08ea123a245801bc070155f1994381c1f60147⟩,
⟨111,0x6b244960e106d03600e2057,25,0xe35302252b056308f6111251d470783ec2f803a907500147247448b0070006f2bea391cbf097e22fb443489360af5⟩,
⟨224,0x6b244960e106c0300140079038815c060019,41,0xb97188e348c7670b8f2dfa06c4788178007f20f8c6a980951d301dc42aa056c0ada5fe0b1217e92fc45f6865f83090b3043489360e321b242a8852895992fa42b68acd80171d762b6457a806f⟩,
⟨327,0x1b50d91e5d84960e106d83601920a004c821c100079034015c060029,13,0xdae1a6236ec1fc89f401661f34b2596cc2fd25f886c90017⟩,
⟨1004,0x1ac912583e81c20de06e03601a80c90548280132087,10,0x77c172a1e125c187d894222088140cafa8f16⟩,
⟨327,0x6b244960e106c03241800a003c81c40ae030,52,0x2b3e386cbd601871b765df06d70d531a623a340318e9807f26030148014701661f343ce83ec2c965b30bf497e22fb43648ab6929325204a3c9360ada2b32380471c8e47002e3aecbe60a2514a251cc6ed0e321544566cafa852001c001bc56c8af5⟩,
⟨224,0x359224b07083601800a003c81c40ae030,36,0x1dbe5cb0b8417801aa63c541f18e980ee203180cb07b0175a2e3c0a3852001c03768afa964b2fd25f88bed0cbf24d838c86c90aa215b4566c52880171d762b6457a806f⟩,
⟨327,0x1a6f07403841b60d806803241700a9050026c10e060,15,0x41389938fe4298e3c0483490662ea25d18b96177d2f003548ab68f19⟩,
⟨2185,0x34de17007403841b60d806482e01520a004d821c10007f03e81c40c0030,8,0x111831606010c4729e253cc0a397d2⟩,
⟨2185,0x1ac912583841b60d806002801300780388168080030,50,0x99e0fde2efa3748a110d521b440f8c5cf0c81033803185e10d230ac22e3c4448e2f1d243a346a70d461bf24e043b897f80a405afcbf497e2061216606c912e025784a4c9360ada14a23804551159b1c72391cafa80171d762b6473317da⟩,
⟨2196,0x35939fece8892c1f40f907083781b80d806a032414009904381c40d4030,20,0x1b7c3c246d10fb20e0204b83f7942212b21e7482203ec2a263c58afa964b2fd25f88bed0017⟩,
⟨2197,0x359224b07083601800a0038815c060029,50,0x9470d531d1a2244c018c490ea430106d10189031660005cf095902740b50178964b2cec5afcbf497e2061216606c9001717842e3c44a0889197e399807017da2f98289452894731d762b649479290252649b0ab68ada15442bd4acd806f⟩,
⟨2217,0x1ac912584041f20e8070836c1b00c0054828011007f0388124080030,31,0x5cb077c14222f0036b85cf0d52033822680ae8e8d2b683a60bf117da1b244a4c9360a512b32380471c8e472bea005c75d8ad917842b68551159b⟩,
⟨224,0x1ac912583841b00c005001c40ae030,38,0x84f8d5311523a486a70df91e2a1dc444a8b8f112848ec4448e6601c057d472397e22fb432fc8690d922ada4a4c948128f24d82a8856d159b1d765f305128a5115b251cc0378af5⟩,
⟨2185,0x359224b03c81c40d406802b8124062005,13,0xb60033a064847288de032c2eb472396762fd25f88bed0cbf⟩,
⟨224,0xd64892c1c20d806002800e2057,54,0x60d8c6718043a3462c11a6190256d074c0c471aa4354c767177f2df85cac7490ef11a9c4e046fc8e6611122f085c781b11e200fe4663043f11ec038000b97d21c023aecacc8a5115b42a8856c8e391c8e57d4b5f97e92fc45f68869126c15ea3648acd806f⟩,
⟨433,0xd64892c2020f0070836c1820a804c01e40d4057,10,0x3ce05200f9a15b45140e982fc45f686ed15f5⟩,
⟨2196,0xda86c8f4de24b0fe04001b60c103c81c40d406802b80c0052005,20,0x30e395070d8dae2904567ca5494881d1a018cc0602900f9a592cb6617e92fc44a4c947926c⟩,
⟨2197,0x6b274de24b07083601920a8050026010e07903881a80ae030,44,0x20c6400c0d90e1b2b7c4684acf94a907ea0fe474680951c5415502b6056d0a4056643ce08942f585d44bbe177d1aa606c4b1217e92fc45f688690d9225264a3c037926c01c0380471c8e471bb438c8afa8017⟩,
⟨2217,0x6b2753a24b08083841b00c9054028013207903881a80ae030,27,0x42784aa97800f3a56686a907cd123c22ac51409e3295a3a60bf117da21a449b06c9159b00de03807008e391c8e376871915f5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2197,0x3593a6f12583841b00c9054028010e07903881a80ae030,41,0xa2130185668746879c290422508ee17ac213242807c5177c2f0034ec6a988a91e2c48e844a97d22d985fa4bf117da21a43648acd929325204a3c037926c01c0380471c8e471bb438c8afa8017⟩,
⟨2197,0x1ac912583841b00c9054028010e07903881a80ae030,31,0x3d14bc011a122e8354c1fc8a280a4002cc3e680682b321e78be388951c8e592cbf497e22fb449b018485981b24566c03780e01bb438c8afa8017⟩,
⟨360,0x1ac9d37892c1c20d8064828010e07903881a80ae030,31,0x5d0c56697802860354c4491422291052b462394f802d053cc64081472fa45f88bed0af51b244a4c037926c1bb438c8afa8017270003802818895⟩,
⟨360,0xd64892c1c20d8064828010e07903881a80ae030,33,0x640dea15502b603f91e3e1480acc87a12f8e05a028183ec0ffc2254b1217e92fc45f68184859821a455b4a3992bc2b364a4c948128f00de49b00700017⟩,
⟨2197,0x6b244960e106c02800f2071035015c092005,23,0x37480ce95be1c3652a4acf97ac2ef8354c74c0e8d032c0654afa8e472fc45f686c91293251e01bc93600e0⟩,
⟨2217,0xd64892c1c20d8050021c0f2071035015c060029,37,0x17432f004bb07468d532474465cc060a280a400fe405987cd00d0391cb2596cc2fd25f88bed126c061216606c914732b3603806ed0e322bea5664be38b8f112a005c0b4006f⟩,
⟨2219,0x3593a6ece884041c20c103c81c40d406002b80e8060005,6,0x749015e295c52b4bf117da⟩,
⟨350,0x6b244960e106c028010e07903881a80ae030,34,0x9ef10b41d244f000af0acb25d41dc0ba1977b2f00354c45593800f3c1e844548a4e171e22540b400172fc45f68869126c15ea364897014732578566c03780e0⟩,
⟨350,0x359224b070836014007903881a80ae030,22,0x44d0e92190252b8a568e981aa4354cbe3977b1d763ad00af0dda2bea5f88bed126c1c64364803780e0⟩,
⟨360,0x19ba12588c42500db06c03401820a003c81c4060029,17,0x109222e848e81fc85200166019c3fb83090b304348936159b1cda566400b8ebb⟩,
⟨327,0x1ac9d3783841b60d806803241700a9050026c10e060,2,0xa38503⟩,
⟨327,0x1ac912583841b00a003c81c40ae030,35,0x38a84458e8d171e4b900a393800eb81da40b417432f0032046a98ebb14642280c088e101c1e21684188a4702bc592cb5f97e92fc45f689360d9228e6566c03780e0⟩,
⟨350,0x1ac907c83a01c20db06c03041740a004f026c0c0040,18,0x96013d5159a2b20a45943e28ac3538bed15f528c25cf4ba197802f425df46a994ac⟩,
⟨360,0x1bd7d37892c1f40c803e81c40d406803380c0052005,11,0x600c5cf075212b204e8178964b2d7e0c242cc0b8f⟩,
⟨2217,0xd64e9bc4961cc07c83a41c20db04c01f40e206a02d0118060005,31,0x2fec60101910ac21480c021676251e4a30be90b8f2b9e3748a690dae1b601e700b401af2a2c38046f3129324d85fa4bf113a31c72391cafa97da⟩,
⟨360,0x3593a6f12583841b00a003881a80ae030,56,0x3006216022a884307f24f548ba0acd1590477084c88a92b3456643ce079d02d02d805c781af2d7e5fa465f959b25265184ba1975b2ef83a3494717e2002e3a8cbc00d53295843486f313a32a2c0578070147325c001bc6c90af524d8380471c8e472bea39980a397da⟩,
⟨360,0x1ac912583841b00a003881a80ae030,60,0x4e21ce8161084207f24f548ba0dc4159a2b24ae911dc24ba42648500520025c01a051895990f3c2938be381681c02592cbf497e20612166095e17cb2f92566ca3097432f425df400b8ea32f00354ca5610d21bcc4e8c0af00e028e64b800378d9215ea49b071c8e472bea39980a397da⟩,
⟨327,0xd64892c1c20d805001c40ae030,35,0x25641778b9e171e226c7080e031c041df87060168274637980af0e66028e38e472395f52c965afcbf497e22fb40c242cc0af51b244b80a39959b252601bc93600e0⟩,
⟨360,0x3593a6f12584041e00e106d83601820b005001e40d4057,40,0x213c28840d890ab2f00354851914f80b802e3c65e0ba31976332451109591d243a3451409e3295c52b474c16cc2dc05fa4bf117da0b3043486c914732b364a4c9360e011c72391c6ed15f5⟩,
⟨433,0x92c3f81c008003f41f40e106e03041600a0,4,0x28cc52089761488⟩,
⟨360,0x3593a6f12583841b00a003c81c40d4057,47,0x60388558f761eb647709750a220ada60307150e8d03622e3c44a80172f583a8cba196f12dfa5c20bbe177b2f00354c0b40dda2d985fa4bf117da21a438c86c912e025784a4c947806f24d8038047b01471c0238e472395f5⟩,
⟨360,0x1ac9d37892c1c20d805001c40d4057,46,0xa0f13de1ba442e885a145b035e4f00a45801725d42b2c74697a12f323a8cba1928e2ef85df4bbd97801aa60578a3094ac1ccc05a0bf497e22fb43328869126c15ea3648970147300de038047b01471c0238e472395f5⟩,
⟨2197,0xd64e9b849610107803841b60d806082c01520a004401e40d4057,15,0x40e076e0f8a0a40254c2b689e31d30566c7008e391c8e57d475d97c7⟩,
⟨2217,0x12584001c20db06c03041700b00500244110087,10,0x9750ecb2e865bc4b7e977b2f00354c9360d92⟩,
⟨360,0xd64892c1c20d805001c40d4057,25,0xe35112a52b04548f1027001e783db8ebb149c23acbe381682bea391cbf097da1c644b8095e159b00de038047b0147⟩,
⟨2197,0x1bab12583841b60d806082c014007903881ac0ae040,38,0x26109a809b824802ea12e50c0c29bc50b090f1d24298453a8e501c543a3454b01b115965eb0ba1977c2f00354cc0896582dc05fa46c9159b25264a3c9360e021c0a28c85239473⟩,
⟨224,0x6b244960e106c02800e2057,40,0x283c4f78ae910ba1c16516c9e0148b25d42b2cbd097992e865df0bbe977b2f00354c0af14612958399844a8a32148e05a047b014701c05f88bed0cca21a449b057a8d9225c051ccacd806f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨327,0x6c8f4819fd12584041f40e105b01e40e206a034015c060011,16,0x11303a486df95b61424284c4b209a808c42550a1116bf2d985fa4bf10e98⟩,
⟨327,0x359224b08083841b00c003c81c40ae030,47,0x11704520c471c3a3c0883497541dd2051c2818771016c0fec78b0b8f0a4006582b693021d30592cb5f97e92fc45f68949926c2f9203807008e391c8e5f4856d0a2514a251cc00b8ebb15b237687190aa215ea566c03795f5⟩,
⟨360,0x6b2737424b070836c14207903881a8060029,16,0x7f6148005980681c8e592cbf497e22fb40c242cc00171d76376871915f5⟩,
⟨2197,0x6b2449623107d03841b00d106482a4132087,5,0xee92844140ca7c0f15⟩,
⟨2217,0x6b2449623107083601a20c003c81c40ae030,33,0x2ae2ffe2e3c44a915707f24610bf497e22fb40c242cc12e025784a4c93606fd15b4566400b8ebb1bb438c8afa877102d02a8856c80e02b3601bc57a9720⟩,
⟨2334,0xd64e9bc4961c80e206a01b60d80680324152087,13,0x14221df05494a63953a1e02419878105031e3255b4949926c⟩,
⟨2659,0x1ac9d37e6e84960e105081e40e206a02d0124080005,7,0x3181fd8bad02f0376871915f5⟩,
⟨2217,0x359224b11883841b00c003c81c40ae030,26,0x48f17512e8c5df46b588a92e583648948128f24d8051c3b88168171e298c00b8ebb15442b640700cbf15b42bd4acd806f⟩,
⟨327,0x1ac912583841b00c003c81c40ae030,48,0x20ca38740d9089b1c36567c0ae8c811ad65ec0bc017541152140c78c8b8f14c61dc40b401471bb45afcbf497e22fb432fc7190d9225264a40947926c01c02944acc8e01154438e472395f52fa42b68acd80171d762b6457a806f⟩,
⟨349,0x3593a6fcdd092c1f80e106d828410007f03881a8060029,20,0x12b21f0c23100b007f6148044d00680fde391cb2597e92fc45f681848598252649b000b8ebb⟩,
⟨360,0x37afb50ce8e5d849623107d03a01b00c906002e81700a9050827813808704001fc0fa07102b8100074030,26,0x6020c49183625bc4510462109a216c4aa142210063ba405c915707f2425078c96bf2dc0434893617c915b4289400b9720⟩,
⟨2217,0x359224b08083841b00c0038815c092030,36,0x301e0fecae68455172a36b844d019c17844a3c9360e011c72391cafa97d2002e3aec9810e8d02ba3a48ada97e22b6839980a397da1d302b68551159b15b22bd4070006f⟩,
⟨349,0x1ac912584041c20d806001c40ae030,49,0x88c1804311c70e8f011e044180baa0efb02d03c645c788a9270237e43b8815d1d243a34ada93022b683a60b5f97e92fc44b80a3992bc252649b00700a512b323aec56c8e01154438e472395f52fa42b6857a959b00de39980a397da⟩,
⟨360,0x1ac912583841b00c0038815c060029,48,0x2efe5e8c6b5943e29f0544c4aa0959171e1f0cbff80b005840fec29000680fde57d4723964b2fd25f8818485981b244a4c948128f24d85f2437e80e015442b68acd9599144a2944a3980171d762b6457a806f1ccc051cbed015d⟩,
⟨2197,0x6d43593a6f12588c42000e106d83601920c005c02a4142087,19,0x2478ba897462efa35ac44a915721285c80b9610d21b244b80a3992bc25264a40947926c⟩,
⟨2197,0x36a1ac9d37892c2000f9070836c1b00c906002a4142087,13,0x14f8284435ac9bd9780112a57d46c9129325204a3c9361381⟩,
⟨2217,0xdebe9bf2ec071035015c0920300100044014005,3,0x5ffc1570bc2⟩,
⟨327,0xd64892c1c20d806001c40ae030,41,0x177d1ad64178788118407f20f8c4548b8f112a37e43b8816802ba39980a397e92fc45f6818485981b244a40947926c0dfa038056d0a512b323804551159b1c72391cafa80171d762b6457a806f⟩,
⟨349,0xd37892c3520fa07c83c81d00e106c03501a00c9054824410e031,15,0x23c0a1113941ee257347808f0a1e205cb0ba297282ea65cacbd1172a⟩,
⟨360,0x6b274de24b07d01c40d405a0248080032005,12,0x12b22e780780d232c485fa4bf117da06121660869126c⟩,
⟨327,0x6b244960e106c03000e2057,45,0xfec02ba4e04733056d1d3035acbbe8fef0a062e3c0b4118402180fe41fd843f1ab223d80a380171c023aecacc8a5115b42a8856c97da1c72391cafa8cbf1c642bd46c9156d2b364a4c948128f00de49b037e80e0⟩,
⟨349,0x337424b08c036c13009003c815c040005,11,0x92c2aa02ac07f2035c29015992f880c242cc12bc⟩,
⟨2197,0x1ac9125836c15009804801e40e206a02b80c0040005,19,0xfe428e00b300d01e700ae8dda2bea391cb12164b2fd25f88bed03090b3038c897012bc⟩,
⟨2973,0x1ac9d37e6e84960e106c0324150071035015c060005,42,0xbbf97a31ad650f8a7c095512b2153c125879d05585fe01fc80d70a405668acc97c42c485fa4bf103090b30364895e159b25264a40947926c25f8544c7330895230448b00a386fd01c001bcbed15f5⟩,
⟨2197,0xd64e9bc4960e106c0324150071035015c060005,40,0x2efe5e8c6b5943e29f025484ac87c301600fe428e00680fde1e705ce95132bea391cb2597e92fc40c242cc0d9225c04af09499290251e49b097e0e66112a460891601470dfa038003797da⟩,
⟨2197,0x6b274de24b0708360150071035015c060005,18,0x1fc84550a385fc00b40b8f112a32fc97012bc252601bc93606fd245846080a380e0⟩,
⟨2197,0x3593a6f12583841b00a803881a80ae030,19,0xb983f7851c0f385f0075d8018002e2254184859821a449b097012bc00de48b00a380e0⟩,
⟨2197,0x1ac912583841b00a803881a80ae030,19,0x19c00b87ef0a403aec3cf17c7112a592cbf497e22fb40c242cc159b00de48b00a380e0⟩,
⟨2973,0x6b274df9ba12583841b00a904381c40d4057,37,0xfdf209c3fd8adf1332272442c878c8b8f1bf239980b4015d0a405890bf497e22fb432fc869156d28e64a4c037926c0dfa48b08c112fc01c0380471c8e472bea4e000a38017⟩,
⟨2334,0x6b274de24b08003841b60d80680324152087,11,0x2478ba897462e585df4bc00d6b1b244a40947926c⟩,
⟨2980,0x35939bb125827813809804801e40e206a02b814009e04d01b80c0040005,24,0x100a16a8c0084ff00be18a81188396073001ec04483f90a3803cc6ed15f52c2e5890bf497e22fb416609360e32⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2197,0x6b274de24b070836019208703881a80ae030,36,0x1ccc4de85d20c02188e50884ac94f129e653e0640891e21645f6886912e028e64af0949806f24d81bf4916118225f803807008e391c8e57d49c00147002e5f485ce8895⟩,
⟨2197,0x3593a6f12583841b008703881a80ae030,19,0xfe422a851c2fe005a05c78895197e4b8095e129300de49b037e922c2304051c0700017⟩,
⟨2197,0x1ac912583841b008703881a80ae030,38,0x6020c4900f60d58118808908c425642a7824b05580fe406b85202b325f1052717c7112a005cb0b96242fd25f88bed03090b304b8095e159b252601bc93606fd245846080a380e0⟩,
⟨2980,0x3593a6f12583e81c20d103881a80b402000c804401a005,6,0xa788c02171e01ec0b417d2⟩,
⟨2197,0xd64892c1c20d803881a80ae030,46,0x1ac85ee100a18a80f901f100002e90119822a0558320428e0a4d1ad65f1c1fc17c02ef63aec7520eb4112a585cbf497e22fb432fc184859821a436489499290251e49b094b12e0257801bc37e922c23044bf00a380e0⟩,
⟨2980,0xd64892c1c20d806481c40d4057,43,0x60304b20dda1d1a3964a54942212b23c28bd814f81fd842ac48f05031e325b30bf497e22fb438c8ab69293251e4bf07008e391c8e57d447b08eb23043a90c0b90d224d84e00c0c88952b3601bc0700147⟩,
⟨2197,0x6b244960e106c01c40d4057,31,0x18a827f85b30b5411001fc851c02d02e3c5d20b9d00303a904759819302e225465f859821a44b8095e159b252601bc93606fd245846080a380e0⟩,
⟨111,0x359224b07083600e2057,52,0x21744c9448a90a32f404cf89d1937b26f43f783ae07691240151c2a7824b1ccc034c0ae82ac002e0fe475d959914641418707885a1062291c44a92fc230448b00a386fd01c0566ca39806f1c72391cafa96242fd25f88bed03090b3043489360af5⟩,
⟨224,0x34de10107c834419209103881a80d0030,5,0xc471122468064097d2⟩,
⟨327,0x1b50d91e7fb34819a0c806301e80e806d03601aa0d006482e814009c04d826012208703880c0048018,26,0x6d703f72a5e20b870d8e8d00ee5fcc889081b222e0dd080910241e6013fc93697e92fc4434800b84651e221484be18523⟩,
⟨327,0x3593a6fcdd092c2020da06c03541920c005d02a014009104381c40d406102d0100060018,39,0x58047490890111e302c6011179028e5bc4b870f041e0e0380a8995721ccc04b83f007ef2f981dc451297c309f0148cbf117da0b3049b06be8e011c72391cafa80172fa45f107888e98⟩,
⟨1015,0xd37e5d82020fb07c83a01b40d806a83401920ba05b8244114087,16,0x2bc80fdca339468288257fca2a97a32f4a5d4cba78f0508ca3c44ab91425⟩,
⟨2197,0x1ac9d37892c2020fb06d03601920c0054024410e071035015c060019,38,0x6280c470d2a468064083f712a82894be0951302e61bc052997c31ccc1e7c3b8857d0ade5fe0afa96a62fd25f88bed0cbf21a42bd46be8d7000de005caaf8cca2fa44a109360e98⟩,
⟨1015,0x1ac9d37e6e849610107d83681b00c906002a012208703881a80ae030,48,0x14d81c4419e882e10061ce402c00631b4404dc14807010f8625501fb80e02a26399809707e00fde1dc4be48a252f86148427c0523112a3a60afa964b2fd25f88bed0cbf0b30434857a8d7d1ae001bc00b955f19945f10942126c⟩,
⟨2197,0xd3781e40e206a03401840b4029,2,0x3f00d78⟩,
⟨2973,0x6b274dfa40ce8892c39210007c83a01b40d806001c40d404001d00c0052005,27,0x29b0388833d105c200c6d1073900b0018c380813705202550511143c28a45e8cba997502e9e592cbf497e22fb45f243f7812e⟩,
⟨2980,0x359227e12583f419807103701a80c205002680c0052024,15,0x256438095261b443a4860c8d7a11362274b2596bf2fd25f88bed07ef⟩,
⟨2973,0xd64e9bf37424b08003681b00c906002e815009104381c40d406102d0100060018,34,0xc008083100621585d20e8d034030088cf8c472a743c1463a8f72173a544c7330895025c1fbc3b88a252f8613e029195f52fc45f682cc126c1afa005cbe90f11⟩,
⟨1015,0xd64e9bf37424b07d83681b00c906002a012208703881a80ae030,47,0x3a007468e921af235e834a8c501cec467c623953a1e0a31d47b917522f4450f04aa0959144a544c0b986f014a639983cf87710afa15bcbfc0b9d07ee3c44afa96a62fd25f88bed0cbf15ea35f46b8006f002e5f48942126c⟩,
⟨3377,0x1ac9cdd092c1800a804801c40d406102000c0030005,26,0x40183a400f409c41188088025c01843f7842008ba1dc41fc97c30a4213e029196172c965fa4bf117da0b3049b06be97c4⟩,
⟨3377,0x1ac9d37e6e84960c005402400e206a030815c060005,23,0x176c03c824704620ab022e83f92f821bc0be1877101a65fe069896172c485fa4bf117da0612166057a8d7d⟩,
⟨3378,0xda86c8c4ce1f807c83d01d00d803400c0052024,10,0xa2114551b885094380942212b2592cbf497e2⟩,
⟨327,0x6b274df9ba12583681b00c906002a010e071035015c060018,45,0xd1118921a4444e089118ec34c8bd197531e0a0380a8995721ccc225409707ef0dfa1dc40a38e982f862e7428f85232d4c5afcbf497e22fb432fc57a8d7d1c0238e472395f52abe332878883f71a62005c6b8006f⟩,
⟨327,0x3593a6fcdd092c1b40d8064830015008703881a80ae030,44,0x19803a4834a96011d305148bd197532ea05d3c7829425234631d84aa0959144a544c0b986f00356294ca3b0e660f3e1dc42be856f2ff0051c1fb8f112bea5a98bf497e22fb432fc57a8d7d1a62005c6b8006f⟩,
⟨327,0x1ac9d37e6e84960da06c030015008703881a80ae030,18,0xbe187710a460b50691822017342e3cbf50147197e0c242cc0af51afa35c00378017⟩,
⟨1015,0xe483ec1f20e806d03601820ba,10,0xa3414b3294e5148bd197a52ea65d40ba79461⟩,
⟨2973,0x66e84960c10508260122018,3,0x14748bd117d⟩,
⟨3377,0x8003e41e80e806d03601820ba0500244114040,5,0xaae2f425e7ca2b1461⟩,
⟨3382,0x3593a6fcdd092c1b40d806a832418209104381c40d406102d0100060029,35,0x34c8bd18c7607ee5d4c44d0f051d240380a5994b21d3034c45ce95132ae4399828f8895025c0b983f797e22fb40c242cc10d224d835f47008e391c8e57d400b8f11⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3386,0x1ac9d3783681b00d006483041740a004d824410e07903881a80c2057,39,0x42d08c9918f1e945c38b7e974f2ea8418c6011003025a37106d10cc414401c806668a0c036037686bc0cd32d985fa4bf117da197e43487190e011c72391cafa80172abe3328be90f11⟩,
⟨3398,0x1ac9d3783ec1b40d806803241820ba050026c12208703881a80c2057,8,0x1e0a0fdca898e661a745f68afa8f11⟩,
⟨3406,0x1ac913f092c19807903881a80c2057028013c09a030,13,0x152612b2224044909a61bb435e0afa96cc2fd25f88bed0e32⟩,
⟨3406,0x6b274de24b06d03601a20c906082e814009103881a80ae030,35,0x2a40446087a1d24306074694b329643a6069895132ae439986a70c501804311ca9d119f23403204afa96bf2fd25f88bed10d224d838c857a8d7000de557c66517d2⟩,
⟨3417,0x6a7449623107d03dc19209104381c40c2051,13,0x1d913a8276c79a1001284425646238c76189a006800b8f11⟩,
⟨3540,0x6d43647a00ce8888443a0f907b83a01aa0c905b82a010007d0388140060028,14,0x9958760262c20c870d889929863710a2094422d7e5fa4bf11572⟩,
⟨3540,0xd64e9bf3a39ba12583681b00c9054024410e071035015c060018,66,0xbf9808318081d5c624885b18b022886d881341b5c5718a0f14221ba822686ac94552f465e647490e8d2ea65d40ba794b329643a607820f051a62544ca3095721ccc351869d0d4e2f9a28c85ce851f09f05afcbf497e22fb41660869126c1afa380471c8e472bea005cbe90f111a6c051caaf8cca1ae001bc57a8cbf⟩,
⟨3544,0xe483ec1f20e806d036018209b,2,0x1fb9284⟩,
⟨1006,0x36a1ac9d37e7ff37424b07c83681b00d0064830412208703881600ae030,56,0x1086464c42d8f4a114430081f70a321828345437706ef0dfa319434a8d591bb017006600e921cac3a34a598e9828aa529ca2917a32e1c5d4cba8174f1e083c1478396a62d7e5b80bf497e20b3043489360d7d1ae001bcbe904651e2255c8aaf8cca28c2544cbed15f5⟩,
⟨3576,0xd64e9bc4960f906d03601a20c906082e812207103501600ae030,28,0x2f425158b858e9824da1a548bd117d0dfa3538b5317e92fc449b0ab9155f19945184a8997da2bea32046280c4723405f486b8006f⟩,
⟨1006,0x6b274df9d1cdd092c1b40d806482a012208703881a80ae030,31,0x256407911a30ddc4a106fc03ee1ccc15f42b78dd40f3a5890bf497e22fb449b06be8e011c72391cafa80171a6c051caaf8cca1ae001bc57a8cbf⟩,
⟨427,0x3593a6fcdd092c1b40d806482a012208703881a80ae030,27,0x34c4a8994b22ae639980d5857d1a8c3538291918328ec5f0c1f717da2bea32fc869126c15ea35f46b8006f002e557c6650147⟩,
⟨1006,0xd64e6e81c009003c81c40d4057,22,0x34a842008ba0fe46608521199a37686bc057d19a657d4b5316cc2fd25f88bed0cbf1c6435f46b817c4⟩,
⟨3382,0x34de1c808803a01b40d806a834019208702800c0040011,9,0x7b180408a8a5f82db1ffc3c1400b97d2⟩,
⟨3398,0x6b274df9ba12583e41b40d806a83401920c1054024010e0710350184060018,41,0x75a01461fb027a889a014002e47490e8d29663a60a5394522f465d4cba8174f1a6c108022e83f914645f0c290851f09f0148c72396172c625fa4bf1059824d835f400b97c428c2544cbed15f5⟩,
⟨3406,0x1b50d91e9bf37424b0e403a01b40d806a834019209004381840ae019,23,0x167804083f90048024c09a0c021b5c091ca5f94c316b20b6c7ff0f052c485fa4bf1059824d85f480698017⟩,
⟨3540,0x66e849611807d02400e206102b8144032005,7,0x3c8377895907f231d822e8d7d⟩,
⟨3576,0x337424b04c02400c2021,3,0xfe421006ef⟩,
⟨3762,0x6eaf53b9a408083ec1f20e006d03601aa0c906082e813006102b8140040018,15,0x4ac427f8c022f4e184860a14681d1a1a44a5994b21d305a98bf49572⟩,
⟨3872,0x6b27349976125826012008003881a80a003a01800a4040005,23,0x6e003d075207481f0c118889d04e204b805800610fde592cb5f83090b30006804483f92c2e5fa4bf117da⟩,
⟨3873,0xd64e9bf3a39760f607201da0e806c032415009004382000e206a02800e8060020,27,0x3bf816d93b0046236f803d08341c3a36881d288a21132386cb5f8e321c0238e472395f52fa402241fc96172fd25f88bed0017⟩,
⟨3985,0x7f02000fd07a03b01b80c1,2,0xa409488⟩,
⟨4042,0x1ac9d37e7472ec1fc0fd07b039010007d83d01d00e006d03601920c105d02a012008704001c40d405702800e8060020,18,0x1d28d0f017239cc7468f911e42345434896a61ae002241fc96172fd25f88bed0017⟩,
⟨4659,0xd4ee69045a0fd06c035419209800c004401a005,6,0x8ec11c609fe300803c807b⟩,
⟨4773,0x6b274de1fc0e404001fa0f407403601aa0cd0648304110087,8,0x2b7c54d88018f911dfc54bcbed15f5⟩,
⟨3762,0x6b274df9a407d83e41c00da06c03441920c105d02a013609004381c40d405701d00c0040018,55,0x46e499214141f223fecaa291dd29a056f8832906b2002459095282db046248cca440e8d1d2435e46bd0fca2ece5eb0bc417a52f465e88bd0179f2f4851587590dd82c2e5fa4bf10e32002e5f48ab9155f19945184a8997da2bea5f0c29183f90a4235f46b80c81⟩,
⟨4042,0x6b2737424b08083e41820a804801c40d406102800c0030005,26,0x5184f50eb4028005c8e8d1e4052c874c16172c625fa4bf117da1bf05f0c2918a320a3e13e02cc126c07f21484be20d7d⟩,
⟨3873,0x1ac9d37e6e84961fc0f607202000fa06c032415009004382000e206a02b8140060018,36,0x14613d43ad00a001723a34acf8d151e423c8034896172c625a98bf497e2002e544c73303ee2fb457d46fc17c30a4628c828f84f80b3049b01fc85212f8835f46b8006f⟩,
⟨3398,0x3593a6fcdd092c1b40d806482a010e071035015c060018,53,0x34f00c6300870d82312a5e3454a431233295452207468d791e425d48bd617882f465e88bd014561f943ac864083f91a8c148428f84f82c2e5a0cbf497e20b3049b000b97d22f8855c8aaf8cca28c2051ca898e6607dc5f68afa8df8035635f46b8006f⟩,
⟨3762,0x1babcdd092c3920f907403801b40d806082400e206102c015c032005,19,0x3300749069529663a60a290dd42f463760ba997502e9e5890b5317e924d851846fc0d7d⟩,
⟨3873,0x375610107c838018206102c015c0a0020,7,0x3300749069529663a60b5317e9⟩,
⟨5007,0xdd5ea744cc24b070034419208003081600ae020,15,0x3a3460a1526180453c06238c491d24314066006950d225a98bf48c81⟩,
⟨6122,0xd4e89984960ff07e834419204c,4,0x2a7453c06028c02⟩,
⟨6130,0x32ec110048014009a0300100064014005,4,0x46201ec15603f9⟩,
⟨6132,0x3593a6fcff892c39010007f83f41f60f906c03541a20c9060821c074036,24,0x285a5538aab8e76254a24a4a22943012aa28c8740128424d82564b9c17a42f585e80a2b14612a265f68afa9572⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨427,0x1ac9d37e6e84960da06c032415008703881a80ae030,70,0xa1992da22c8255494a952f14644ae0a550ab22fe81e74be18a522f825fc8bf50e8d1d2435e46bd138f2ece5eb0bd897432e645e88bd0179f2f4851587908c811a9c3ac84ac80f20ade5fe06a30df82a265184ab90e6607dc06acb0b96242fd25f88bed0cbf061216607190af51afa35c00378e011c72391cafa80172abe3328be90147⟩,
⟨3398,0x5e00f207603881a00c2058,2,0x6668d78⟩,
⟨327,0xd64e9bf37424b06d036015008703881a80ae030,51,0x2ab8bd0979f2950574869894b21ccc35185ce8dc42ae60fe45b00b6c1d1a148428f81920350348c0630bc217342e3c67101ab028e5f10b3b16cc2fd25f88bed03090b3043489360af51afa35c00378e011c72391cafa80172abe33286790cbf⟩,
⟨427,0x6a744960f907a03c81d00da06c032418209104381c40c2051,11,0x5154bd18d591bb05d4c7820c75190249b0a308f11⟩,
⟨3417,0x1babd3787241f20e806d036018207103501a00a0030,11,0x3a4844d14b31d30529ca2917a32ea65d40ba79461⟩,
⟨416,0xd64e9bc4960f907a03681b00c9060824410e0710350184060029,36,0x284454987fd8e921b88316062b0e1d1c402e9074697a20340515860100e0233e311ca9d0f051ee435640d58f112fc4380471c8e472fa41fbc097001728c2544cbed15f5⟩,
⟨2980,0x36a1b23d4e892c1f20e806d03601aa0c9060821c0e20680308144060029,14,0x6990c762f463760ba98ffe297e30086058c8124d804b800b9572⟩,
⟨6132,0x6d43647a6f0e403a01b40d806a834019208703881a0060029,16,0x25a28806010dae04fc52fca6182db1ffc3c14b2597e92fc45f480970017⟩,
⟨6137,0x6eaf4de10107c830410007103501a00a0030,4,0x1d242268a5994b2⟩,
⟨6138,0x3593a9d0fe070033410007e83d01c00da06082e817009b04001c40d406802b8140080030,24,0x25a63a48566888f0dfa49b46010691256e54bc68a8f912910391cb530d702abe332870d889c2d7e5fa4bf117da⟩,
⟨6138,0xd64e9bc1f20e006d03601a20c906082a013609004001c40d406802b8140080030,30,0x6238c5629e03688601089711205fe855917ac2e865cc8b8717a02f485158bfc889d2d7e5fa4bf10e322fa455c8aaf8cca28c2544cbed15f5⟩,
⟨6140,0x44821d0fe070033819a08003fc1fa0f406d03541820ba05c0280136040,7,0x49b495212d324fe2b345631488⟩,
⟨4773,0xd64e9bc4961fc0e404001fe0fd07a03a01b00d506883341920c104381a0060029,16,0x12b25fa83e18c2904fc3e4416d952f254a592cbf497e22fb45f480970017⟩,
⟨6142,0x24b088014009a0300148080022005,3,0x8a8161007b⟩,
⟨6143,0x6d4359221d07f83e41d00e406783180e206802680c0052005,15,0x4dc3aa8a20268604b4aa295d61b5c56f8afa964b2fd25f88bed012e⟩,
⟨416,0xd64e9bc4960da06c032415008703881a80ae030,60,0x129025483808f141fc6368883594c31b7c5ffc8008c0222c84a94bb397ac2e705e88bd0179f2f483a3474914561af235e874c17fa2fe835645d201a02a26592cbf497e224d838c87008e391c8e57d4be907ef025c005cab9155f1994518473307e20f3832fc6b8006f2fb42b640a38af5⟩,
⟨327,0x6b274de24b06d036015008703881a80ae030,13,0x22005a82e685c781a00fde1e700a38cbf061216606b8006f⟩,
⟨416,0x1ac9d37e6e8496231070032415208003c81c40d4057,18,0x84a0a220a3e0fb85060dda0afa5f6865f90d224d838c86be8d701c0238e472395f5⟩,
⟨2980,0x1ac9d37e6e84960da06c032415208703881a80ae051,41,0x11c223b2519c82712841fbe31d8a0f14221df257fc9ca13812ae4605873301a02f465e94bcc94bf2e585d48ba9974f18043c1063a8c0b18e83204bed15f524d835c0037955f19945f4878c8503⟩,
⟨416,0x6b274df9ba12583601aa0c9054821c0f2071035015c0a0030,23,0x4194baa0e1d034022900d80dda1af05afcbf497e22fb438c86b8006f1c0238e472395f5002e5f4878c8503⟩,
⟨3417,0x35939ba125838017609804001780b4050,9,0x56f0d2a147c37716a62fd25f88bed0d70⟩,
⟨4773,0x3593a6fcdd092c1b40d8068032418008703881a80ae030,75,0x1dc417007a09ea0fe440186550a42141c27c11fc0ade076434a914c10b837e085a10941ab24c948270dae1fbe400cae30cc0283c3a4877c960127284e10bd197991d305c08b9617522ea65d3c7f718161e083c14b5317e92fc432fc2cc10d224d838c857a8d7d1ae001bc7008e391c8e57d400d00171e32140cbe21572270239980d00ba42abe3328bed0147⟩,
⟨224,0xd64e9bf37424b07c83801b40d806a83441920a904882000e206a02f01680a0030,33,0x131a29864c9c6d70db11c36228862c0e9201c051189c897a421283564b5f97e92fc45f68869126c1afa35c07008e391c8e57d428195722702311c8d017d2⟩,
⟨224,0xd64e9bf37424b07c83681b00d106482a4122071035015c0a0030,42,0xa1792c528444a102e812822f625dd8a9310942f3e3a34749139128ac35e46bd0e9801c03140623953a233e4680bf117da197e1660869126c1ae001bc7008e391c8e57d4be905032ae4557c6651381⟩,
⟨6132,0x1ac9d3784041f20d106482000fe07103501a00a0030,8,0x29e03008623888f11225f6872397d2⟩,
⟨6138,0x6b274de1c807e83d01b00cd06482e0152087,9,0xff32a6c56f88018efe2fb457d478c8503⟩,
⟨6143,0x1a40cfe84d816c07601f00e0064016,2,0x2610954⟩,
⟨6148,0x6d43647a9dd20674737424b07f03e41d00e006d03581980c9060024010e08003b01c40d206102f01740a004001800a0030016,47,0x51089a317ff18702f706e20a16121e0d206e40e20016e20b08008a8010061d8c6238063073e028c1cb0655046213d403d860918045960b4196e01d2413e02cc126c2f920ed804483f90a425f10b0b97e92fc437e06be8017⟩,
⟨6151,0x6d43593a6f0e403d01b00cd06482e015208704001c40a0030,13,0xe1711443a3470e97fa1dfc5afcbf497e22fb45f4878c8503⟩,
⟨6132,0xd64e9bf37424b08083f81b40d8064830010e08003881a80ae030,62,0x8ec904e23805cb0ba817540ec6601c1cc0c4729e052fcc0217f401120fe451285210a0e13e02770cbe0ade356434a8cc01d24585c65f859824d82bd47008e391c8e57d400b97d20ffc3c6428197c42ae44e0468a86911bf003809528e660340557c6650ba4028e35f46b8006f2d4c5fa4bf117da⟩,
⟨6148,0x1b50d64e9bc1f80f907a03801b00c906002a410e08003881740a0030,13,0x180718045d4860a13841d1a5f88bed0e321ae05f482819381⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6132,0x6b274df9ba12584041b40d8064830010e08003881a80ae030,25,0x16012fe860103488df801c04a946be8d702d4c5fa4bf115721ccc0680aaf8cca2fb42e900a38e011c72391cafa806f⟩,
⟨6132,0x3593a6fcdd092c1b40d8064830010e08003881a80ae030,48,0x276052049929331209c3f7cadf106b20024590c0397672ea45eb0bc417a22f405140a2b17f43008345434896a62fd25f887190e011c72391cafa8f190a0655c89c08df801c04a9473301a02abe3328bed0ba4028e35f46b8006f⟩,
⟨4773,0x1ac9d37e6e84960da06c032418008703881a80ae030,37,0x13472a8a57587ef95be20d640048b217fa2ece5d48bd10e8d1d2451586bc8d7a1d305fd007012a52bea5f887190d7000de3c642819572270239980d00ba42abe3328bed0147⟩,
⟨6132,0x36a1ac9d37e6e849610107c83681b00c906082a410e080038815c0a0030,41,0x10b02ea23fb883414f01d1e5088a210c4718924e5062c0e1d1b8842c845108991ab2385c6600e8d1d2452c8a5996bf2fd25f88bed0cbf21a449b06be8d7000de5f4878c85032ae4557c6651381⟩,
⟨224,0x1ac9d37e6e849610006d036019208703881a80ae030,31,0x45602e812ad2e4042c8070139128ac6058c05859821a449b06be8d7000de380471c8e472bea140cab913811ccc06805d2155f19945f680a392a5⟩,
⟨224,0xd64e9bf37424b06d036019208703881a80ae030,15,0x5fd074c00e0254a39980d00ba42fb4380471c8e472bea557c6650147⟩,
⟨416,0x6b274df9bb06c03541920c1054826c10e07903881a80c2057,34,0x858093921565ce0ba8975420ca400c6e20cc41cac254866689a6036037686bc0cd32d985fa4bf117da197e43487190e011c72391cafa80172fa43c642819380⟩,
⟨2980,0x6a744960f907a03c81d00da06c03241820a904381c40c2051,14,0x77c9422272831d8bd1972c1bb05d4cba78f0418ea32049360f19⟩,
⟨4773,0xdebe9bf37627e12583e41dc0e807383681b00d0064830415208703e81b006002e,14,0x60217ef284420147fe076e1bb05d3c7f70f0524d8005c3ff0f19⟩,
⟨4773,0x3593a6fcdd892c2020f907a03681b00c906082a410e08003881a80c2030,37,0x8050b7c5fbc60a0c0229e04a946238c491b78316042d8e201b88368845108991c2e3a3474914b229665afcb6c97e92fc45f682cc0e011c72391c00b93801748140cbe915f5⟩,
⟨6132,0x6b274de24b08003d01c00da06c03241820a904c021c0f006a,23,0x45608c585d0255a5c8077890b227225140a2b180b0b3043489360e011c72391cafa8f190a064e0073317da⟩,
⟨224,0x6b274de24b06d036019208703881a80ae030,17,0x12a51d305fd0ab90e6603402b6407017da24d82bd46be8d7000de557c6650147⟩,
⟨4773,0x3593a6fcdd092c1c00da0640238100071035015c060005,47,0x403c88312af23b0469468a84ff18041bf463285ac110c04a0b5316bf2abe332816d82201d1a06a46790b6b188e2d70be90da216c00648b3b17e92fc45f681fc85212f88348c5cd03090b3035f40630bc2197e2e885c78d70⟩,
⟨6148,0x35920f907a03a01ce0e406c033c18c0b805302040e2061,11,0x4d0caa295d62f3e3a48a2b0d7a1d3057d4bf117da⟩,
⟨224,0x3593a6f12583681b008703881a80ae030,67,0x3cd06fc12a510e616cc1dc963e2d36179c63285ac0d1a2218444088730084e047ef8dbe1bf239986e20da2188e3518ab98b6b16c02d705b60b711d1a06480d48d23018c2f085d10b9a171e03800a397d22cec5a98b5f96cc2fd25f88bed0ca124d80c242cc0af51afa35c00378e011c72391cafa80172abe33286790cbf⟩,
⟨327,0x3593a6e125838019208703c81c40d4057,36,0x158e3d5c7921430232e254c56d079e2f86142474907cd1444147c29183ee197628404d30dda1af015f466995f52d985fa4bf117da197e43489360e3215ea35f46b817c7⟩,
⟨425,0x6b274dc0c005402600e206a02000c0014005,12,0xd01e7c29197cb2f862b6c56d0e472c965fa4bf117da⟩,
⟨6151,0x1ac90e403a01b00d50680324110087,7,0x56f8a6190031ffc41a4bed15f5⟩,
⟨3544,0x1ac9d37092c3920f907a03a01b40d806082a00e206a0308144060005,17,0x7ef1a6404b83cf017312b231d8bd18dd82ea65f689360d7d1c0238e472395f5⟩,
⟨6158,0x3593a6ecbb82a013007103500c0014005,12,0xf3c01a0be185212f82391cb2597e92fc45f68be217c7⟩,
⟨3544,0xd64e9b84960f906d03601aa0c906082a010e07103501840a2030,16,0x300e0fd46ec045d1902434893615722a265f68afa980e002e35f41848598⟩,
⟨6159,0x1ac907e02000fe07103501a00a0030,8,0x1b44373044b889d2d7e5fa4bf117da⟩,
⟨6160,0x359224b06d03601a00c9054022010e08003881a80ae030,39,0x15bc79085180de01e783f6180f1d2452cca5394522f465d4cba8174f2e10601c7820e472fc432fca8995f528c237600d480171afa2bd418485981ccc051cbed00e02abe33286b8006f⟩,
⟨4042,0x6b2737424b08083e41c00c105402400e206a02b8140060005,9,0x56f1e423f28bf117da197e37e06be8d70⟩,
⟨6165,0x88443a17008003f41f20f407383701920c105d02a012808704001c40a0030,11,0x3ff0a078e20236a22889920e1b1f225220a3097ac⟩,
⟨6160,0x1ac912583681b00d006482a010e08003881a80ae030,61,0xffc122805cc5298e200f3e1e7845107ec1b6e225c74698151b5c56f8a6191dd1ffc2ac8ba917432e645e88bd0179f2f4851587e50d150d2237e078898102d4c5afcbf497e21c64380471c8e472f8e55c8a8995f528c237600d480171afa2bd418485981ccc051cbed00e02abe33286b8006f⟩,
⟨4042,0xd64e9b849610107c83801a20c905402000e206a02b8140060005,24,0x2e625643cf0e8f0fd854e8c07919f23403a347490fca296452cc72397e22fb45f1c0d48d7d1ae02bd41848598⟩,
⟨6165,0x2c010007e83e41e80ec07403801b40d8060826c122080030815c0a0040,13,0x6fd0d2234c468a92841f22521886917ac2f405158a309488⟩,
⟨6166,0x6b274dc24b10e83e41920a804382000e206c03501840a0030,20,0x2e61d983cf0ffc1c401fb06e208a211382264b5f97e92fc45f686be8e011c72391cafa8017⟩,
⟨6165,0x1b50d91892c2000f907403801b40d806a83441920c104882000e206d030815c0a0040,26,0x698917a255a4a748e191d92630530c6d70db71d1a60548cf96a62fd25f88869126c2f445e8cbb897a028ac5184ab90e1b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨4042,0xd64892c1b40d806482a010e08003881a80ae030,48,0x23b2470c98c14c31b5c36dc7468f911a2a1a446fc18151c366058bd617a32f445e80bcf94561f946040b5317e92fc4380471c8e472f8e55c8a8995f528c237600d480171afa2bd418485981ccc051cbed00e02abe33286b8006f⟩,
⟨6160,0x1ac912584001fe0fd07c83601aa0c9060824410e040,23,0x2b348c0943015a85088a93119f2a74601c7b90f112f425220ba197a42ea45e88a2b14612a265f68afa9572⟩,
⟨6165,0x1ac9cbb03e41c00d806a83401920c1048021c1020710280100060020,44,0x15a82f98a9d007b277c3a00c020231276056f8a550f911e300b6c84514c329a0601c7ff17fb2c2e5fa471900171d2435e87468d791ae05f88bd097882f585e80ba917a228ac3a60a3095132fb457d4ab903f9⟩,
⟨6166,0x35921fc0e404001fa0f407403601aa0cd0648304110087,9,0x15be2a6c400c7c890652a5e52fcbed15f5⟩,
⟨6148,0x6b241f20e006c03541a20c906082e8150090044021c102071,33,0x11b528284c907f10f91300856f88ee94d020d641948009164302c38c8bd214881d1a35e46b817e22f585e80ba917672f44515874c14612a265f68afa9572⟩,
⟨6166,0x3593a6e125870033410006d03041780ba05c027013007103500c0038005,17,0x7a12f8601a096785f009fe49b4723964b2fd25f88bed126c06121660be217c7⟩,
⟨3544,0x6b244960da06c032415008703881a80ae030,59,0x470c93991d8302c01e4118908b05b66010c0a97fc15640fe46fc18102f585d0cb9917142e1c5220bd097a32f405e7cbd20e8d1d2451586bc8d7a1d303f286ec180e28c206a4b0b97e92fc449b018485981c642bd46be8d70002e5f1cab9155f1994544c733014701c001bcbed15f5⟩,
⟨4042,0x1a6e07c83a01b40d8064830015208703881840a2040,9,0xab507f23fb822e8c8115b85f04be18ada⟩,
⟨2141,0x1b50d64e7401f20e006d032416e0a904382000e205802b814006c030,20,0x25a218ac749064c19801a5442e96a62fd25f88ab9155f1994544cbed15f527021bc06be8d70⟩,
⟨2141,0x36a1ac9d37092c1b40d8064830015208703c01c40ae030,35,0x4c9493f8927209c5e7c72c939128a0515874c085d1f943f782b789570a0e05cc56d8ada197e49b057a8d7d1ae001bc00b95722abe3328a8995f51e324e0473317da⟩,
⟨6140,0x1a6e12583e41d00da06c03241820a904381c40c2051,9,0x13a907f24d949b183d81fdc117464087fe⟩,
⟨6165,0xda86b244960f906d03601aa0c906082a412208704001c40a0030,33,0x8991c36371084a94c328845104a110e8f1d1a3a48a5914b3288e54e8a28172c2e4e467c8d00fec1fdc462cb5f97e92fc4434893615722a265f68afa9381⟩,
⟨6166,0x3593a6e12584041f20e006082400e205d02b8140060005,25,0x80c0172028c32a83f909ea148429186120ade3a3479094b22c2e5fa4bf117da197e166093617c41bf05f1c6be8d70⟩,
⟨6140,0x6b244960da06c032410e08003881a80ae030,43,0x45602e812ad21605c8077897a127225140a2b180b302c1a446fc18152d4c5fa4bf1059821a449b06be80172f8e55c8aaf8cca1e324e04bfe085d1c0238e47238dd82a2657d473301472fb403806b8006f⟩,
⟨2141,0x359224b06d036019208703881a80ae030,42,0x8ac05d0255a42c0c0817201de25e847468e9227225140a2b180b1af235e874c17fc10ba4e0478c8dd82a2655c873301472fc45f682cc10d224d82bd46be8d7000de380471c8e472bea557c66500e0⟩,
⟨3544,0xd64e9b815007903881a80c205a,11,0x1e78be187cd0a4628406bc057d2fb457d47190d7d⟩,
⟨6140,0x6f5f4dc24b07f03f01b40c806082a012208804381f40e20680308144060021,29,0x6304fc1c4c3e1815a12b231d8a3417a52df0409079a0c47025c2e388cb879e2f941bb837806fd2c9638c86be80172f8e32046268b9a⟩,
⟨6165,0xd37092c2500c105d02c413009103400c0020005,7,0x148cbe18067232e0f601848598⟩,
⟨6172,0xdebe9b84960fe07e03681900c105d02a012208804381f40e20680308144060018,30,0x31827e0e261f0c0ad095918ec51a0bd296f820483cd0623812e171c1e78be517c3173a148c71917c7190231345cd181508ba005c6be964b⟩,
⟨6174,0xd64892c1c008003f81f40e20570288080032005,17,0xe7a18ec31c04ac869901e415bcb1216a62fd25f88bed0cbf189231346600d70⟩,
⟨6140,0x6b274dc24b07f03f01c00da0640304150091044021c100071034015c0a2030,13,0x181c0a3e6078bfe17e91afa35c000b97c71d243a34bf117da⟩,
⟨6172,0x6f5f4dc24b05402000fe07d03881a00c20510180084010005,15,0x31d873d095914ba1f0c5100a1604fc04b83cf06d80de0592cb6c8d7d⟩,
⟨6172,0x3593a6e12584041f20e006d03201820a8048821c100071034015c0a2030,25,0xe7a17cc31d84ac87c304fc04b8280181e30380b6cbfe0e8d1d2452c8a59964b2fd25f88bed0017181631246268d70⟩,
⟨6175,0x69b849610006d03401820bc05c02c0130091044021c080018,10,0x28a16fc2e125d08b9f0ac82f862e7429197c7⟩,
⟨6176,0x1ac9d37092c2000da06803201780b805802a0130091044021c0e206a0260120080030,20,0x2df83b30ba10c0215902e388c187a00f3c01a0c0f8e472c965fa4bf117da0352005c1848598⟩,
⟨6165,0x69b849612806082c413009103400c0020005,7,0x147c033981507b00c242cc17c7⟩,
⟨6177,0xd64e6e849610007e83e41d20da06c03541900c105d02c01300910260120080018,23,0x3e44ae7952f2ba43008a2d97ac171c5e84b9f97ca158c2b20be18b9d0a465f6871c8e472bea55c8a309488⟩,
⟨6177,0x6b274dc24b08003f41d20da06c03201740b0054029812c09103881a80ae04c02400c0010005,46,0xa691441128c4bbca9792d02e7c3008563095414624b3c5c7118302e6294c31587a00f3e1e78123806801a6608472396242c965fa4bf117c72ae4557c66514611ccc376065f97da291006a46be8d7000de2bd41848598⟩,
⟨6178,0x3593a6e12582ec15009803881a8060005,13,0x680f32147c9df93dd1c8e592cbf497e22fb40c242cc17c7⟩,
⟨6177,0x359224b08003f41d20da06c03401600a8048821c0e206a02b8130090030,22,0xc108f181e280b6cc10148810ba51847330dd8197e5f680d48af506121660c1100e0002e35f46b8006f⟩,
⟨6141,0x1ac9d37092c2000da06c030417a09804881f40f007103500c0030005,17,0x17fd025c2050be184ff30122e7427c05232fd25f88bed059824d85f10be392ae⟩,
⟨6179,0x6b244960fc06d036015008804382000e206a034015c0a2030,44,0x158a2550518918302e6294c3cf879e00d05ff4c1017fc1c8e55c8aaf8cca28c260886408c0b173460707330dd8197e2174c0a83f9301c11740d48af50612166007000171afa35c0037964b2fd23a34bf117da⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6141,0x3593a6e12584001f80f406d03601820ba04881e00e206a03401840a20400180060010005,30,0x63b146812b25e9456287c32e7c0a4413f012e15905f0cbfe9809173a13e0291859824d85f1ca308e66302a11746be964b2fd23a34bf117da⟩,
⟨6141,0x1ac912583a41b40d8054021c100071035015c0a2030,49,0x4ef0d3208fc30906f00bb61e78123806801a615bcbfe82db30463a34c10981530380fe45cd0c0b08ba320472396242c965a98bf497e210ba06a457a980e06121660ab90e661bb032fcbed155f1994608807000171afa35c00378de6⟩,
⟨6177,0x359210107c830410007103501a00a0030,6,0xc078e92296452ccbf117da⟩,
⟨6153,0x1ac9d37092c2000f407483681b00c105d026012207803881bc0da06a02000c0030005,27,0x2b144a98e920e0237306e017a1025c2b18be19809173a148c7008e391c8e57d4be394611ccc60542328de62c965fa4bf117da⟩,
⟨6153,0x6b274dc24b07483681b00a804882000e206a02b8140060005,42,0x7490ac51980255034a8a31230605cc3780a530f3e1e78034056f301260542328e472c965a98ab9155f1994608844e089d2d7e5fa4bf118211bcc39986ec0cbf2fb406a46be8d7000de2bd41848598⟩,
⟨6179,0x36a1b2312584001fa0f907a03a41b00c103881bc0da05d,18,0x60b952617ca5088a228c491d2431586e60dc028b65e84bd68f912fc4518470d8d15⟩,
⟨6141,0xd64892c1d20da06c02a010e08003881a80ae030,49,0x79e015e05cc4ac8be6189231586d10d0f112e224074698230d220fe46fc18093042227444e17fd1bcc592cb5316bf2fd25f887008e391c8e57d4be381a915ea603800b8d7d06121660ab90e661bb003806b8006f197e5f68aaf8cca⟩,
⟨6153,0x6b274dc24b08083801b40c8054021c100071035015c0a2030,27,0x607829186f02f861e783f60e8d1d246070a5914b31c8e5f880d48af51ccc376065f97da07f21174c0700171afa35c01848598⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<97 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xf0600403b807600ea01d0039807200e201c0037180e035201b40360d23300a01ac035006900d0019c03300652fe422a4032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144c000050009e0138026804c009601280248048008e01180228044008601080208040 else 0x16c02d405a00b3016402c405800af015c02b405600ab015402a405417fe014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c302a02280448088010e0218042808401060208040808000fe01f803e807c00f601e803c9233)) else (if page<4 then 0x1ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c30184030406000bf017c02f405e00bb017402e405c00b7 else (if page<5 then 0x26004bc097012d025804ac095012902ba04a00938126024a0490091812202425fc0090011f023c3c8008e811c0236046808c8118022e045808a81141d643750089811202220440087810e021a606c085810a021204200838106020a041008181020202040007f80fe01fa03f007d80fa01f2607807c0168 else 0x2dc05b40b6016b02d42224c110169254a60580b3816602ca05900b1816202c20580455815c02b605680ac81582fde055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a50149029022500a301450288050c0a10141028004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131))) else (if page<9 then (if page<7 then 0x35a06b00d501a8034e30d40d31806034a06900d181a20342067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d031860340c5818a031206200c38186030a06100c18182030206000bf817e02fa05f00bd817a02f2298c0bc017702ec05d40ba017302e405c40b8016f else (if page<8 then 0x3dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c00d781ae else 0x45a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a085010982120422604c108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef)) else (if page<10 then 0x4da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e else (if page<11 then 0x55a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e else 0x5d80bac17502e905d0356817382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae)))) else (if page<18 then (if page<15 then (if page<13 then 0x6580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed else (if page<14 then 0x6d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a097f306800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d else 0x7560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c)) else (if page<16 then 0x7d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f7404583dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac else (if page<17 then 0x85810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c69b0416082a1050209841208221040207840e081a1030205840a081210202038406080a10102018402080210001ff83fe07fa60501fe03fb07f40fe41fc03f607ea0fd01f983f207e00fbc1f683eb else 0x8d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b08941124224044730301118222844402be110c2210441088010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d))) else (if page<21 then (if page<19 then 0x95412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b else (if page<20 then 0x9d213a027384e609ca139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026397ff098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab else 0xa4e149829285240a46148829085200a3e147828e851c0a362e7428d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c2850509303e141c28305050a083ff408605020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea)) else (if page<22 then 0xaca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e302415342a6054b0a9415242a405472ff015182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a82948528 else (if page<23 then 0xb48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d1a9c15b02b5856a0ad215a02b38566 else 0xbc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e088a50b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a5))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xc46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e4 else (if page<26 then 0xcc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e18983128624 else 0xd421a8034f869e0d3a1a7034d869a0d324e3c34c06970d2c1a5434a06930d241a4479086900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce19983328664)) else (if page<28 then 0xdc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a2 else (if page<29 then 0xe3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287041a641c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac6fc06ea0dd21ba037386e60dca1b9037186e2 else 0xebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c883908720))) else (if page<33 then (if page<31 then 0xf3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b08760 else (if page<32 then 0xfbc1f74c0107dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a0 else 0x1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c4010801100060743ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f8044a87df)) else (if page<34 then 0x10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d else (if page<35 then 0x11366084bfc980f1134226444c0897112c224c44908911120223c447088d1118222c4450888110e600c44308851108220c4410881110021fc43f087d10f821ecc10087a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e else 0x11aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c22fdc0fc446088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0198c22bc45708ad115822a845408a7114c038042e97fd30126070bfe08a41146228845088a0113e227844e889c)))) else (if page<42 then (if page<39 then (if page<37 then 0x122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec302e606447588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d6 else (if page<38 then 0x12a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48e891c1236246848c8918122e245848a8914 else 0x1328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab0955)) else (if page<40 then 0x13a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb0995 else (if page<41 then 0x142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d451409f4301827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d5 else 0x14a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13))) else (if page<45 then (if page<43 then 0x15282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c829885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a54 else (if page<44 then 0x15985fc45658aca15922b205638ac6158a2b10561980815842b045600abf30342af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab86988aad15582aac5550aa915506040bfb8aa7154c2a945520aa315442a84550015e153e2a7854e8a9c15362a6854c8a98152e3f2854b0a95 else 0x16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd)) else (if page<46 then 0x16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d else (if page<47 then 0x17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d else 0x179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d18ba217422e805cf8b9e17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d)))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then 0x1818302c6050c091810301c6030c051808300c6010c012fd430005ff8bfe17fa2ff05fd8bfa2fea2fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf else (if page<50 then 0x189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186830cc6190c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d else 0x191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec2e900d58c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330d5918ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e)) else (if page<52 then 0x302214201f70147198a331066181a01a7433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b else (if page<53 then 0x1a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768dd819d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1a8c33306658cca19923320663806f else 0x1a90351c6a28d441a8635086a08d401a7e34f869e8d3c1a7634e46610d381a6e34d469a0d331a6034bc6970d2d1a5834ac6950d291a50349c6930d251a4834886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d04))) else (if page<57 then (if page<55 then 0x1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b2fec35606ab8d561aaa35506a98d521aa235406a78d4d1a98352c6a50d49 else (if page<56 then 0x1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b else 0x1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf6602c6fd17f41bf237dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bae37586ea8dd31ba437446e80dcf1b9c37346e60dcb)) else (if page<58 then 0x1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c60107168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c else (if page<59 then 0x1d123a207438e861d0a3a107418e821d023a0073f97ed1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b else 0x1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a)))) else (if page<66 then (if page<63 then (if page<61 then 0x1e123c207838f061e0a3c1078198071e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb else (if page<62 then 0x1e943d247a40f471e8c3d147a20f431e843d047a00f3f2ad23cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c8878f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a else 0x1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b)) else (if page<64 then 0x1f963f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d403ec1f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c80f8f1f1c3e347c60f8b else (if page<65 then 0x2010401cc051006200a40108019002200240007ff8ffe2ff63ff07fd8ffa1ff23fe07fb8ff6123c3fd47fa17fa1fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc else 0x2090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c8051009))) else (if page<69 then (if page<67 then 0x2110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c8251049 else (if page<68 then 0x2190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c8451089 else 0x2210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c9)) else (if page<70 then 0x2290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c8851109 else (if page<71 then 0x2310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a51149 else 0x2390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c51189))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then 0x2410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c9 else (if page<74 then 0x249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c9051209 else 0x25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a)) else (if page<76 then 0x25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a else (if page<77 then 0x26104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f103625fac97812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb else 0x26904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c9851309))) else (if page<81 then (if page<79 then 0x27104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a51349 else (if page<80 then 0x278e4f189e293c427864f089e093c0277e4ef89de93bc2fd84eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e38281938d27184e2c9c51389 else 0x280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8)) else (if page<82 then 0x288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408 else (if page<83 then 0x290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146707ee5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448 else 0x298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa1f2252a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487)))) else (if page<90 then (if page<87 then (if page<85 then 0x2a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6 else (if page<86 then 0x2a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a839506 else 0x2b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa39546)) else (if page<88 then 0x2b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac41587 else (if page<89 then 0x2c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c7 else 0x2c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b041607))) else (if page<93 then (if page<91 then 0x2d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b241647 else (if page<92 then 0x2d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b441687 else 0x2e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c7)) else (if page<95 then (if page<94 then 0x2e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b841707 else 0x2f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba41747) else (if page<96 then 0x2f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc41787 else 0x5fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c7))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 35, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6179) : wantedMask i=outRhs i := by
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
          · by_cases hh95 : i<6080
            · by_cases hh94 : i<6016
              · have h := outPg5952 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases hh96 : i<6144
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6122, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank37076) j)) : ∀ i<6179, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
