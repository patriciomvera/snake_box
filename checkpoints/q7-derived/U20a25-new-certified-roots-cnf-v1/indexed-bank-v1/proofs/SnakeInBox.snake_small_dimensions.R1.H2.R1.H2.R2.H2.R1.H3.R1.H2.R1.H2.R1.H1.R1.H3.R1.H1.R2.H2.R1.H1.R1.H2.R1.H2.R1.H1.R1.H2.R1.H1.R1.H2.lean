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
    let pair : Nat × Nat := if page<97 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1c0201807040302b301c02019061106022eef02bb780840110f1008100a022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0907025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,525) else (if page<2 then (0x3db2fb103a3105420060334d807021801021d0309180a0236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010131b8374009411f2e07025b01f731cf1027073a07035b33ae181027072a10260902318a018008391f1816070202a101a91632010710031309025a33fe07100a050534df0211070730060301b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c10e1118040430e6018040031d10070f080202e801f9328507130e19100f090301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce121001070741090232a701de02110707053c08023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d031503050900,553) else (0x1af08093f040331c61b213807180818080301c0270a0e040301af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201f008070315050203f131f9041f0e2f4010080201c304190304019d5b30e672020c2f180f0a100b0301ef381801a807211718080433b62f091728034620080502bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b0220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0042510030c060130a302a3671019072938200b0a012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c310180070408050c00,542))) else (if page<4 then (0x1b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a080230a302a3473907091f113818130b0101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c0c050700,589) else (if page<5 then (0x32a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f07012eef02b33d4308172207032d5a01b52eef02eb1830180f0713370c02319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091806045a30a403ad0204081f07130707190c034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c1711080402a52e2eab03b308100f071a160a0b045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b09180318090133e9600711070d04072e160a01039538040612030315080104872eea1c03a90188050203f12eef018201d01108060217311f1009013e0f022eef02b31e6a1f100a0638090231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070202b3371029172613011f090336d7070819010e111f080201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120232e002ce01840806140e19080301f82f8602cc023520370702111f08170d0233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac09760302021107032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060330fe02eb6001020c1a06310903019f3002045a30a402d10189071011290714050b00,675) else (0x31b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090130fe03d2080702110e182c09015b30a30390131027073a080201f730cf018010313706025a01b52eef02eb06123a0e0f0713270c025b30a302ca08191f311f140607200c023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070231e128120e441c18070204872f8503b318072216070333c6280f0622081107025b019d31d020204808070a091d0a0c0231f320700303049d2eef02f0431828011609080a0231e12820441c11072b0801028f021d11020a0229080101805b150c030917070236da111f1d0328060130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d08072005021f01402830050332f003a641071424060331b87a064017050301b728081804023485120807110f060201c11e02042e33e776060417060401ef010801bd2001b608120807120e09022ed902a30190081708093808032d01b430a44f01fc251a4808070211270d0301da071f030403050202021b060401d603050210080719080332fd28580827050433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a070106240801018701c92f2fd501fc03091834401f080415230f012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f008072406022020050300,628)))) else (if page<9 then (if page<7 then (0x318601800c1304032ef1029544201807030c0d1c5c0b015b018631ad01f0030c090810201f17011807551001018732a701804b0c0702070a520a0102ba33bd14532450060132d16b04086a1b4b070133a31812025a1804084909012d34b60470111b060236da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34b2042054111f070235aa07010502041d070235a60b010705050301e131802d01f00e0a07270a260d0b0802031c100233a34c030c1018060202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070230fe03cb07030634cc04080713050331bd0198481f050438380808010e0c0201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802022d31fa02ac090c1b246008031c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e3721070230a302b33740091f081a1709025a01b52eef02ea402806075a30a402ea40091f08071011093b0c012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640170a32050800,650) else (if page<8 then (0x3e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d026507012d018633c80c044c0809630901018701e132f6106c0c0b610801048931e1042d2f5c050700,484) else (0x1b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e601804020101405070104070200,417))) else (if page<10 then (0x35ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b623182007180602019c2f8502bb01c00f210603049c442eac03912218012f0f050c0b04019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c0304050804080d00,654) else (if page<11 then (0x18010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d201818080800,515) else (0x1b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a015b32f5107e3b050333ef0f071208071917080230a403e102380710060234f20e1118040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a080101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030104822002023808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d031c0207060236cc4d1f0203040d0701083802022020020204a201036201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d0502400103200402020202040301201f020231e8470204300103610104100f0202380701090400,398))))) else (if page<18 then (if page<15 then (if page<13 then (0x2d358d5b045c41060401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d010202033030080131f3120e3e3a260601032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f38018621050536ef1008070811060336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050430bf02b71001a80a07071f0a0900,448) else (if page<14 then (0x4001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06023486019132033905035b651b1014050335ea045c410309080c0800,437) else (0x10010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c06084137090601200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b0d0700,419))) else (if page<16 then (0x1e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060102e8019f2f8502ea0c3d1f08061301260c0330e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a203043180202071040201b5442eab02d2070a07090f1918116f0d022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c0301018001032008380f0400,505) else (if page<17 then (0x19d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030332a2374003021030020230b801c00197030320200202200103101010030101e230fe02ca0709111f48180702380c0233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050431a701b8280e02030507423720100c0233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a12020408090101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a015a01f930fd110707110f0a15140b022eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e100c00,525) else (0x402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d03032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad03052f8603a30a022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100818110400,429)))) else (if page<21 then (if page<19 then (0x1c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c01028f432eac03b3370a1f1804080a0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d0205170705140c00,462) else (if page<20 then (0x4040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c03012108014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b2210703160700,446) else (0x31df403a400602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01a201a93f05130d07032eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b917390503019d2f8601b10a01b60a2010080709016f0d01121b53030101b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030230a302cb260a0f05040818070901470d0232a73831030202ea40092d2b2806012eef029501801e170b1f1604061f0b01019d2f8603a3077005022eac03a31003042eef02ea211f09274019080130a3028b01a8181f200907032f85028b43250b370e083f030608180d0130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066120170600,538))) else (if page<22 then (0x348101042f33d4019a030320010308010334ef0110030230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a22020018010050203da2fad6401df0719071a27080614170f180f0102bd2f6f2f8502ca081801b108023298710b05205717070132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a648381807021001025a30a403da073a050335bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204190600,480) else (if page<23 then (0x3c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050133d970070f1305022d01b401b52eef018301e00e020305073909260a0f0220010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e30190700,434) else (0x39d0105039801050394010503900105038d010503883c0311040231b60401830e10050131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a20200606010180601f060338060230fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c02021b0400,404)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x2f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309161c0b00,499) else (if page<26 then (0x2d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701028b0198283f0703070404080a0132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f0303202002020408103f0a070f0208010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c324260a691e0700,526) else (0x40c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f4011072039090132e95f210f52022507025f30700504030180601f030204380701028e30b71b02eb0f08491f0901370b01018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac0180470830050232f003a740030421172108010180400b34031e060135ec10102638051c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a0702018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090132e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c0602019d2e30e30180221e48070335aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f040432ee1031601f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c20710200800,598))) else (if page<28 then (0x2f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030101b5432eac6b01e30c280188080231d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030331ba20180703070718080332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204328804084f040230aa019f10340f0611070332b80908460402404002022f850104432eac03ea03032eef03905a030330a3039a0848040331d9023b03032eef03b302042eac02eb4803040390230204329c0602043288010531db010502043703032eef03bb020432880c2f0303202020030134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800103400818030102eb1f0302050e180307500a0201b5019d1731ba0e2a070307071107570a160f0134b1370203018a01020180010340100202020e10210400,388) else (if page<29 then (0xe010132936e0c090401400102380102040802013c0102380802020404020140020225040036de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e07022d31bc6f01ff050c107038090301af12020501b70a020501c00130070705060101c030080703022407003f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c848020231ba2513070307071877090132b801037131b102032eef03902303032eef02f03f03042eef02f03d0204086f07016a010127041418096706013f0406070711080a65090132b80103432eac03b303032eef039023370402712dfe03bb03032eef03902b0303328a01042eef03b3020430a402f03d0204082f070231e40718050c2d060231f0054a0a040301b432ee112f181802080803400315180307264008010180010320023e03010180010320043c210400,451) else (0x2f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c15460401080102044002012020020118010114250200,364)))) else (if page<33 then (if page<31 then (0x32d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b4010532970c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff10020333ad070920040231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a13070458190801329118680302019d2f86018b01c31c271a60080201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04280600,481) else (if page<32 then (0x34af020c640707020612090235a3070708040e2f07015a30a402ea10401811112e09012d35b8020331d9018f020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080133d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432ca010432914f37030302fa2130030333de4f07090402300808030133ab0801f106081928070230a402a301af0f211906022d34a30711101a070529024f080c0236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d329007090189050133c40180280300,464) else (0x32d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf4020630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f030533f608070207050332d101f80712060731290800,448))) else (if page<34 then (0x18001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d12070130010202e943308701ff051309019708033e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c040201022d02002fb30390018f2c0400,366) else (if page<35 then (0x1ff030204040333c8010902bc32ee0838410f060533cd010832f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232f31b1040111621070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e21030332ae5807091817080812073f0b022f8501db3001cf060a20070201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff05040718081107015b30a302cb260a080c0408081007090116071e040810140132f10e224e220e1207022f85028b01c01f20030e07012eef028b654304052eef01082eac028b018523180504432eac028b01a808100604019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050201b5019d31d930110f2848080334a77c0708070218180107300b00,618) else (0x2fa002ba35030205175f08020390235703024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a33703032f8a02c93014330503019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b81018040332a9180a1504031030020231f201d429020c0c24070234a2093769040334ac3505051748060334a24048211710060130fe02cb07051a020f0821600a022eac038b1837310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100001f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015a30a402f10251050530fe02f1020f4216060430fe02e20f023021070f0713270b015b30a302ca2106122021070f07130c035b30a302ca081906120719170a0b075b30a302cd021c06120719170901070f0911062112015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05041820300700,522))))) else (if page<42 then (if page<39 then (if page<37 then (0x712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18040531da350a0e090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f0701039073170301039001031f067a10310500,408) else (if page<38 then (0x4332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133c806061b211110362a090133f501fe01050c1016061c280a0101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb203957c04360600,587) else (0x1fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a060202e832932807071a06032d33a901ff0819050334ba40291018050301b4339501401916060434a20f3148040534ed3601060f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e15141605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c90180360400,517))) else (if page<40 then (0x40010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070132f102041e01710829080101b633c60906013069070235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f90608131d0a370a00,505) else (if page<41 then (0x1f80703020c050201f807060b30050133d970070f0905032c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070135aa20204811050301f807050c040301fb04080911050233d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301f807140d0f050233d401f8071110010e11080101ff03020c0720060233cd7c07071811080908015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c7051320050507100762370c00,542) else (0x2f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b07090133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030102f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e30380700,472)))) else (if page<45 then (if page<43 then (0x172ed9018a01c03f05040831400a0102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060133ac04086503091325080101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c090034833b0200,498) else (if page<44 then (0x1fd0f3005020218070202d205020a0707020215110a0301c03f030e04032d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a040402cb03110b0c141807034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f06030815060233d018070415110708065b0a0133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0131c2110130070712070201f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f5108011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0112e09081016080207029d071f19050607050c0e0217071a0f074a0b0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e48090130fe02cb01020421030c08300a035b2e32d80e0a16020f09050a0a470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b34804042ffb01c106083a0e282021090133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c040301ff030608102006012dfe01b1018237072019091f220a0202d230f6040d0f491f0f13170a01039a0206010508040408040a0205650214040132f5110e020f09172216101011400d000180010132e15201f807141c12783f0900,632) else (0x389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070130fe03da1a030235ad7e07050914060201ff05030911050201a00f02070a050235ad0184010b100716070132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060132f301831020040233d851019304180502019e32a929061f050333cd7c07071805032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f0302041860400800,536))) else (if page<46 then (0x100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040201e333cf086f040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc030908101b410700,380) else (if page<47 then (0x1b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e223f050132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c041105012001020801020410020160200202700103101008450400,389) else (0x18001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189200402081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f480600,362))))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then (0x41c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02cc022c050330b71b02d129087d060102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f06013201ae0b070d031009160a02080c0206050203020a0305041e07090806013b100101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400,478) else (if page<50 then (0x10100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a08030e09071101091622080202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e06013806030f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301601c044d0400,429) else (0x5b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030330d202d205020a0e020f0818220b0430d202d205020a0e020f08300a0b0431d501e0100f4101160703101010030104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f0603180501028f2eef02eb25231822040a09010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e024f0400,361))) else (if page<52 then (0x35aa2020480e14060102d230f6110f2019101f0f0902028f31da501704045b30a302eb17420e0807130901080103021010030135ad7e06010b0d06025a01b431e3030c08180e1409065a339502080708071a050a0a0e0807090a10011801021e020803010401011e0102180802020602020101f80106111001570700349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef0402540400,412) else (if page<53 then (0x35af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e05015b33c62f080709070701349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04022eac03902337040334d001045b34ce020433f6010433d47a1807015906002d2ec5018003012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c010130fe02ea09671a570600,384) else (0x34c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f31080101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a0130f61803040504030c290f072a0c010703090804291807021f0302043807030e2809011801c818070903050729090333c90718090305071118190a021f0908010e0a181808025b33ca2304120c180712090233e8071119070315070332ef18070502020f29080401a001901f090f19100f0a09021f050c010e0a170111070a0202e6010204110709030c0904019e01c902151003050741090332ef1807050202080729180a035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080035af7c06030301fc03030e105c0600,520)))) else (if page<57 then (if page<55 then (0x20e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818400a0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f014039600600,463) else (if page<56 then (0xe01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c030120080202020602020404780301201070610400,351) else (0x7132a3020333b40c0241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f31080230fe02cb260217180928080230fe02cb031c07042d0808210a025a30a402cb0c1406020f081811110f0e0e0134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010132fa2b4f10040108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e0208030104670200,402))) else (if page<58 then (0x35d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b040233d0190803040808071218080106100e0102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e03010408020202060803012d018633a90c100f110f220a0a03040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e6b0500,392) else (if page<59 then (0x33af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d1035050101e1020104050c0c02023d210b011b6b01e01f0504381313090130fe02cc0204110707020305070928110e021b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af094031050130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db730200,495) else (0x2ca4603071001030b0803308d02d70a201005050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f020101870a0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e0180603033506030111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c05407c0800,479))))) else (if page<66 then (if page<63 then (if page<61 then (0x1a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b02080504328101e010030507060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090201873198147501a801060c050a24110e130e0202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030a07070208070f021d09040703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f090101870a00,542) else (if page<62 then (0xa01b60d040f0a10050a0902510291100f30050301af121f030431d02817030707170703328801cf11071921060402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010101cf0107019f291108071f060202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b70a040c040b410101870900,455) else (0x1e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090102be0117020f050301e010090604031b01830401ca22040807040401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a08172006032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a150a0a01870a00,528))) else (if page<64 then (0x2a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405030a0e020807082107036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050430fe02d119030204040b20090402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e021001870400,438) else (if page<65 then (0x18419d3020131a402a501061110030507090233c9071d040305030442090110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060133c90721030503041131090102a40b071e12050202aa110601210f30070101cf10190601052b07010f0c0d0b041929070102b6010702af050901211728070101b70a040c040b06035a30a402cb1f0603080720090201f709190f0818060232ae01c3080704045a31a701cb091c05060804030d0b04110f080201b728080a040302b1070831040402b8081021090e060202bd100206110e0208071906032001c01807051406032d32fb01df0305338701d0020501c31c02050a0e0208071108070331c401b60a1f120504070402a507073a01070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060131f202b10e013003150919090102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f1107170118070101c020020501d7091e01051301870700,489) else (0x1d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d401870300,571)))) else (if page<69 then (if page<67 then (0x380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c0705041801880a00,440) else (if page<68 then (0x1c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020002bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050302d90f1217040330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a0601080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120202001890400,472) else (0x201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031100f06018b0700,416))) else (if page<70 then (0x1fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c0202202004018d0400,376) else (if page<71 then (0x2060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030131d802cb0711071819100f090140010320020e030102c0300c0309070602400103200402021c03080429030c070101b907201906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010018f0400,416) else (0x524201bd030e3111100101950a0002ad0f0409030839070102b0250308043506010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c040301ed1804031904060604140a0102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290070920050101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d329709080402071101061819071801910900,419)))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then (0x33b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c8380403040140010308020201950400,390) else (if page<74 then (0x34c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d09011010020101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c10030120200801970400,416) else (0x1e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308103001990400,375))) else (if page<76 then (0x21e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e0403112707014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec04033b040110010202af1c020930050101e01e0105041724019b0800,440) else (if page<77 then (0x20023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b08036a01e41c0903110311080204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301202002019f0400,413) else (0x2b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb3e01a10400,391)))) else (if page<81 then (if page<79 then (0x41c020201f8070315040301ff030213182006010c030507150c0318080102ac030504080808181709012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c03014001021001023008020202080201300e020238010308080202380103080602030101c03008060101a7060002ba080601212001a60700,421) else (if page<80 then (0x1fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010333e0010310010302ba010402ab09020308200202021e2001a90400,404) else (0x40438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e0300709050102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070101ff05040118050301f00f090316021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b00900441a940202441a9302020e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc010414060210010304083801ad0400,411))) else (if page<82 then (0x2b70302020a0e1107023801f90605020a0e020f1101b80b00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a11070701210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202063801b10400,445) else (if page<83 then (0x1fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418111101b80900,494) else (0x100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd0400,382))))) else (if page<90 then (if page<87 then (if page<85 then (0x101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e0100807040120020601c50400,317) else (if page<86 then (0x10010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce201001c90500,332) else (0x20204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e022001cf0400,331))) else (if page<88 then (0x201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040401d90400,346) else (if page<89 then (0x1f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040401e50300,312) else (0x1df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc028d0200,278)))) else (if page<93 then (if page<91 then (0x1bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e402a90200,278) else (if page<92 then (0x18b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c202cf0200,280) else (0x18f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f02f90200,278))) else (if page<95 then (if page<94 then (0x6001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b020001980101019403990200,245) else (0x4701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016403c50200,216)) else (if page<96 then (0x4301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed0200,234) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b333bb0200,164)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6179 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6179, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2251,0xd64892c1b40d8054021c100071035015c0a2030,33,0x12a32e8e46c48da17dd15ba5238465840a08e4442495108cd00e856acacc8d0429323a6c6940cf4302601cc594031c0b6605e446700171b64369468008cc⟩,
⟨6179,0xd64e9b82020e006082a0100071035015c0a0030,16,0xb141ab429d870f2ff81ef840708be1cf8606c6d90e9b1a50369467a1813⟩,
⟨6180,0x4001f20f407403681b00c105d026c122040,9,0x12a3236246d056e91092e8e5f74a471499⟩,
⟨6181,0x3593a6e12587f02000f4070030415008003881a80d005d02800c0022005,24,0xf7c02e00c20984182e31ec6440dd71a9622e04598ec329c6393c46088c02d085be0c11181b302636c86d28d51⟩,
⟨2251,0x6b244960da06c02a010e08003881a80ae030,51,0x141412886b2057c03702c5052f0f7c2038c1286ae2156102838498242fca5c90ba097d92fba5238c1188cb119839f0b2e96df3044606c9511800119a01d0ad595991a08526474d8d2819e8604c0398b28063816cc0bc88ce002e36c86d28d00⟩,
⟨2252,0x6d43647a6e12584001fe0f907a03681b00c105d026012207102000c0052005,25,0x160b1bf2524c39097da12fc2bdc57c17fc0a6414ec09e806a063816ccc00149901263864c1212a208f45a10c11181b⟩,
⟨2252,0x6d43593a6e12584001fe0f907a03681b00c105d02a01220710308100060005,19,0x2bdc4bf8a5d2374061053f87bf0f7c23300498e19304811e8b4218223036604c9510db2⟩,
⟨6179,0x1bd7d3765d849609804801c40d005001800a4040005,11,0x109cbfe050e0a7601a8b4212a2063816ccc00040a⟩,
⟨6181,0xdebe7432ec24b04c02400c205702800c0040005,13,0x810bee090c12c82be01b814ecbfe16502cba0c702d9840a⟩,
⟨116,0x359224b06d036015008703881a80ae030,36,0x304620443df18250e1223307640ca71b5e3b3846581792b563a6c694007400e66088c0d981319e80c702d98b281b6436946800e351cdc39f0b1700172b323410c0008ce⟩,
⟨377,0xd64e9b849610107c83a01b00d5064030015209104382000e2057,48,0x2a0a438061a961d178232ac5e68c3e0d6433d49dd95f71d905d8ca3d163821163e845728f462c5c5b7cc11181b302644249510e67161e1c3c58514af1308162828f0cf4275a40484c10b0e03082c3459400171b64369468015ab⟩,
⟨2251,0x1bd7ce8092c120071030815c060005,7,0x11c8c12840a0e1e36c8bfd17fc⟩,
⟨2252,0x359224b06d036018008703881a80ae030,36,0x2f23b38a44108b15ca3d184658e2b1d3640489d68598130414780c20b0f161c2c34c11181b302633d05940db21b4a340071a8e6e1cf858b800b95991a0823384668074⟩,
⟨6182,0xd64e9b84960e0064030415208703c81c40d4057,46,0x7b4896820b25de461a8af915b604f0a340dd71f1840485e098031e8c47087640cfa149a1d004bf01a90a64147867e8cf01a1028f44e88e0d1b5a1660687162e2e0a6088c0d981319e8399c5940db21b4a005cc0013b7⟩,
⟨6183,0x1ac9d37092c1c00a104882000fe07d038815c0a2005,4,0x204148038e0b28⟩,
⟨6183,0x1ac9d37092c4481c007003681820a9048821c10007f03e81c40ae051,9,0xefc2636609c65b12a2002e4edc8e10f46⟩,
⟨6184,0x3593a6e070028412208002f01680a0040,9,0x58a0d64148038e16df3044606cc098da5⟩,
⟨6185,0x6b244960da06c024410e08003881a80ae030,63,0x41647628f6728b451e86fc8dfd18f62aac54f0ac115f23c00c140c98117c609c67a8e8b1d863b209e594ec29da5de8bed97352e4c5dc8a4417622ec65d90bb097601e4a3d188e117193044606c67a0b281b64369471a8e6e30004edc715962e1cf856ac74d9826119801d046688ce1a00604cacc8d04⟩,
⟨6186,0x1ac9cd2092c1c009004001fc0fa07102b8144040005,6,0x29c840a020411c86d90da5⟩,
⟨374,0x1ac9d37092c2020f90700304120080038815c060005,16,0xd5c05d8c150ec31d9053b0a7696df3044606cc0997fd0e1260006d90da5⟩,
⟨6186,0x6b274dd9d112588c435010007c83a01820a9050824010e06102b8100040010,24,0x14b6250c9ae0f4a20244368792897e0f8203e8a570a7e07b21028b2e98223036604c88492a2002e600041013b7⟩,
⟨6187,0x3593a6ece8892c4621a807c83a01820a904c024010e0500180080030011,25,0x82107c090c9ae02ed21b43c94c0287c114ba14e429b850e2ca06088c0d98130b66442495100172ffa600041013b7⟩,
⟨6185,0x359224b06d036010e08003881a80ae030,42,0x28282510d640af806e058a305611c8c151488279038b80bb08cb0e1260a4b2e96df3044606c67a031c0b662ca06d90da51c6a39b800b9800276e3a6c7159826119823344670d002c5c01d0c098e7c⟩,
⟨6188,0x6b243500e806082a4122087,4,0x1e4a3d188e113b7⟩,
⟨116,0x1ac912583681b008703881a80ae030,47,0x25cc809050912fc094415f00fa01b81628c15982a119660b0bb8871c1d9052209e40e2e194e36bc76718291c563a6cc1313b7119801d046688ce2cba6088c0d981319e80c702d98b281b6436946800e351cdc39f0b170017⟩,
⟨450,0x359224b06d036018008703c81c40d4057,48,0x21385e3481c93c50384432c5e1180b1e8c2c346fc88d72ff833e852785370a1c14ec67e817a1a1028f47068dad0b303438b8298223036604c67a05b322124a887338db21b4a340071a8e6e1cf858b800b95991a0801d05860b28⟩,
⟨2252,0x1ac9d37892c1f20e006d036018009104381c40a2031,40,0x271407ac639923a2562493087797992eb244fc8a2178c2f103ce8825105b21404284aa68f471ed040dc5e10902186a31e45e68c3e18fe32d8c09962e22124a886d90da50034005c491180b⟩,
⟨2253,0x6bdb593a6f12583e41d20e006002a0100071035015c0a0005,17,0x79105cc1c3c11901361784553470c98132c5c33d018e05b31b6436945860b28⟩,
⟨2254,0x35939d112584041f20e806d030015009104382000e206a030815c0a0031,54,0x7bf8c352e8e5cd8625947f2c7458e0764145d155a209428304ec0a0a1c701290bc201e81580160807001b816282ee850e0bae29f03e407c611ae1e44b17165d2e326088c0d981319e80c702d99109254436c800b892216182c4059415ab2b323410c058918⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2254,0xd64892c2020f907003681800a8048821c100071035015c0a0031,23,0x58e87618ec81a8633d4359058a0d5c14ec38797fc119c5b7cc11181b302636c86d288cd123034b867a0017⟩,
⟨6185,0x35939d112584001d00da06c030015009104381c40d4057,58,0x75595741f2407bcbc597362fb85f6ca399474104a13e427605090eea1c701290285178403d02b002c100e003702c505dd0a1c04f43e407c61022235c3c8962e2cba5a10c11181b19e80c702d99109254436c86d2801a002e24885860b101650233048c0e9b0384604c03a0d00⟩,
⟨2253,0xd64892c1b40d806002a012208704001c40d4057,39,0x18942fb8c350cd040f435906b61aa216284c206ae026c14ec0c2070f2ff860a446708cd11985b7cc11181b1b64369468000172b3234106970cf416182ca074d81c23026602c48c0074⟩,
⟨2253,0x6b244960da06c030015008704001c40d4057,8,0x295e115c22e840a119a23a85940074⟩,
⟨2254,0x69033a224b0c80630180098048822010e04001f80c4042018,16,0x209e18c47b308570a16219441305cb10d22488c01050e161816cc951071c⟩,
⟨2254,0x1b50d91ea773a224b112077839c1ca0c806301fc0e006d03581800ba054824410e08003b01c40c205e02000c4042018,33,0xc712580554c8b5103b23b83da06fc88650f0631e4700886d1ca82a7855588ce1df81c70b8c9822124420807a30ec830366008529050e161816cc6d912a2⟩,
⟨6187,0x3593a6fce8892c1b40d8060024410e08003881a80ae018,70,0x1d983a30a162a78645062518f230d45ce8fa720501ac835a0136119c5b0cb6f9719304416cc95100171a5c5d88bc717992f5e5d80b9317612e6a5e30bb20e8b27965f6cc058c98119833d4764163a27765d8cad595991a08399ca440f261e8c248803a0e351cdc4ee071588cd2c5c39f074d81c23036604c5860b281b6436946800cf4⟩,
⟨6187,0x1ac9d37e7444960da06c030012208704001c40d4057,66,0xb06957322d43d98432878314a421a456085dc153c322863c8fa7178401c0c1598022e32608818e05b3002e2080bb117c62ec05e30bb20e8b27965f6cc058c98119833d4764163a27765d8cad595991a08399ca440f261e8c248803a0e351cdc4ee071588cd2c5c39f074d81c23036604c5860b281b6436946800cf4⟩,
⟨2252,0xd64e9bc4960da06c030012208704001c40d4057,38,0x2c506b20a3c1c3cc1588cc2dbe608867a0b281b6433d4764163a27765d8cad595991a08399ca440f261e8c248803a0e351cdc4ee071588cd2c5c39f074d81c23036604c6d28d00⟩,
⟨377,0x6b244960da06c030012208704001c40d4057,40,0xb141ac8561051e0e1e05e458688cc19ea3b20b1d13bb29105d8c7930f462dbe6088c0d8cf41cce2ca06d90da51a0038d4737092200e856acacc8d041c5658b873e13b8119a3a6c0e11813⟩,
⟨2252,0x24b06002a41300900388100062018,9,0x4520814147829c850e0b664a88bfe8b0c⟩,
⟨2754,0xf907403681b00c005802a412008703881840a2040,9,0x17fc161a5fe85e1040a20442f342390cb6⟩,
⟨377,0x359224b06d036018008704001c40d4057,44,0x2c744eeca4417631e4c0bb41288ec80a0a33d43590ac201b81628466070902f24ee071588cd2cba5b7cc11181b19e8399c6d90da51a0038d47370e7c2c5c005c491007416182ca0ad58e9b0384604cacc8d04⟩,
⟨2253,0xd64e7444960da06c030015009104381c40d4057,25,0xbc200de5534287182911ae58b8951031c0b6636c800b8b0c16503a6c0e118131d9c329c6d28d00121a05e448c0074⟩,
⟨2253,0x6b244960da06c030015009104381c40d4057,54,0xab011d62ae83ce07d3978b2fb651d00c6154d1e8e1efc5e100f400de16284c20a520a7606103878a7f295e5ff046689182c5c5974c110cf4063816cc88492a2165036c800b95991a083a6c0e10ece194e243403a0ec81b5e3b0c6d701791b4a3400c0d9813⟩,
⟨2253,0x359224b06d036018009104381c40d4057,17,0xf2629103d189dc0e2b119a38d47370e7c2c5c248803a0e9b0384604c7670179⟩,
⟨2754,0x92c1800a804801c4080031,5,0x14af08ae117420508ea⟩,
⟨377,0x1ac912583681b00c004381c40d4057,46,0xa0e0f532c1e57dc875935e26b8240879290da00de5f6cbec14882790233071793b81c562b084668ec8121a329c6d78ece02f23a6c0e1181b30260c702d9910925442ca06d90da51a0038d47370e7c2c5c005c4910074⟩,
⟨450,0xd64892c1b40d8054024410e07903881a80ae051,22,0x2990cf70f782f083f68d28147a1660c09962e19e84a887338db202f232d86538902179a36946800074⟩,
⟨2252,0x1ac9d37892c1f20f406d036018209104381c40c2051,7,0x55346548bc23016604cb170bcd⟩,
⟨2253,0x69b84960a804c01c4062018,8,0xf7c1f5cbfe050e0a7616cc9511800⟩,
⟨3241,0x37afa6ece889f81c00a803881a00b004c018806c032005,14,0x27c8c1704a40a142ee8560058204f43eb87be2cba5a1018e00dc⟩,
⟨450,0x6b244960da06c02a012208703881a80ae051,59,0x2b74b0014792974524cbf297da2ef05ddc57c131f29d853046a88ec30d6e040867a8ec815ee1e1808711ba03081c3c654858a119a2330a4c95ab1d3607084810c7b179a30f863f8905194e5974b6f98223036604c67a05b322124a885940db21b4a340000b95991a08248803a0179⟩,
⟨3319,0x6b244960da06c02a012208703c81c40d4057,36,0x23ac30d467b813c0a64375c3de0bc23016240867d07ed149a1d00694017a1a1028f47068dad0b303438b1717053044606cc098cf42544399c6d90da51a00005c03a0179⟩,
⟨5051,0xd64e9bc1f20e907003681b00c104001c40d40570280100062005,31,0x5f6857c14e10d861c70b0586a91bf253b05cf0b931d8606945ea01bc1784553470c96af3044606cc098da51c6a39b873e162e1a5c33d04911499⟩,
⟨6185,0x34de0f907903a01b40d806683241740b0050026c122087,6,0xba38f7f1e743cf48eb0f47⟩,
⟨6187,0x359208003f81f40e206a034014009a005,9,0xe011bae32680db96f83044606cc098c4e⟩,
⟨6189,0x69bc1f20e806d03401920b0050024411c087,3,0x416c79e8f47⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6190,0x69bc49617e07f03e81f20e807003681ac0c905d02a013009104382000fe07d03b01c40dc05e01880a0042018,31,0x3d88a2d157223b4475cc1697af2e9c41443188f6610ae191428588660ef4172c4348ac11554297847005db0b664a884910f470e381ef4bfe053b⟩,
⟨6190,0x1ac9d37892c2020da06c03241740a8048821c100071035015c042018,39,0x325c6798c47305c2430407182b1d5e312c61a98290e3858b873e16df2e32608868212a21b642488c0593bb038401d000b8b281d8653b067a8ec829da05e474d8cf73036604c6d28d00⟩,
⟨6190,0xd64e9bc49610106d03601920ba054024410e08003881a80ae018,36,0xa6460a44700c350bb6311c67986ae0d5a60b8b1716df2e3260882d992a21b642488c0593bb038401d000b8b281d8653b067a8ec829da05e474d8cf73036604c6d28d00⟩,
⟨444,0x35eda6f0a403200fa07103501840ae005,3,0x2fcc0de0bc2⟩,
⟨6190,0x3593a6f12584041b40d8054024410e08003881a80ae018,19,0x2408c170bff03783b0ca7616af3044606c6d28d00002e34b867a007402f23a6c67b9813⟩,
⟨6191,0x92c1760a804c01c4062018,3,0x238029b8a7c⟩,
⟨6190,0x1ac9d37892c1b40d8054024410e08003881a80ae018,19,0x6090c1713bb25442ca000b8179038456ac74d8cf730265664682182f00e836c86d28d00⟩,
⟨6190,0xd64e9bc4960da06c02a012208703881a80ae018,48,0x2fb42be0a7085322c161ef06fc82e6172608c80d28bd4178455347619824121a36b8767182e305e5abcc11181b19e84a8818e05b3165036c86d28d001c6a39b873e162e002e248803a01c22b56566468214991d3633dcc098179⟩,
⟨6185,0x6b274de24b06d036015009104381c40d4057,42,0x6238c35192e60a467a871c1d863b2035694ec29da3b38c12154d17842408038058a305c602cb1716df3044606c67a12a2063816cc5940da51a00005c491007402f20708ad58e9b19ee604cacc8d04⟩,
⟨3241,0x1ac9d3704041f20e006082a010007103501a00ae050018806c032005,22,0x64505da18f61f5c65487be305633d43878ec31d901ab4a7614ed2e326088c0d98131b64162867a0da5⟩,
⟨6190,0x1babd3704001f20f406d03601820ba05402000e206102c015c080031010806c032014,29,0xaf71d90209455684ec0a0a3a2c12905dd0bae524c2b002c10f901f183eb97da0f7c2be0387871c2cba5c64c11031c1b642488a4c9808⟩,
⟨6191,0xdd5e9b84960f907a03801b00c105802a012208003081600ae0500200080032005,14,0x57b8ec823741e1867a87be01f41ac807a165d2dbe608888492a2⟩,
⟨6190,0xd64e9b84960f906d03601820a804882000e206a02b8140062005,22,0x4088ca90f7c60b8361870f305e606cc0985b316502488ad595991a08162867a00dc119a36c86d28d00⟩,
⟨6191,0x34dc11807f83e41e80d806082c015009803081600ae040010806402800a,9,0x25209d81580160897e0f7c2bdc387871c⟩,
⟨450,0x359224b06d036015009104381c40d4057,37,0xaf723741e183df00fa01e860bc7640daf305c03702c508cd305256ac74d8cf703845974c11181b302633d018e05b322124a885940db21b4a340000b95991a08248803a0179⟩,
⟨3319,0x6b274de0da06c02e01600a9048821c098048,7,0x475880e93c5186a2f08c05962e⟩,
⟨6185,0x359224b06d036012208703c81c40d4057,29,0x182619f833dc09e0dd719f429343a0017a1a1028f47068dad1a1c58b8b8298223036604c67a0e671b4a340000b892200e84edc0e10179⟩,
⟨1734,0x3593a6f12583681b009104381c40d4057,61,0x6c60e221c14560945a13081ab854f0ec5188e31e4aba11d619ee3e9c8110bff03782330c0596af2dbe5c64c110e671b4a340000b8d2e19e8248803a0f462f185d907670ec829da3b0ca7614881c6a39b89db981b1d164f2cbed9763305805e4715962e038439f0ad58e9b3052604cacc8d04⟩,
⟨450,0x1ac912583681b009104381c40d4057,65,0x145a28f430dc6fc982b1c02243063d8aab153c2b0457c8f00294260a064c182730001b1867a8e8b1d863b209e594ec29da3b38bbd17db2e6a5c98bef14882ec45d8cbb217612ec060b0ad58e2b1d3660a49db8f4603845c64c11181b302633d05940db21b4a340071a8e6e1cf858b800b95991a08248803a0179⟩,
⟨1734,0x1ac9d37838015009003c81c40d4057,8,0xf78200467e8e0d2c5c33d07338da5⟩,
⟨287,0x6b274de24b07c83681b00c1054024010e080038815c0a2031,38,0x2ed0cf511c03b2008f94ed29de1628aa6903329f2146881b8bc2186a102863c8bcd187c11c863f8907196c58b8b8c98223036604c67a05b31b64369468000172b323410c059499⟩,
⟨3319,0x92c15009804801c4062018,12,0xa1c1ef03bb84410894111c20517fc0a3414ec2d992a2⟩,
⟨6183,0xdd5892c2020f9070030415009004001c40c205802b8140062014,21,0x2520a0c158016085db0f78238067a87091d863b2035694ec29da5974b8c9822063816cc67b8db2⟩,
⟨287,0x6b274de24b06d036015008704001c40d4057,47,0x1ad82c389840f785e2c07d00f42fb61c70a4708eb304e2f0803813bb023e5974c11181b063816cc88492a2165038d47370e7c2c5c162867a00dc19ee01d06d90da5002e602cad595991a08526474d86c603843400c098179⟩,
⟨287,0x3593a6f12583681b00a804381c40d4057,59,0x430873111fa0b0e4aa490787bc25465e2cba380f425fe5f70bed97dd0e382c24a4708eb2a9a2f0848114c100e03b0c6538dae1d9c047ca4c95ab1d361b18b2e98223036604c18e05b322124a885940e351cdc39f0b1700172b32341049101790b1433dc0e100741b6433d06d28d00⟩,
⟨287,0x1ac912583681b00a804381c40d4057,27,0x11782050a5d2ff429fcbfe07be01e81c2448a1800023e162867b965d3044606cc098cf422124a886d90da51a00005c03a01c2⟩,
⟨2283,0x3593a6f12583681b008703c81c40d4057,17,0xcf8178433f40bd0e0d2c5c4a887338da51a00005cacc8d0400e805e40e1011f⟩,
⟨3242,0x34de24b07c83d01e40e806d03601820a904381c40c2051,4,0x178432a85e6980b⟩,
⟨3320,0xd64e9bc3900e806c032411008704001fc0fa07103601a80d0050,15,0x3ccc7288c35193460acb7c18223036604c71a8e6e1cf858b800b980b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨3682,0xda86b2446022d0e003f01e80e806d03601ac0d1064830417c0b005482281000710308164080021,25,0x156527d447f087014fd1c0e378c5430a8527f0484c54d0af90df41c70b1717123044399cacc93b71d86606cc0997c5⟩,
⟨5051,0x6a744960fa068832412007f03e81c40c205d01f80e8062018,12,0x814114c285050b0cb62610619062e188e16cc9510db2⟩,
⟨3682,0xd64e9bc49610106d036010e08003881a80ae018,62,0x7310c970d5c4eec5608aab121833e02ed8e8b29425d90a3f97e32f1a24088100f58204443887a78bff1c9606f067a8ec31d9053b0a7696af2dbe5c64c11181b0b6644249510b281c6a39b800b8d2e19e8248803a01c2276e602c65515ab2b3234107158e7c1d3623acc09811f02f23694680162e⟩,
⟨3628,0xd64e9bc49610007a03801b40d806082c015208703c01c40d405a,20,0x5da08c85f98f2517845220716031c0b6636c871a8e6e276e32a87158e7c1d36604c6d2962e⟩,
⟨3122,0x3593a6f12583681b008704001c40d4057,63,0x13982810aab174830c84860f33294233e061a8c471204325c038058a1cc45b7cb8c831c0b6632a867a8ec829da392cc058f4f20445e34bf18e8b28fe438888492a21c6a39b89db81bc1d8653b0716092200e805e46970cf4002e369468016af3044606cad595991a0838ac08f8e7c2c5c3a6c4759813⟩,
⟨2283,0x1ac9d37892c1b40d804381c40d4057,15,0x3b386190e2c2b563a6c475981319e83400acc8d04124401d00bc811f⟩,
⟨3122,0x1a6e12582a41300900388100062018,9,0x40a08a814e4287051e0b664a88bfe9800⟩,
⟨3242,0x1ac912584041f20e006082000e20570288080032005,7,0x4087618ec829d853b4c0d9813⟩,
⟨3320,0x359224b06d036010e08003881a80ae051,31,0x60a8a4413c81c5c32a8bfe17fa081411c871a8e6e002e4edc0bc87091d3638ac67e98002c5c604c73e0c3211d6047c0e100741b6436946800b28⟩,
⟨3320,0x1ac912583681b008704001c40d4057,38,0x17682511e4a1414a4406b20d5a33e0b2e96df3044606c71a8e6e12444edc0bc87091d3638ac67e98002c5c604c73e058a19e8037061908eb023e070803a0db21b4a34005940017⟩,
⟨116,0xd64892c1b40d804381c40d4057,36,0x21d650589ae0b0929824368bec0ec31d904f207178dae1b5e3b3867c0e2b1d3633f448a180011d64edc08f81c202f2248803a162e1cf8606cc09910925442ca06d28d00⟩,
⟨287,0x3593a6f125836c1800a804c01c40d4040,7,0x157c46b853814fa1e4458615d4⟩,
⟨377,0x3593a6f125836c15007903881a80c205a,9,0x7bc0a7020047068598302658b87338db2⟩,
⟨450,0x6b274de0f906f036019409104381c40c2051,15,0x5e64bc40c6f1f4e553481b8f68178431e45e68c7f196c604cb17180b⟩,
⟨2049,0x1a6f12581a80d006102d0140092029,4,0x5cc08c818e05b3⟩,
⟨2283,0x19bb06082e8162091,8,0x10ce20f4439084914bc47288e311d2⟩,
⟨3320,0x1a9d06f03281920b0050024410e04e,2,0x6330c79⟩,
⟨3628,0x6b242000f9074036c1b00b804d82000e206a034014009e030,15,0x4b20bf288b82fb2375ca480c88116c230472788c02df06088c0d9813⟩,
⟨3659,0xd64e9bc4960f906d836018209104382000e206a0308168060029,30,0xbcc978818e03e9c7b411d718f238b0728954d1784200472a08c1117c0708b7c18223036604c71a8e6e1cf858b896312c22544602ca4c8811⟩,
⟨102,0xd64e9bc4960d8054021c100071035015c060018,42,0x63d8c371c582610aa687e3178422f805800b900cc11c820507081c9620443de05340a7058b8b2816843044606c18e05b3002e4c5497892c92544526474d817919e8604c08f80741b6436946800b28⟩,
⟨102,0x6b274de24b06c02a010e08003881a80ae030,43,0x51acbf50ec82fb033d4a3b06b20d5a55346558bc21300261008000fa0a7e574c3de87bc0b14157c033162e2cba5b7cc11181b0b66005caea12c9258c4a8808f8db216503a6c0bc80741b4a340067a1813⟩,
⟨256,0x92c1b60a804c01c4062018,10,0x32305150b9c171447005380b664a8898a92f1⟩,
⟨3628,0xdebe6e84960e006d82000c205802b8140032005,16,0xc4a30dc2dc0c7b0cd032084c206b20d5c03e829f965d2dbe16cc96492a2⟩,
⟨3659,0x6eaf37624b07c83601820a804001c40b005702000c4032005,28,0x1d902bdc556897d0a0c13b02828e890e38094824380f40ac00b0409e85dd0bae1ef0470165d2e32608818e05b322124a8849100dc⟩,
⟨102,0x3593a6f125836015008704001c40d4057,28,0x384102871615d21c961628080045b00cc6088c0d8017262a4bc4aea12c625844a8808f8db216503a6c0bc80741b4a340067a1813⟩,
⟨102,0x1ac9d37892c1b00a804381c40d4057,43,0x4db4afb91f02c165130a49948e28d65f68bf512072fcc5f90bf494bb298258d87618ec81b5c36bc767006629323a6c0bc811f2c5c606cc098cf4165036c86d28d002b4c52b097892c9258c4b1403a12a2⟩,
⟨102,0xd64892c1b00a804381c40d4057,22,0x3587d70a7029e83df180000cc39f0b4218223036604c18e05b31b6436946800017262a4bc4aea0074⟩,
⟨1115,0x3593a6f125836010e08003c81c40d4057,40,0x205860b03840df3278a1ac86eb8cab16182f0867b0cfa130814e00d48d0813a238342cc0d0e2c5c5b7cb8298223036604c67a0e67165036c86d28d00002e569898a92f1259201d09510066⟩,
⟨3659,0x1ac9cdd092c1c00db04001c40ae005,17,0xcab130838b007d058a0a7e14e0b2e98223036604c67a05b31b64369496492a2⟩,
⟨3682,0x6b274df97607c83781b00ca04381c40c2051,3,0x10280e10472⟩,
⟨5051,0x69bc39016007403801b009e04e026012208804382000fa06102b8140040018,13,0xf3623ac2f085ea06b20cd0191828a8c350c5c311c357180b⟩,
⟨5051,0xd64e9bc4960fa07c83a01b80d806a030415209e04e024410e080038815c0a0018,45,0x10e02c0c2e307a00b6c189c311c5e10c35035a41648298705263e1c4438e13bb1d865390bbd178c2e6a5f94b9317632ec85d84c160f46238458b8b5e16df3044606cc0991092544399c6d90da51a00005cc0593b8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨302,0x6b274de24b06c021c100071035015c060018,50,0x41400ab0b9c191828a80a801843b0ca7010e9178404b8b28166a3044606c2d991091c6a39b8a5613b80e1010289dd8e6225844b185860e4b002e2ca0715962e1cf83a6c22d981300cc4b1496492a22b4c14d09788db21b4a340098a8074⟩,
⟨302,0x3593a6f125836010e08003881a80ae018,34,0x32305150b9c1714229812e08144eec73105340b6636c86d295a6262a4bc496492c6258a4b089510e9b1c56116cb170066302639f05860e4b00e8005c6800b28⟩,
⟨450,0x6b274de24b07c836c1b0087038815c0a2019,19,0x3e83840984038432acb2e98223036604c6d90da51a00005c98a92f125924b1896112a2⟩,
⟨3682,0xda86b274de0f907403801b00d406483041740a9048822810e08003881600ae050,28,0x153c3a2c5608ec818f2523438207050d5a53b47d39606238a5e347a010cb305858b8b8c98223036604c7338da530163d3c87493b8⟩,
⟨302,0x1ac9d37892c1b008704001c40d4057,42,0x9d8897d0d5a03e83840e6221d22f0803801c20b1404b85860e4b277038ac74d845b2cba6088c0d981319e80c702d9910925442ca06d90da51a0038d47370e7c2c5c005cad3131529584bc403a0066⟩,
⟨302,0xd64e9bc4960d804381c40d4057,45,0xbc200e03d3c29c0f1f16185760a7217e52eca5f64bec17dd279a3b0c7158e9b1d90329c6d70dad1b5e3b38097181b302633d018e05b3165036c86d28d001c6a39b873e162e002e52b096492c6258a01d09510066⟩,
⟨102,0x6b244960d804381c40d4057,42,0x5848af128d03b0c7640e2b1d3625fc6d70daf01f4166052e8e4b0a7e14e053d13a4161a600009700663004575097894ac262a01d000b962e1cf85974c11181b302633d02d992a2165036c86d28d00⟩,
⟨116,0x3593a6f12583e41b40d806082000e206a02b8144060029,50,0x6558eaf0e4635483a00e01054437e467a8e8b1d860bb4a920ec8291a538084e94ef28fc5534a7c8bc2186a2f3461f0cb62d085c64c11181b302636946800e351cdc39f0b170ed922125e20bec0ee900cc4a88c0588112b5656646821499⟩,
⟨116,0x6b274de24b06d036015008003881a80ae018,32,0x2a9a52385e108be100201d0a4c95ab1d36204440207bc16185ff429c851a302658b867a0b281b64369468017d81dd25fe476d006622124a88acc8d04⟩,
⟨302,0x3593a6fcbb892c1800a803881a8080019,5,0x55f11d41e44bfe17fa⟩,
⟨450,0xd64e9bc4960da06c0304100071035015c0a2019,51,0x3abc6558d52130838042760df909cc33d47458ec32a482e90764148d29c053bca3f154d29f22f0861a8bcd187c32d8b8c9822303638d47370e7c1db24424bc417d81dd20198951180b0b1456acacc8d0429323a6c2cc0da51a0058b867a1813⟩,
⟨1115,0x35939ba12583e41c00d806a830413008604001600ae050,32,0x29c63b0cb04062e2c1616e4a4714850cd0354435686b20d5c1c387370e7c2c5c5b7cc11181b302616cc6d297d82fc83ba4bfc8eda22124a88ad59499⟩,
⟨116,0x3593a6f12583681b00a804001c40d4057,46,0x5318cf51d163b0c764148d29c051f8aa685d717841f58400855f10221ef022d81c2293204b8ad58e9b0b30162803a162e2e326088c0d981319e816cc5940db21b4a340076c97d81dd25fe476d006622124a88acc8d04⟩,
⟨1827,0x6b274df9bb12587e01fa0f906c02a00e206a03081680a0040,9,0xbc22a9a200440894e00f782c30c09962e⟩,
⟨116,0x1ac9d37892c1b40d805401c40d4057,33,0x2c304642f08aa68e1929c004b829c97fd0e463b0c74d8ca71b5c36b403a162e3036604c67a031c0b662ca06d90da51a005f6077497f91db4019888492a2⟩,
⟨1827,0x1ac9cdd83c015209b04c021810007903501840ae040,37,0xaf921ce3b8ca26945012e425e09c30df928d03b2067d0e8b12fa33c068409d11c1a3438b8298223036604c67a0d041c6a39b873e162e1dac5ddc774976d1daa44249db8b0c⟩,
⟨2006,0x6b274df978ca487201d00d805481c40c2051,12,0x216642945e10c35081231e45e68c3e08e431fc65b180b⟩,
⟨3682,0x11807d83500fe07b83c81d00d60648304152091,3,0x425085991c2⟩,
⟨3871,0x65dc4960980308084030011,5,0x50a084a10782d992a2⟩,
⟨4549,0xd64ea744960fe07b83d01d00e006c03541920c1054826010c08003e815c0a0018,29,0x11fb241e53e428a0c350c5c311c6a886ae1e3e1024731162e2dbe6088c0d98131a08369476c97601dd25f4c76a97f91db44424951053a⟩,
⟨4549,0x3593a6f12583681b008003881a80ae018,51,0x425049102ed117a08c85f98bc2238a1f58761948d29da5380ad58e2f1c563a6c39193b716185ff429c853a2c5c39f0c0d981319e80c702d98e67165036c86d28d001db25d80bc417d81dd25f4c76a97f91db4019888492a2301656646820074⟩,
⟨5051,0x1ac9d37e6e84960e8070036015208604001c40bc058,17,0x7d60d645fec38717fd2dbe6088c0d98131b643694bc40ee92ff23b6888492a2⟩,
⟨3682,0x8c03ec1a807f03dc1e80f207403701b00d606a83341920c10548218038010,5,0x120f23f60f7ca7c8e62⟩,
⟨450,0x1ac9d37892c1b40d804001c40d4057,54,0x161823217e62f087310c35188e354420b8ec3192e171c35914e003842c309dd8cf51d9058e0a4693c8277056ac7158e9b0b3016288e2962e1cf85b7cc11181b302633d018e05b3165036946800ed92ec05f6077497d31daa019888492a2301656646820074⟩,
⟨116,0xd64e9bc4960da06c01c40d4057,15,0x4ee074d8e2f1b5a3b380e10074302658b86d28d002fb03ba403312a2⟩,
⟨450,0x1ac9d37e6ec4960a803881a8074019,3,0x157c47007bc⟩,
⟨116,0x6b274de24b06c01c40d4057,47,0x3b209e68cf50d5a1ac83eb0e2b038436b876194e41d3616602c50b0c14f214d0966071b1de04b1496492f1262a01d0b6f98223036604c67a0b281b6436946800e351cdc39f0b1717882fb05f9077497f91db4019888492a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3682,0x3593a6ece881c40d403a014809003200a,9,0x2900fae158016088112d086088c0d9813⟩,
⟨102,0x359224b06c01c40d4057,60,0x45826101768cab2128528435694ed291a53807178e2b0f821ef873114992b563a6c17b05980b14566429c8a7e295c1c38ae917fd161a600003a17fc2ff45fe4bf017d32fb05d8076c8eda1dac3b5477480662c5c39f0b2e98223036604c67a0d04063816cc88492a2165036c86d28d00⟩,
⟨116,0x1ac9ce8892c1f00d804001c40ae029,19,0x241064d08d0103239a8b170e7c30345be0b8298223036604c6d28d001c6c38dc71c8066⟩,
⟨2252,0x1ac9d37e5d84960f907a03681b00c104381c40c2051,3,0x10284660472⟩,
⟨116,0xd64e9bf3a397612583681b008704001c40ae029,17,0x7db1932231446615ab00e85be0c11181b3026369468015991a082b3c5940066⟩,
⟨4549,0x1ac9d37892c1d20d805401c40ae018,45,0xaf728b414c802902e619ee248868e8bc211a0390070c96af2df0608871c8017159e2ca06538ec81b5e606cad58e9b1b5a01d03bb8a7310a821f4bfe053b0a5414e4bfe98132b3214e072180661b6436946800d04⟩,
⟨116,0xd64e9bc4960d805401c40ae018,49,0xbc201001fe411e08d02fb80188205070919ee5380c1211c52b563b0c74d8ca71b5c36b476700740eee2b3c00b97fc2b3214dc29505390a7614e0b2816f83044606cc098d0425442ca06d90da51a0029cc42a087d2ffa390c033180b⟩,
⟨4549,0x49611806002a00d606102c0100032005,6,0x3cf8a52021c52bc5678a73⟩,
⟨2308,0x1ac91258360150079038815c0a2005,21,0x1840f12261040b8c1711a031ec4820c3e18fe5be0b8298223036604c6d90da51a0029cc71c8066⟩,
⟨2308,0x1ac91258360150079038815c032005,25,0x5050d6411f038787890fb6326446209040adc36b4b2e96df2df06088c0d98131b6429cc033058a19e8369468000dc⟩,
⟨5246,0xd64e9bc4960f906d0360182087038815c0a2019,21,0xcaa20661c385e10c3511982f3461f0ca7196c36c86d28d001c860198c058017293256acacc8d04⟩,
⟨6183,0x359224b06c02a010007102c015c0a0005,26,0x3128c170bee31ec3340c8213081ac835701840e1e1e243ed8c99118a5b7cb7c18223036604c6d90da51a0029cc71c8066⟩,
⟨2774,0xd64e9bf37424b08003fc1fa0f906d036018209804381e80c20570280100052019,29,0x52178438644c20ad6304813b0384870d04a403d02b002c12cba5abcc11181b30260c702d991092544162867a00dc002e56acacc8d04⟩,
⟨6184,0xd64e9bc4cc24b07c83a40d605802b8140032005,12,0xa40b0c5e10e401c325abcc11181b30260c702d98e39⟩,
⟨2308,0x1ac9d37892c1b40d8054021c0e2057,54,0x323930404b25df049102be2fba232c205148e304860a04c217fa03085ff03c4879d15ac53047618ec81b5c36bc767182728fc56acacc8d0425440c702d98db214e638e472180dc29323a6c48211c5002e162867a007400cc36946800b282cba6088c0d9813⟩,
⟨2308,0xd64e9bc4960d8054021c0e2057,23,0x3d03bb853f2ba8241000b965d3044606cc0985b322124a88539885410fa390c033058a00e833d06d28d00⟩,
⟨116,0x6b274de24b06c02a00e2057,29,0x22d0ac00b043bb97fc0e1c5fe8bfc8eda1208162803a165d3044606cc098cf4063816cc88492a21b6436946800a7310a821f47218066⟩,
⟨116,0x359224b06c02a00e2057,18,0x87058a0a76005cbfe07a01c76391003a165d3044606cc098cf41b6436946800066⟩,
⟨2308,0xcdd092c4481c007f83a01b40c105d02c01520980440184080021,7,0x533057c8af80e221c2438e13b7⟩,
⟨2774,0xd64e9bc4960d803c81c40ae018,60,0x3ca3dac81b8fc12024191463c945a0cd0320835b06b2120832d8bb11760203a3c947ac13c51e9e2f0867c8be91b5a3438b1716df2df06088c0d981319e844249510e371c72602c29c053b276e006800b852a0ef8297829b8db21b4a34007218a7310a821f44100acf0a3c01d05940066⟩,
⟨6183,0x3593a6fcdd092c1f20da06c03041600a904c021c10007a03701840b2057,19,0x4f20bb294ed1e4a3b207a78d521a3a33c467997193044606c9db93da1cdc39f0b171813⟩,
⟨6185,0x6b274df9ba12583e41e80da06c03041740b0054821c10007a0388184080021,22,0x61a905918965cd438294ec2ec86090c160f460e121c70c0d92a21cce36c8c0593da1cdc39f0b171813⟩,
⟨2252,0xd64e9bc4960d804001c40ae018,51,0x4da098210da2ef819149e406680d5a1ac8c1498272dbe6088c0d9109254438dc71c853b276e1df052f053714e6215043e882027b439b873e162e119856acacc8d041d362b58c098acf0a3c01d0594052a0a725ff429c0e4300cc36c86d28d00⟩,
⟨2252,0x6b274de24b06c01c40ae018,40,0x282c38fc584935c298243687618ec8279036b86d78ece11984f6874d8ad60ef8297856785370a3c14e0c0d98131cdc39f0b17110925442ca06d90da51a0029cc42a087d1c8601984100074⟩,
⟨2774,0x1ac9ce8092c1b0079038815c032005,25,0xc7b194631fc35b86b20a0a261023e01140e1e5974b6f98223036604c6d90e3900cc162867a00dc1b5a3694680056e⟩,
⟨6183,0xcdd092c1e40e806d03601920c1054821c0e206102880e805c02c,5,0x3f3203a11c865b13b7⟩,
⟨6183,0xd64e9bc4960d804381e40e2057,47,0x261035b00fa12085d88792901d1eb0240849108c4304e4edc5678ad6278a3d3c5e10e4b19f22fa46d6962e2cba5be0c11181b302644249510b281b6429cc42a087d1c6e38e4721806600e8602c2c508cc19e836946800017⟩,
⟨6186,0x4cc0e003d01c40c2051,4,0x182e31ec61f0c7f⟩,
⟨6187,0xce8099849616007002000f406102c015c0a0020,8,0xc4a305c2fb8c7b0cd0320835906ae⟩,
⟨4136,0xd64e9bf3a024b11887201fa0f407403601920b8054821c0a0019,16,0x13810204910c351e4a40a07a796503044606cc0991092544602c00b9765⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨4136,0xd64e9bf3a024b06c021c0e2057,55,0x3c942040f4608f46094486805205862f08814178b2eca5f6c76193c8291c36b8767182b305456ac4c215992ff4045038795d42ff85abcb6f98223036341018e05b322124a886d90e3900cc16284660cf41b4a340000b93b827b43a6cc138e6e1cf858b803a1813⟩,
⟨6185,0x3593a6fcdd092c1f20f406d03601820b0054821c10007a0388184080021,3,0x60a43868db2⟩,
⟨5246,0xd64e9bc4960d804382000e2057,43,0xbb479282512eca14149e406b20d5a60a449108c52b5651f8acc8e4b2cba5b7cb7c18223036341071c8e430b1433d06d28d0001b8005c46613b827b43a6cc138e6e1cf858b803a1813159e40a05940066⟩,
⟨6185,0x19d111206d81fe0f906082c415209b04380d805c02c,9,0x147d12c8217041f10e727384e6888493b8⟩,
⟨4136,0x6b274de24b06c021c0e2057,48,0x12962978a340af0161260a407d070930585df0bb297712fb45f74a6094901d863b206d70daf1d9c51f8567902827b44ee074d9827002e39b873e162e2cba6088c0d981325442ca06d90da51a0029cc42a087d1c86019803a08cc⟩,
⟨5051,0xd64e9bc4960d804001e40e2057,55,0x17c42a086680d5c252c9dd87d621200bb49e2822d178415b85f4962e2cba5b7cb7c18223036604c18e05b32ff65ff42c508cc19e83b64bb017881dd21c386d90da51a001df052f14ae1c8629cc42a087d104001d056797fc2ff45fe476d102822124a885940066⟩,
⟨1115,0x6b274de24b06c02000e2057,34,0x3eb13da08b63a6c9dd98131cdc39f0b170db22ff65ff403a058a119833d06d28d002f103ba4acc8ef01c86341056797fc2ff45fe476d102822124a885940066⟩,
⟨1115,0x3593a6f12583600e2057,27,0x53809ed0ec31d3636b86d6845b159e5ff0bfd17f92fb03b6877490283036604c7370e7c2c5c44249510b281b4a34000330074⟩,
⟨102,0x1ac912583600e2057,50,0xa340ec812824dd46d786ad27b44048c15982a1d3620884c20ad60b141e8452e869c002e147838794af2ff82c3871d8e4408b6208003a0e3910fa21507228a7300cc36c86d28d001cdc39f0b17165d2dbe6088c0d981319e844249510b28⟩,
⟨116,0xd64e9bc4960a804001e40e206a030015c030005,10,0x29487bc17841fb40d48a2619e8399c6928066⟩,
⟨1115,0x1b23d37892c1c20d905401e00e206a0300168030005,23,0x2f4002a898405cc0c085f987bc1784040029c12c92a7c4a406b18e9b2d085abcc11181b25440c702d98d25⟩,
⟨2006,0x35939d012583640c0018,4,0x1b0414ecaea17fc⟩,
⟨2252,0x6b274de24b06002a00e206a030015c030005,19,0x1f400bd0bc20a521e4458616843044606c5940e0d08b6369467a18131cce58b83eb0066⟩,
⟨2774,0x1a9d12584001fe0fd07083701820a003881800a2049,14,0xbbe13292f7251a0a2e0d9928b455f461c0c7918f62f285e40cb6⟩,
⟨394,0x6b274df9ba12584001fe0fd06081e40e206a030015c030005,35,0x26104c78c38145004f06fa0dd718f62e4c5c78b9f00c0069402a8ad603142f0829496af2e0a6088c0d981319e82ca069292c300cc4a886820da530163834733962e⟩,
⟨3328,0xd64e9bc4960a804c01c40d406002b8144030005,42,0x6cc91b92f701028bf4053402ac4b1897893152a7605b04840cb625864a886820e351cdc39f03f680bf0f7806284660ec81cbe3b0c72f0ece00e85a10c11181b1c1a116c6d2806619e8604c733962e⟩,
⟨342,0x6b274de24b05402600e206a030015c030005,45,0xd9923725ee020517e80a68055808012c625e24c54a97953b178405706800d2525864a886820e351cdc39f03f680bf0f7806284660ec81cbe3b0c72f0ece00e85a10c11181b1c1a116c6d2806619e8604c733962e⟩,
⟨116,0x3593a6f12582a00e206a030015c030005,24,0x2f405b05e1128002ac1fb43de018a11983b207618e5f1cbc3b3803a0e0d08b658b8c0d981319e8399c0330da5⟩,
⟨342,0x3593a6f12581e40e206a02b8124032005,24,0x130830e02760c7b01c62f285e400702cba608867a031c0b663494033056e1d8639787640e5f0b10399cc0d9813⟩,
⟨394,0x12584602000fd07083701b60d006082a00c005801c00a0032005,19,0x1ee88e511c6264e5f94bbe17b52f7236648dc840a013a574cae907bc2ba84b2496312a2⟩,
⟨394,0x3593a6f12582a00f207103501800ae005,37,0x13272fca5df0bda97b91b322458491055f0314047c96312c92ba854bca9d8bc202ac3b0c72f0ece0adc1620b2e98223036604c7338b281a4a4b0c03312a21a0836942cf8074⟩,
⟨116,0x1ac9d37892c15007103501800ae005,26,0x129056909d826105e802c300e02f08964953e1ac63a6c0c500dc00e85974c11181b302633d0951031c0b6634940330da5⟩,
⟨394,0x1a6fcbb892c2500d906002a00f20710350180080018,8,0x17841f40294879111d42c30bfe17fa⟩,
⟨1115,0x6b2737597712583640c0018,4,0x1b0414e4ae917fd⟩,
⟨1375,0x1ac9d37e5dc4960e106c82a013007903881a8052018,11,0x14d097893152a762f083e8051a2d086088c0d9813⟩,
⟨394,0x3593a6f12582a00f207103501800ae018,38,0x3e8092217844c88940126324e0157c7640ec31cbe287c51307ed03143834b1716842e0a6088c0d981319e8399c5940d251b4a5ddc77480170f78116cbfc801800e844249510066⟩,
⟨394,0x1ac9d37892c15007103501800ae018,15,0x14d097893152520358c74d818a302601986d297f9003001d088492a2⟩,
⟨1375,0x3593a6fcbb892c1b60a804301c40d4019,5,0x1c214f23bc09789315⟩,
⟨2252,0x1ac9d4ee5244961fc0cd03681820a803c81c40d406002b812408c019,32,0x15ac0ae856312b91d903b0c72f8e5e19fc1620706962e2cba5abcc11181b3026399c5940d2525864a886d297f90b3e5694acc8d0400cc0b0c18e05b3⟩,
⟨116,0xd64e9bc4960a803881a80c0057,25,0xd63119808905e1153b0abe04b80c517442fc85fe476b0ee90030000000b8074063816cc88492a2165001986d2980b⟩,
⟨302,0x1babd4e892c1fa0e106e030414008003c81c40d606803001600ae049,10,0x56b0ec8193433c0b7c1705304438d871b8cff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨394,0x1ac9d37892c15007903881800ae018,56,0x2f703664bbd957d263431e4a2d0b8f00a4069476409081cbe04b8a6087fd122c2488761840a0520287c05f87ed19fe5a10b5797053044606cc098d25258634106d2980b1c722b3c59407f905cc2f08294879e027e0060bfc845b1c8644249510a7310fa01d03eb0066⟩,
⟨394,0xd64e9bc4960a803881800ae018,10,0x29c12901ac63a6c0c5181300cc36947218074⟩,
⟨1009,0xd64e9bc4960e106002a00f2071035815c032005,30,0x35081c07e21e7cacc8a5201a25750a578acf1cdc39f0b17165d2d086088c0d98131a080c702d98e6716503494033180d301429cc2cf8ea2⟩,
⟨2045,0x6eaf53a24b08003841b80c103c81c40c005802b8124032005,17,0xad6034a3b2076185031cbe1c7050f80e3022a04045fb165d2d5e5c14c11056e⟩,
⟨1009,0x1ac9d37892c15007903881800ae005,52,0x26425170bbe094b2f723b0c2760d991244287c12911b900d42070160840a0f3c0274ae995d2258c5750a97953b17841ff467f83f101b839b873e162e2cba5a10b8298223036604c18e05b31cce34949618066254434106d2980b1c8601d02b7018a⟩,
⟨1009,0xd64e9bc4960a803c81c40c0057,46,0x2b38291159e12d0bfe071c04a452b8bfd026b2eee0b04bfc82101de03b5877480130030000000b83f10adc3a887370e7c2c5c5974c11181b30260c702d991092544399c5940d2500cc3694539885410fa390c03a018a⟩,
⟨116,0x6b274de24b05401c40c0057,34,0x290bd009f2038c02407f90ac00b0c00b879e17843bc096495d42a7c358c74d83f10314390c71c80742cba5a10b5798223036604c951031c0b6634940330da5⟩,
⟨394,0x6b274dfa40cfe892c1b409104381e40e206a030015c0a2005,51,0x50688b59411237e2194bdb87630eea3664a2d09840ea63da0abe8c38172633e863c8c7b03602f285e40cb4196632d873e182225864a88682180b00e83834733962e031236085940cf41d8606a07670ec81cbe06a45e1153b00cc3694c0d9813⟩,
⟨1009,0x3593a6f12581e40e206a02b8140092005,30,0x4c2098f187028a009e0df41bae31ec0300b93171e2e7c02a81a52d5e5c14c110cf41a4a01987068e672c5c3b0c0d40ec81cbe06a4c0d9813⟩,
⟨394,0x6b274de24b06d01e40e206a030015c030005,41,0x18a1db4294820517f90a6e116c2870b0c15ac0fc47640e5f1d9c3b0c0d481a80312033c5e1153b1b04606cc098cf40b66442469292c300cc4a886820da53016600828f007416503834733962e⟩,
⟨1383,0x6b274de24b06001e40e206a030015c030005,32,0x2f7236647bc0cb61d9c10281fc03f10352033c9328bc20a703bc0294845b14fa2c3067a0b281a4a4b0c0330d041b4a01d07068e672c5c4b180c512a2⟩,
⟨2045,0xd64892c2000fd07d03c01bc0dc06803241820a9050021c0f206c0350180080005,16,0x213640e4bc501c32bee5ed8aec14e21b322bccc09962e1b4a4f147a794c1⟩,
⟨2252,0xd64e6ec1b60c906082a413608704001e40e206a03001600ae005,38,0xabf937d2ae85fb060a12bd207204f0a740df91bae51a08090ec819f43a2c4be8984149a1d006780d0813b62898b8298223036604c67a0da51c6a39b873e0e0d1cce58b896493c5⟩,
⟨2045,0x6b2449610007e83e81e00de06e03401920c1054828010e0790350180080005,5,0xe4f2bb01ff457994c1⟩,
⟨3326,0x1e40e1064830417c0bc05802a4114040,3,0x2c1487093b7⟩,
⟨3328,0x19bb06082e8162028,3,0x29783c707c3⟩,
⟨394,0x6b274de24b06481e40e206a030015c030005,50,0x4c78a2813a6378c4be94e228d05fa467f10e21a0053047640ec31cbe397876708cc1db45fe429a12800a525c14c11181b302644245940d25258601986820da5104038d47370e7c1c1a399cb17131529584bc4964818a25444edc2b38074⟩,
⟨393,0x3593a6f12581e40e206a030015c030005,23,0x6249328ad61d90397c7670ec307e206a40d40bc20314159cc0d981319e82ca09618066254434106d2980b⟩,
⟨394,0x6b272ee24b0708364192018,5,0x53425e24c54940153b⟩,
⟨1383,0xda86c8f3760f007082a413609804302000f206a03401600ae040,27,0x2c00771945012e425e09c314e81bf251a07640cfa1d1625f46780d0813b65c14c11181b1a085ddc774976d1daa44249db8b0c⟩,
⟨1383,0xd64e6ef29224b06d02a410c07903881a80c0057,35,0x2be08738ac625723b0c72f0ece0ace56946c115992cba6088c0d98131a4a4b0c0330d041b4a38d47370e7c1c1a399cb1717e41dd25d1076b110925444edc5860b28⟩,
⟨393,0x1ac9d37892c0f207103501800ae018,48,0x299453a0a340ec81d1625f46780d0813a03978761932124c6439c92992c6259252b02b3818a276e2c3022d97eb2f465ddcbfc8ed61daa3ba400c001703123834751162e2e0a6088c0d981322124a887338b281a4a01986d28074⟩,
⟨393,0xd64e9bc49607103501800ae018,46,0x57d0f002ef45cd4b9317632ec85d84bb0182c1e8c46e420500cf00303b6868017f917e62c3029a0bc20a704bc4a5613152a7c57089dc12901c56358c74d8189302658b873e0cf422124a885940d2500cc36944100074⟩,
⟨302,0x6eaf53a24b07083701820a004001e40e206b03001600ae049,13,0xc7b19462f284c20d3f025c32644e796f82e0a608871c8bf6⟩,
⟨2252,0x1babd4ee5d84960e106e02a413007903881ac0c005802b8124080018,38,0x668c35081455848ef8d992afa31e45c797b8034a5dec56b13191d903b0c72f8e5e025c1df052f05370a3a5abcc11082014e6215043e8e4300305fe488492a219fe2b3c28f0bf6⟩,
⟨302,0xd64e9bc49607903881800ae018,51,0x42109c7936f2bee3bccbb114bb29c45de0bbc8af326325304761877c1cbc574c96494ac025c36087a59263119833fcb17181b302634949618d041b4a602c410085410fa4edc567851e165001d05e105291db45fe422d8e430312019888492a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨302,0x6b274de24b03881800ae018,10,0x29c12901ac63a6c0970e430312604c0330da5⟩,
⟨393,0x1ac9d37892c1b407903881a80c0057,53,0x113d22464b9061a860a16e612b438b17fd05740ac812917480ace5fe411202101dd21c7000c0000002e0bdc0ab02c317844854a9d95992cba5abcc110d04063816cc88492a21a4a01986d2980b00e8167c706962e0adc3b0c72f0588025c399cc0d9813⟩,
⟨1383,0x2000e807083781b80d006482c01520a0048822810e060,6,0x7b60f6021ba5cd8bdc8d99⟩,
⟨2252,0x36a1ac9d37892c1b60c906002040f207103401800ae005,57,0xe602ae055d096401ef2fd25d906f190cb1e4a28a080913ad0a0c14244bf898408f803e438e056707f010287a78a52013a3bc0ae90a7d16185974b82982222122ca069292c31a0815b87670ec31cbc606cc0994ac258c4a88c0115d40034037009713c500e854bc0330da5⟩,
⟨2045,0x6b2737424b08003f41e00dc06d83401920c105481e40d406002c0100032005,15,0x46e420507fd013a3bc0ae9165d3044606cc098da50adc4b2496312a2⟩,
⟨342,0x1ac9d37892c0f207103501800ae005,44,0x1f225f438e1468264233f88708d000ffa53049db88cc2a5e2f080ab165d304444245940d25258601989510d041b4a208003a0e351cdc39f0706962e1d9c3b0c72f0ec81cbe16200970e673036604ca560189⟩,
⟨342,0xd64e9bc49607903881a80c0057,39,0xaf8204822d23721c7098c8d0016185ddc7780ee90030005c0ab12cc25e252b098a81891d8639782b705882cba6088c0d9813063816cc88492a21cce2ca069280661b4a208003a012e⟩,
⟨393,0x3593a6f12583e80e206a02b8124032005,15,0x38c2b484ec13082f40038165d3044606cc098cf4063816cc6928066⟩,
⟨342,0x6b274de24b03881a80c0057,43,0x46e42048d9908d432d815d0b0c2f6808907780ee90030000000b818905862fcc9660bc2258c4b2497893152a7c57086b18e9b02ac5abcc11181b30260c702d99109165034949618066254434106d2812e⟩,
⟨273,0x375624b03c81c40d605802b8124032005,14,0xd289080a06045407181112cba5abc7618a1f17ec15b8b829822⟩,
⟨2045,0x3593a6f12583841b407903881ac0ae019,52,0x227a448c9718acf186a1828bfe0b73095a5fe815d02b204a45d2038b17f90448084077480180000005c0888ec30e38287c17b8bf605862f0890a953b2b325974b5797053044606cc098d04063816cc88492a216503494033180b0b3e5ff4721856e⟩,
⟨2045,0x6b274de24b03c81c40c0057,38,0x2b393c523b046e45e1040a0222027467f877c002e2b3cae98ef02ba44b18aea07fd0adc5974c11181b302644245940d25258601989510d041b4a208003a012e10a821f47218156⟩,
⟨1520,0x359224b06d81ac0ba05802b8124070019,14,0x2f805c2007c0bdcb2e98223036604c00b8ef01c860b0c18e05b3⟩,
⟨1520,0x359224b07e036c10006b02c015c092019,12,0x1518293452185f01a7e5c48c110e361c723b0cc0d9813⟩,
⟨2252,0x6b274de24b05001c40c0057,52,0xe2803e48f2094b28b451ac73205f01b325fbcbdc90d815ea5974c11181b221234949618d040b3e04b89ed0e6e1cf858b8ae112f125924b189510bc22a7c3a6cc098da5002e3bc03be15d31c8621f442a082000e82b3caea0d630ffa01985940156⟩,
⟨116,0x3593a6f12581c40c0057,63,0x51a0a2d8ec82c6c35482f8090d00f60230029024e08d41418281850512962610205025101f246e438e08cc01b80b0c00b8acf1784574c77815d2258c4b24aea153e27b44ee06b18e9b0ffa390c71c8e3702ac04b803a0e6e1cf858b8b28165d2d5e5c64c11181b30264a8818e05b3165034940330da5⟩,
⟨302,0x6b274dd9d112584001b40c805e02a013008704081e40e20510240100030005,29,0x1980e4405c04bf145c0a3e32cc65b0093017e055cbfe9800161a0bb40320290027a38347338e442c5c1fb43df08cd2d086088c0d9813⟩,
⟨342,0xd64e9bb3a20c805b02a00f207102400e8060005,20,0x330214439101700eae25f80a50064052004f47068e671c8858b83f687be2d086088c0d9813⟩,
⟨126,0x1ac91258368150071030015c090018,64,0x29a20a44c2007e1cc030d463c957423ba477c28f945c02ac04b8a608ec300b20bb450f8a2601260a400b681570fda02fc09e88cd0f7c5a10b8298223036604c69297fd161a2ca076d00182ff2116c88495be0a1c36082d99800254438346690d2e19e833587338e4400e858b85e098030fac54ec0330da5⟩,
⟨302,0x3647a6ece887041e00c105802a410e08003c81a00b0057,21,0x108426ca25504bc146820243b20745897e19e034204ed97053044606c72213b72ed85ddcbb11779⟩,
⟨343,0x1ac9d4ee9bb3a224b0d406683200ed07083681820a9050026012208703c81a0030005,15,0x30d48ee81b80a5660b07a318131c6a39107370e7c2c5c4e9029b9800⟩,
⟨1520,0x1ac9d4ee6e833819a07f83f41c20df06d02f01740a004d826012809003c81c40d806a0180060022005,22,0xcc00641bae08d86440388117e448c1d88471254631e498b157d2ca05be0c11181b30263834733962e⟩,
⟨2045,0x1ac911287f82000ff07703b41bc0c105b82c0152087,11,0x58209b9947b299051a080918131cdc39f0b1713b7⟩,
⟨343,0x1ac912583f41b4071030015c090018,81,0xa28131e378cab813ab13a6511c4bf07fd1ca822fc65b0d990be0102861901571d90397c0970e4f2f705cd4be097492ec45fa8ba10af42ef65de0bbc977715e6539c98c94c12df05c1469292c31c6a39b873e0eda242a5664682018b00305fe422d910925445974c11181b302638346690d2e19e833587338e442c5c2f04c01953b1b4a4edc9d2007e0a6e3608c000b0d0fac01985940074⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨126,0xd64892c1b4071030015c090018,43,0x2bf4a7414681d9025f80970cf013a039787618157274801f8b828d25161a3b680c580182ff2116c88492a216505974c11181b302614dc6c118001c1a33486970cf419ac36947338e440fac019803a162e⟩,
⟨343,0x12584a00f206802480c0052005,4,0x5200b983f6813d⟩,
⟨126,0x6b244960da03881800ae018,56,0x20144d78b040de31c0e37940d817621c9e5de457a13b70f201f043df01571d9c3b0c0bd01a9035001f87068537031633486c10d2e2b325974b4218223036604c67a0cd61a08399c6d28b0d165038d472207d61cdc39f0b170eda00305fe422d980000e8019888492a2⟩,
⟨342,0xd64892c150071030015c090018,62,0xa7115f72fca4af4bbc17ea265241b076191ab05da51a07df8ec8143e1028148015602da1f443f680bf027a1f5c3df16842df05c14c11181b1a4a4b0c6820eda00305fe422d910925924a8853e927024c62c3459412801c1a39a8948053800fc60006d2981a302639f07338e440fac019803a162e⟩,
⟨365,0x6b244960fd07d03841b80c105d02e01600a9050022010e040,18,0x842138f2bee4dbc779976229c452ecbbc177915e64c84a7394c1302658b888492a2⟩,
⟨302,0x6b244960a903881800ae018,45,0xf1026343b204bf012e19e0274072f0ec302da3d2c9d217053044606c69292c31a083b68bfc845b221252b096492a224e0498c5868b281c1a39a8948053800fc60006d2981a302639f07338e440fac019803a162e⟩,
⟨126,0x359224b03881800ae018,30,0xab87d702ac1ef80970e0d1cd44a4053e853800fc0060bfc8e4408b61f58b170e7c30345a10c11181b302644249510e6700cc3694c000074⟩,
⟨115,0x1ac9d37030015009803881a808000a,5,0x1700e63bc448c0b0e⟩,
⟨272,0x6b273a224b06d02a00e206a030015c090005,76,0x22d617cc9ee16211bc225c8a5d94e32edc5fa4bbd0af812864c68a34145c12fc37c027605090eea121c2e2825204ae012048107d70fb8248809e82c102201ef8b420d2525864a88a9d95a52b32341071a8e6e1cf83b387640e5f0b105304039831c0b663b0c50f8e0d1cce58b82b7170501b8062c2cf807e19a434b867a0cd600cc01d06d28b282cba6088c0d9813⟩,
⟨147,0x34dc24b094030416209804881a0020005,2,0x498922⟩,
⟨302,0x1a9d133092c3c010007f83841b80a003d01c40c0051,4,0x2afa366465a8cb6⟩,
⟨342,0xd3769004521e00db064025010007f83ec1dc0ed07083701a00be05d02dc1600a8050024410e06001b00c0050019,8,0x22d625582b287b82bca45406cc8f5e⟩,
⟨302,0x6f5f53ba6ed20092c4521e00db06402000ff07d83b41c20dc05f02e816e0b0054028012208703d01c40d006001b00c0050019,12,0x1d5655d08ee91df02ac395045f812e13085a10b7c0e4f⟩,
⟨302,0x6b2753ba4012583681740b805802a014009104381c40d406002b80c005000c,65,0x3500f021d1854b8de1146228a04e9812e28d051248f60eb626b6393ca5d94e32f705cd4bf2976e2ef45decbbc0af82642349496192a22b4a4854acc8d041c6a39b873e0ece1d90397c2c414c100e6167c03a0b28063816cc7618a1f1c1a399cb17056e00fc33486970cf419ac01986d297053044606cc099805⟩,
⟨302,0xd64892c1b40a804381c40d406002b8120060005,73,0x10500bd23d989f6864715fa21942e58ac10ec6137026782ed127a375c1290a31145013b04e980fb0f0c51700970bc10f801efc0358e7c2d225c149510ece0b1003700c583800adc349452e94af14fe024c20517fa2ff8034408815be301a2f0ca9d965d00e62ca018e05b31c1a399c6690d2e19e833580330da52c5c167c03f00742d086088c0d9813⟩,
⟨342,0xdebe9bb3a024b0e004001fe0e106082f01600a805001e40b005702000c4032014,23,0x1d8826a09d310ca1e183df82dd09d20998323941626102b0457e931a2cba5a442cf856e2ff82974a578a7f⟩,
⟨378,0x1a6ed20092c2500b605401c40d003a01b00c4032005,6,0x41107c600d21e1818e05b3⟩,
⟨424,0x19e07f838417c0b7050027c122087,3,0x3d8898b0f64⟩,
⟨424,0xdebe9bb3a024b0cf067033419007f83841b40c105e02c01500a004a024410e07a03881a00b003801b00c4032005,21,0x15741e063aac176919e04cc4a8c32381a828d005e84c2165d2d084a882cf80dc2ff82974a578a7f⟩,
⟨302,0x6b244960da054021c0e206a030015c090005,91,0x19902fb84e60b842e641b18c79186a3c0cab8006405da378c6eb8252145013b04e980fb03503ad8a5d94e32e6a5f94ba497422e9c5decbbc177702ac2f044840919121e04b8b5e12c32544569490a95991a0838d47370e7c1d9c3b2072f858829823b0c50f970501b8062c1c0056e1a4a024c20517fa2ff8034408815be301a2f0ca9d965d00e62ca018e05b31c1a399c6690d2e19e833580330da52c5c167c03f00742d086088c0d9813⟩,
⟨272,0x359224b06d02a00e206a030015c090005,8,0x1db404b8bfc97fa2ff8044088492a2⟩,
⟨272,0x1ac9125836815007103501800ae048,33,0xe6209685ff01290a7e2ff40b04bfc82100f460060000001702205974c11181b30260c702d9910925443494c0000740adc33486970cf419ac01986d2807e⟩,
⟨272,0xd64892c1b40a803881800ae048,67,0x2e3463c89081ad634200bd0f640a0c140c2760505022c191c1290717007c037052e8a2100d4207007a02c1002e4cd4a578bc1161c1e8071d8e441c8c302c71b8e4514e604407370e7c2c5c5974b4216c32e0a6088c0d9813063816cc8848e671650349496192a21a0801d02cf953b0adc33486970cf419ac01986d2807e⟩,
⟨278,0x1b50d6488743500ed05d02c015208a03e01e40d005802b80dc032014,17,0x108b21be58001768de11bc6094851404ec13a639f0b2e97053044606cc09856e⟩,
⟨302,0xd6488941da0e605c02c01520a6,6,0xb041373302639b873e162e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨342,0x35939d1125836815207103501800ae005,61,0x108426ca25504b2947b025c51a0809097e022c3b58bb1176e2eee2be03c813a425722bcca608af4276e2c348848d2525864a88ad295991a08208006e018b0b3e01d0594165d1c6a39b873e0ece1d86287c706962e0adc5c14c110ec81cbe162003f0e6719a434b867a0cd600cc3694c0d9813⟩,
⟨378,0x67404cc24b0c803fc1fa0e10580280110010,13,0xeab1d6c55d020304031e06102876d17f92ff45ff088492a2⟩,
⟨424,0xd64e8fb3a024b07f83f41c20b0054828006c010,26,0xafb8fa228224d7887590841f365d88b99973102f440489d689821308604cb1714af1e8c102876d17f92ff45ff088492a2⟩,
⟨425,0x36a1ac9d1f674049610007f83d01c20d905b02c01520a003e01e40d006702b8064028010,41,0x14ba2930045883f97622fca21a0b9997322e621d8c0bd04cf28b45a449618d04295e3d182050eda2ff25fe8bfe1109254413b049e8a3126bc378c51409d303503b0cb829822303634942b71813⟩,
⟨424,0x359224b06d03000e206a030015c090005,80,0x22c23f047b206470cc813985cc8c791e065cd4ba717642ec03e6080913ad03524d786f18dd7145013b04e981a817822c285870d252b4a566468200dc031638d47370e7c1d9c3b0c50f8e0d2c5c15b8b828ec81cbe16207338cd21a5c33d066b0f461db45fe488492a215ca1028bfd17fc01a256f8c068bc32a7601986d2859f00fc5974c11181b3026297453f94af02ac044003a0b28⟩,
⟨278,0x1ac912583680e206a030015c090005,64,0x130805e808b17352ec45decbbb8af826322bd09db81a815ca3d1876d040a2ff22974bfd00d114fe52bcbfe01561d903b0c72f8ece143e16207068e351cdc39f0b17170522124a887338d252b323410adf056e301a2f0ca9d811001b8062c2cf807e19a434b867a0cd600cc01d06d28b282cba6088c0d9813⟩,
⟨278,0xd64892c1b4071030015c090005,63,0x4d949d59084080c404cb9a97c115e65820bbd977829822bd03ce0ec3143e3864c160f462ec4102857c17fa07da4edc67f80d1295e5ff05870e3b1c88391408b018b1cdc39f0b17165d2e0a6088c0d98131cce2ca003a059f2b323410adf056e19a434b867a0cd600fc60345e1953b00cc36944100110⟩,
⟨272,0x6b244960da03881800ae048,33,0xaf821ce28849db94ae2668383458717f91c763b587788018002e0458088056e19a434b8b17181b302633d066b11092544399c59400661b4a600003a007e⟩,
⟨278,0x1ac9d3767440e203a0148064014005,8,0xfae01ac73e16843044606cc098e44⟩,
⟨342,0x6b244960db03c81c40c0057,42,0xb68f461d86102850f809d031638342b7162e2cba5c14c11181b3026399c69292c300cc34106d2859f25924a88ae90e440f8252b09db87be022c005c7780a7d300001f818e05b3161a57505940074⟩,
⟨395,0x3757a6e12587f81f80f9070836c1a20c103881a00c0036,12,0x116e399048a946b23c825f84c215d425924b189510cb6⟩,
⟨395,0xd64892c1b60a003881a00c0057,53,0x177a15f65d8c388982c1e8c1c5007c818b1b325fbcbdc90d815ea5974c11181b221234949618d040b3e4bc496312a2300860083e094ac276e2c345940e2b1c8858b83df0116002e3bc053e980000fc0c702d980742ba839f0ae10e9b02ac604c0330da5⟩,
⟨424,0x6f5f4dc24b070836c1820a103881600ae019,24,0xb700204274824304a211dc15f09840814245407c91b90e385940b2e831c0b664b2495115d201b8005c7781800⟩,
⟨103,0x353ba6e133092c2200e106d83440e2019,19,0x55d0ab08c37186a019c48a871423c80c702d9859f25e24b2495115d2002e3bc0c000cb6⟩,
⟨103,0x359224b03881800ae048,58,0xbbd0afb2ec63e30c16071401f251684c200671b325ee486c01a8178254f8ae10e2b1d3605589db87c10f7c0458c020017161a3910c01980214fa3bc096315d425e252b0088162e1cf85940b2e98223036604c18e05b322122ca069292c300cc4a886820da5300001d02cf807e⟩,
⟨272,0x6b2449607903881800ae005,27,0x31ec61c0ec813082f285e40e5f09d801bc08a80e30222597418e05b31a4a01987618a1f0adc01f85fb00672e0a6088c0d9813⟩,
⟨272,0x359224b06d01c40c0057,57,0x2a30f205ff04840af623a22b14a570a7e2ff40ae82c417442eee2c3838b17f9044838ec76b0ee91de20060000001702203b0c38e0a1f05ee2fd82b70cd21a5c5a10b5797053044606cc098cf419ac44249510e67165034940330da5300001d02cf82c300ce01f818e05b3⟩,
⟨103,0x1ac912581c40c0057,18,0xc581a817e02c3472215d40220019c03f00741b4a39f0c11181b30262ca06928066⟩,
⟨116,0x6b274de24b0648310180079038815c030005,51,0x475884d8c35207204f0bc68df91bae3b689e290cb19f4101cbfc8791149e29343a00d0708f414e44010a3d1c1a38d429b8cfd2ffa2b3c5860e6e1cf858b8b8298223036604c67a11092544399c5940d2500cc371cc058dad2ff814ec6d90067⟩,
⟨126,0x19a4133092c2c00ff07e83341920c105f02e014009104001c40c205e02c0130080018,23,0x145482b05c72e6a3da063f977b2ae831ec5800c3829dc53042d98dc7080e11e876d17f90a7236c888492a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨126,0x6b274de24b06483041500a004a01e40e206a034015c098018,61,0x176c12ac5d208231122227a4b8c28a862e150c3b0c03f14681db4293820397f914bc14e429b850e2ffa475823d07bc0d8c5b7c2d9910916504b0c9510d041b8e5ff029d8db21d1633e867b0d07130827447640cf01a4a0198b8298223036604c4010a43149e28f46d680671cce33d061a980b⟩,
⟨272,0x1b50d3783a019a0c906303101820b80548244114088,5,0x178d213643888eb11c2⟩,
⟨273,0xd4e89984960ff07e83a01920c6062030417c0b80500220098040,7,0x5e28bbc909b160030cca7714c1⟩,
⟨277,0x1babcdd89984960fc06082c410007103401940c2028,6,0x65592ba1170340049112a2⟩,
⟨272,0x6b274de24b06483101820a9050021c0f207103501a00ae04c,45,0x145015f225448708115022251a04be8cfd022040e47a7910925442ca06e38e8b130827447640cf01004375c6fc8e351cdc39f0b170cfa1a0e349403317053044606cc098a4f147a36b40338e6719e830d4c0593c5⟩,
⟨126,0x3593a6f12583541920c105001e40e206a034015c098018,17,0x5392ffa5fe43918eda022001f888492a21cce2ca06d91509242a01986d68067⟩,
⟨272,0xd64e9bc4960c105402840f2071035015c050018,6,0x29907bc0d8c371c6d90067⟩,
⟨273,0x1ec0ee074039c1a00c90630310152087,5,0x178c26fe426c8098f4f⟩,
⟨126,0xd64e9bc4960d506481e40e206a034015c030005,51,0xf543918111278a0440abf951418f211c863f86b20d6c1c7003f013c0e8037e46fa0dd7100428f471a8e6e1cf858b8b6f8cf42544399c5940dc71b64602c03a15091d1633e867b0d07130827447640cf01a4a01986d680672e0a6088c0d9813⟩,
⟨126,0x6b274de24b06a83240f2071034015c030005,14,0xc150c991c7201f84c209d12df05c14c11181b3026371c6d68067⟩,
⟨272,0xdd5892c4481c007f83681820ba05c02c014008003d01e40d8040,8,0x15342a3457c8e8529983b0c57c1322⟩,
⟨116,0x1ac9d37892c1b40c9038815c030005,67,0x54a861a909b0c4a40dc2858c790cd0320835706b208e40f64299011012085e30bb117641e4a43843be0a5e276e3d3c29b8cf90f3c14a87218e391c6e38d843e885414e6205c7068e1900fc01d0b6f9822303616cc88492a21cce2ca06928dc72a125664682180b1b5a39a8a9e80663034604cb170e7c2ff814ec6d90067⟩,
⟨116,0xd64e9bc4960da06481c40ae018,26,0x39187bc2ffa14e44010e0d2ff214a800c001700e833d088492a21cce2ca06d90dad1cd454f4033181a302658b873e0067⟩,
⟨126,0xdeb83800f207103581a00c2057,8,0x3054261064c89d12df05c146d68e39⟩,
⟨273,0x1ac9ce8092c10007a038815c032005,14,0xc15982a1308045038796df3044606cc098d2500cc371c6d90067⟩,
⟨277,0x1ac912583fc1d00da06483041520a004382000f40790360120080031,13,0x176202203c948708902124458b8c0d981322124a889db8f4f⟩,
⟨277,0xd64892c1fe0e806d03241820a9050021c0f20710358184090040,25,0x1102ec44c6c79290e107e611c846281151e9e58b8b7c18223036604c88492a21b5a29cc42a087d1c6c38e472193b7⟩,
⟨272,0x6b244960ff07403681920c105482800f20710358184090040,18,0x8738110295c5fe4bbb8eda1dac3ba408a981b302644249510dad1c6c38e472193b7⟩,
⟨277,0xd64e9bc4960da038815c090005,39,0x1ac8c150505130811f007d071c02201e78567811101b85974b6f8b281a4a15b867c8e391b5a38dc70c881700fc166003a0cf41b8e019cc11181b1cd454f45e100663034604cb170e7c⟩,
⟨116,0x6b274de24b06d01c40ae048,54,0x8d884090220182815f0acf097e08b4bfe070e2ff45fe410800130030000008a88171c3201f8bfd97fd19f2390c71c8e3710fa2150539856e0b3001d06d68e6a2a7a2f08b170e7c30345974c11181b302633d018e05b322124a885940d2500cc371c6d90067⟩,
⟨126,0x6b274dc24b03c81c40ae018,19,0x60986940cfc19e8371c7220b0d2ff814ec5940eda2ff214e4bfe98001b64019c88492a2⟩,
⟨272,0xd64e6eb2ec24b04802000e206a03080e8060029,15,0x11c81f7812a0e125a10c11181b302636c8bfe80182ff244249510811⟩,
⟨277,0x1babd37092c2000f606d02e01600a004881fc0e2061028810006c018,37,0x113c0a6a3d7852d93052e6a2550bbd851f15f653047618eaf195660a84bf09841b8e14382d98eda2ff214e4bfe910925446010c01176e15f02c34bfe053b0a6e36c8c000cb6⟩,
⟨277,0x1ac912583f81d20da054028010007102b8144090018,47,0x5304464889d05da0a403f18115187c32d86e38eda293254f409e809308f40440466850e0b660060bfc85392ffa600088492a2161a2ca040887be1c885ff029d8db200ce5a10c110ec830365714ae20e9b00fc01d0c098066⟩,
⟨298,0x35920e004001fc0e206a03401840b005702800e806001b,20,0x2d9e180c7630316192e171c45e08b21182230073e16df2df06088c0d981319e8335818e0cf5⟩,
⟨342,0x3593a6ece8892c2000f907b83d01b80cd05802800fe0710308144080036,22,0xbbe17e915f6538ca6095701d8657dc757947a195660a84bf09842c5c606cc098dc730086008a4c8b0d⟩,
⟨277,0x6b244960fe06d02a0140080038815c090018,60,0x2982232444e82ed05201f8c0ab14962fb42be061a8115119430f865b012a1d9034949618dc72b4a566468205371db452645e0953d1d3601f80331803027a024c23d0110119a14382d980182ff214e4bfe980022124a885868b2810221ef872217fc0a7636c803380742d086088c0d9813⟩,
⟨298,0x6b274dd9d112586d82000ff07b03681a00c805c02c0150098048821c0e204c024010006c030,8,0x28a022744b2895428d025f87220b0d⟩,
⟨298,0x6b274dda40ce8892c36c10007f83d81b40c805c02a014009104381c40c20510240100060005,42,0xb9a916c282c4164432957f05da1d643ba8df905201d2039007e302d404a87b40c3518f230f863f8cb61cce600871a8e6e1cf858b85e09803027a024c23d0b0d10221ef87220db22d086088c0d9813⟩,
⟨395,0x1babd4ee9bb3a21b608003fc1ec0f406e02c014009104382000e2068028010006c030,18,0x61a88b320b2538cb9a97e52ef65de04aa0afd12ac51a04bf0b0d1c9e2300b7c1822⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨298,0x3593a6ed2067444961b608003fc1ec0f406e03681900b8054028012208704001c40c204802000e8060005,24,0x10521d6442887480fc605a80c588c002545be07338bc13006024c23d0b0d10221ef87220db22d086088c0d9813⟩,
⟨277,0x359224b06d02a0140080038815c090018,51,0x37cc0b815f728fa583c095176e15f053b408a962e1cce4b0cad295991a08297429b8eda293254f474d807e00cc024c23d0110119a14382d980182ff214e4bfe980022124a885868b2810221ef872217fc0a7636c803380742d086088c0d9813⟩,
⟨272,0x1ac91258368150080038815c090018,19,0x14c808a81100a1c16cc95105392ffa60007220b0d165023343df00742ff814ec6d90067⟩,
⟨147,0x1ac9d4ee9bb4819d112584001fe0fd07c83701b40d906a82e81500a004c024410e0710280100060005,48,0x261e31e4951887925b421949f08fa22c105320a3e147d28d0512472a1349117e4d6c72794e32fca5d24bf517422ef05ddcbed131f15f0024c23d0e6e1cf858b8b4216f83044606cc0992a22b4a6008a4c88110f7c3910a608b0d⟩,
⟨277,0x6f5f4dd97612582400e20680308140060029,8,0x30461c246d9180000305fe488492a2⟩,
⟨147,0xd64892c1b40a8038815c090018,45,0x930a6404547618ec8194e36b86d78ece022020443df08cd3044606c96195991a08297429b850e0b6639105868b281db40060bfc85392ffa600088492a2178254f474d807e00e8604c03318032ff814ec6d90067⟩,
⟨272,0x6b2753ba6e12583e41d00dc06d03541520a004c024410006102f0160080018,43,0x30d48a08c47224e3b0c28a94ec1e00325c2e38ade2e6a5d24b930cb62ec45d90bb0976015aa60b07a316df3044606cc098dc714ba14382d98eda2ff214e4bfe9109254452649d20b0d2ff814ec29b9800⟩,
⟨272,0x3593a9dd37092c1f20e806e03681aa0a905002000e206102f0160080018,14,0x23906b208141c2408816df3044606cc098dc70a725ff4c000db2⟩,
⟨272,0x6b2753ba6e12583681520a004001c40ae018,42,0x9af100a2bee5d88b078af827b64360a768ec819ea0440c0d8d2525865694acc8d0400cc3b68bfc85392ffa442495114991d364e905868b280a6e60007158e442ff814ec6d900672c5c01f8c098e7c⟩,
⟨272,0x3593a9dd37092c1b40a904001c40ae018,52,0x1e4c14d817683340486020406e86310a1619a0359047202ec0f6461905200e380440b2816df3044606c2d98d2500cc371c76d00182ff214e4bfe9109254438d473714991d364e905868b280a6e60007158e442ff814ec6d900672c5c01f8c098e7c⟩,
⟨277,0x6b2449610007f83e41e80e806d03041740b0054828010e040,13,0x135e2bee4028b07976227b62be086c18132c5c44249511499⟩,
⟨298,0x6b2444a10007f83e41e80e805c02c0152087,9,0x15f72c1e4d78a4b100a2fb45d88c09962e⟩,
⟨126,0x6b244960da038815c090018,60,0x1562194322941626082c18bbc812a07b230c8290011529823b0c7640ca71b5c36bc76701101c564e900498bc12a7a526474d807e00303b685868e4430066008bfc8a5d2ff814e429b850e0a7658b873e16503044606cc0985b322124a885940db200ce5694acc8d0400cc5ff4c000074⟩,
⟨115,0xd64e9b81800a804c01c408000a,3,0x39140398b0e⟩,
⟨147,0x6b273a224b06d02a014008003881a80ae048,57,0x176e12e62be07640ca9155a25f8c1504f90a0c13b028285090eea17742eb8252009001ac08b00dc00304738bfc87090e1c1c341168560058220443df0e7c2cba5a10b8c9822303644249510d2500cc371cc0014991d36162003f0e67302601cc03a0db200ce2ca018e05b3⟩,
⟨272,0x3593a9dd3767404960f907a030414008003f81c40ae019,58,0xa0c11712bee43ac7a9157027fa45547af105929c65cd4bf297992ef65de0bbb931f29823da07618c3508140fb463c8c7b020432a861f047218fe32d83590cf52c5c5b7c9618d041b8e5264a57870f1b643b6808700182ff25fe8bfe110925443494033165d3044606cc098067⟩,
⟨278,0x37afa6ece8092c1820b103881840ae028,10,0x46587b2124452bc00c17f92ff45ff088492a2⟩,
⟨362,0x1ac9ce8092c3fc1d00c804001fe0f906402f816e0b0050024411c08804001ec0e2057,21,0xec31a863ad835706b228c632d8a93105b20b25b7cc11181b3026399c69280661b8e1c3c6d90067⟩,
⟨147,0x359224b06d02a014008003881a80ae048,60,0x8bc1028465816a2f425cd4bf5095412ac5decbbb976e15fa2be008b147d28d053b4764011017821f003c3010e0222006076d17f90d382974bfd070f14fe52bcbfe00932cba6088c0d910925443494ad295991a08526403980741b64019c594031c0b6654f474d858800fc399cc098066⟩,
⟨272,0x4600b0057014808003200a,3,0x8b42b002c1⟩,
⟨362,0x6f5f4dc24b06082a014207103081600ae019,17,0x45e0814232c52e97fa002e46e853f94af2ff81e8c3df01100e38597418e05b3⟩,
⟨147,0xd64892c1b40a804001c40ae048,20,0x2e044471d8e441c72024c0b500731b642ca018e05b300fc01d00338d2500cc6088c0d9813⟩,
⟨368,0x1ac9ce8892c1b40a803881a80ae048,47,0x25f84b984ec0a121dd4129176e0090037057c0018239c5fe4384870e0e1a04402b002c110221ef8b2e968422124a88c00016a00fc349403318221d9c3b206d7981b29323a6c6d68093302601cc03a0db200ce2ca018e05b3⟩,
⟨115,0xd64e7404960da05401c40ae048,64,0x25b44a8c3dc0fc122d0256cb0490162c10538cbf297492e8452584ab17782eee5f68bb7132215f051f4a3401160f461e18088069c0e1e52bcbfe0e6e1cf858b8b2e910925864a88ad295991a0805a803f0d2500cc60887670ec81b5e3b0c6d7181b29323a6c6d68093302601cc03a0db200ce2ca018e05b3⟩,
⟨115,0x6b244960da05401c40ae048,4,0x2e039100398074⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨147,0xd64e9bb3a224b05882a410007102f015c032005,17,0x11e19304ae89d211c22cba6088c0d981319e84a886e38db200ce60005868b28⟩,
⟨278,0x6b2753a24b07c83a01b80da06082c01520a004a024410e08003081780b0040,35,0x4a8c891117d2282416461a8c47192e3b0c65b14ec1df84c7c98d8af91e005de8b9a97492e4c5d08bb117632ec85d84bb0182c1e8c5b7cc11181b30264a886e393b8⟩,
⟨286,0xd64e7444960da050021c10007f03881a80ae048,45,0x15627b6436061a8caa187c03e83590709022c024c67a965d2dbe6088c0d91091a4a4b0c9510dc71b64569490a95991a08600071580731cf82c3459400741782600ca9e8e9b0b3001f8033962e19e8604c0330017⟩,
⟨147,0x6b274dd9d112582c4152080038815c032005,24,0x57c0944205050527c01c24049939c27344708b2e98223036604c18e05b31a4a01986d9006730002c3459400dc⟩,
⟨286,0x6b273a224b06d028010e08003881a80ae048,29,0x177915e004a808a809329da3b2008f001730364a88ad295991a0801987158e7c27703a6c2cc007e00ce58b867a181300e62c345940074⟩,
⟨342,0x35939d1125836814008603881a80ae048,48,0x5da4240116145a130832aca5094ec29da1ab457c07c10e1c52b8bfc97e02ec03b6476d0ed61dd25974c11181b063816cc88492a21a4a01986e38db2300020807158e7c27703a6c2cc007e00ce58b867a181300e62c345940074⟩,
⟨286,0x1ac9ce8892c1b40a003881a80ae048,33,0x1150f824ae457994c11d863b206d70daf1d9c04780ab181b25864a88ad295991a0801984100e9b1c56166003f006719e858b803998131cf82c345940074⟩,
⟨147,0x6b2753ba6ece8892c1e80a904382000fe071035015c040019,44,0x2fd2538c86d13fd26b8296c4a094c11d86177461a8102305432a861f06b219ea5b7c2d991091a4a4b0c03312a21a08371c74d8e2b0b3033d0b170e7c161a2ca0049898412fc03e800b80672cba6088c0d9813⟩,
⟨147,0x3593a9dd3767444960f4054821c100071035015c040019,25,0x95412a45dc4a3e9468275e3b20049897e01f4005cb2e9822303638ac73e13b81d361660033962e19e8604c5868b28⟩,
⟨258,0x6681b40c105d0284136091,3,0x4a8c8d891b4⟩,
⟨342,0x69bb3a224b08803681820a104301c40c2019,20,0x48e0af822a04720812040853f14ae2ff25d1076d0ed6063816cc88492a22ff65ff4c00071c⟩,
⟨147,0xd64e7444960da03881a80ae048,40,0x12a82548bb8947d28d04ebc764097e1b5e03e8049801702ac1c7008f0bc1161a600cb28165d3044606c59415a52b32341003a0e2b1cf854f403313b81d36166003f00672c5c33d0c098073⟩,
⟨286,0x6b274dda40cbb03a01b40ba05c02a414009b03881840a2040,7,0x102856a8472196c3b68bfc9109⟩,
⟨362,0x6b273a024b04001c40ae050,28,0xc4a30e076185f718f63b206a18668190433d435706b22dbe34940330dc713081a70bfe165d3044606cc09910925441c3c6d90067⟩,
⟨368,0x37afa6ece8092c1620a903881840ae040,12,0x11962b944910a5d14fe52bc00c17f92ff45ff088492a2⟩,
⟨374,0x1b50d6483e41e80e805b82c015208704081c40c2036,14,0x7a5096e1e4c5d949ed947d1d9036bc767162e3036604c9dc1012⟩,
⟨395,0xd64892c1b40c003881a80ae048,81,0x10d9294251e49b2941a12e425bc8b5123a25604f88926113f22884128bac17352fbc5db0bb117642ec03c987b40f46186a102863c811e195630f82390c7f196c05a80bb1012178226085850b0e1b8e5694a8495991a0838d47370e2b1cf854f403313b81d36166003f162e19e8297453f94af13081a70b2e870f1b643b68bfc97fa2ff844249510170012601cc03a006716506088c0d9813⟩,
⟨286,0xd64892c1b40a003881a80ae048,41,0xec81b5e04540b506ad023c34946e395a52b3234100330e2b1cf84ee074d859800fc58b867a070f1b64297453f94af1db45fe4bfd17fc22124a880b8009300e601d00338b283044606cc09818b⟩,
⟨147,0x6b244960da03881a80ae048,47,0x5d8411016a0894111c22d040a119646e808f018b02e0006076d17f914ba1a70bfd070f14fe52bcbfe00931c563a6c2cc0e351cdc39f0b17165d3044606cc098cf422124a885940db200ce5694acc8d0400cc01d003f0073⟩,
⟨115,0x359224b06d01c40ae048,48,0x160c5df0a609468275e3b0c74d8ec81b5c36b46d78ece1044044452e869c276e005c0b8070f295e5ff05870e3b1c8838e443e88541c8a29cc049807300fc01d0b17165d3044606cc09910925442ca06d900672b4a56646820066⟩,
⟨116,0x3593a6fcdd092c1b40c104001c40d4057,67,0x4f9c82c92da29c65cd4bf297c12e925decbbc131f0a2a24882e381772dbe399c9618dc72b4a566468202ed0a642e78a4c94ec1d360fc4a608ec303782ffc6970f6818f22e3cc058eda08140b006f98dd71726069400c17f90a720b0c1190cf4063816ccbfe8db222124a88b5798223036604c5e6806717e634940330073⟩,
⟨126,0x67441820ba05882a0122028,3,0x1edc8e511c6⟩,
⟨147,0x1ac9d37e7444960da05401c40d4057,66,0x8a813e720904164a7197352fca5f04bbd9778263e01f86f98f681bae31e4a6094ec29322e4c5c78ec31d3606940de03f100303b6829917f9081414e429b97fd05800b0c17687910f7808c84008bf32d5e6088c0d9813063816cc8848e671650349496192a21b6434b867a15a52b3234100330bff179a01cc033980b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨147,0xd64e9bf3a224b06d02a00e2057,82,0x7d10e3f2c1044fca718f5e2e6a5f948ee053214bc5decbbc177719ee14dca4b0b0601c63b58bed147d28d01f8c61a8b0728b426100cd80522982000063c8ec31d9008902818b8f124436b86d78ece056a0ae84680c9929320b983fc8e9b0f122fa45678e431c7229cc0498e6e1cf858b8b2e96af2df06088c0d9813063816cc8848b281a4a4b0c9510db22b4a56646820066179a01cc033980b⟩,
⟨147,0x6b274de24b06d02a00e2057,69,0x174e22c65ddc98793222ae83d903bc91ba182e05d44868042261017a402905f70c8e14248e28e3910fa215012c825100e0293c25b80181db43b0c764098405ee044016197f91b5c36bc34e02f614bc14ecbfd016a0e1e29fca5797fc01265940b2e96af3044606cc098cf4063816cc88492a2165034940330dc71b642f340398067⟩,
⟨273,0x3593a6fce8892c1b40c004001c40d4057,84,0x28f058e891988ce2fb65cd4b9301e52f5e5e64bc717372ec45d8cbb217612ec019c479303cc1244171c0bb81362dbe34106e382ed0a1c14dc00d0e2b1d8606f05ff8d2e17482e7c5cf13b81d360fc47b40c79171e602c20502c01be6375c8098df91726069400c16af3044606c69280661c6a39b873e162e30263b68bfc85392ffa2c3059402c304642fcc67a0bcd00e60c702d98db200ce44249510093⟩,
⟨273,0x1ac9d37e7444960da06001c40d4057,54,0xbed937e292c55fcb078ec81b5e3b3808890131bf231e49dc0b93171e2e907158e9b034a0fc400c0eda2ff214e4bfe8b0c2d5e6088c0d981322124a885940d251b645694acc8d0400cc602c0498e351cdc39f0b1702c304642fcc67a0bcd00ce01cc18e05b3⟩,
⟨286,0x3593a6f125836818208704001c40d4057,51,0x5d8857c0f261a004ae4579871c0d645304a760b9e1d8638ac74d81a503780fc400b96af2dbe6088c0d98131650349496192a21b8e34b8ad295991a0801985ff88201c6a39b873e162e05da08c85f98cf4063816cc5e6807300ce4edc0498074⟩,
⟨116,0x1ac9d37892c1b40c104001c40d4057,53,0x6c40d5a22f487693db27064e44afb935e26b8421884591c21c563a6c20497600e463b6476d0ed61dd2047803a162e1cf8606cc0991092544399c5940d251b8e5694acc8d0400cc0bb4160053a058608c85f98cf4179a01cc18e05b31b64019c9db8093⟩,
⟨286,0xda86c8f53a10007f83e41e80e805c02a410e06802c015c0a0049,16,0x2fb64df8a4b157f2c1e404c6fc8c7917262e3c5d201a5002e5abcc11181b⟩,
⟨116,0xd64e9bf3a224b06d01c40d4057,51,0x2be008111c225721024ba217e41db43b58774811e1d8638ac74d8ec81b5c36b46d78ece00e84edc088853a05800b0c1190bf31c6a606cc098e6e1cf858b867a031c0b6644245940d2525864a886d915a52b3234100330bcd00e6019cc058093⟩,
⟨273,0x6b274df9d112584041b40a004382000e2057,36,0x22c33d43848ec80d5a53b469292c32544371c6d912152b323410033180b1c862b3c59413da1d362fa47370e7c2c5c024c49108c500e82f3403980672df06088c0d9813⟩,
⟨273,0x6b274df9d112583681740a004382000e2057,36,0x1aa433d47458ec827b6045486c01112e32442495115a52b3234100330e371c722b3c59413da1d362fa47370e7c2c5c024c49108c500e82f3403980672df06088c0d9813⟩,
⟨278,0x6eaf37424b0e004001820b805802600c205d0100078030005,9,0x130406800ddc06e86450a1614ec2d992a2⟩,
⟨286,0x1ac9cdd092c1f20da06082c015208704001c40ae020,38,0x12880dc05860458bbc812a1d9014143340cf50d5c1ab4354965d2dbe6088c0d831c0b6634946e38db21a5c33d0ad295991a0801985e6807300ce4edc9ed0e6e1cf858b8c098017⟩,
⟨273,0x1ac9d37e7444960da04382000e2057,21,0x1110e1a1c7008f0db20126390c5678b281d362fa449108c500e82f3403980672df06088c0d9813⟩,
⟨273,0xd64e9bf3a224b06d02000e2057,30,0x1288505096e1aa4116870e05865fe42950eda02225974c11181b30260c702d99109254434940330dc71b6434b867a0bcd00e6019c7218074⟩,
⟨286,0xdebe74737424b06082c4152098030815c0a004901d00b8058005,18,0x12c85f60a6e021c0408a5e04780b00384877c07e6470849116502cba0c702d98820⟩,
⟨286,0xd64e74449610007f83f41b40a904381c40d6057,44,0x21b44d709ed8e3f29a8505852f14bb160c2bc0bf317790254047800b910925864a886d915a52b3234100330bcd14e6215043e8e43276e4f6874d8be92df06088c0d807300ce39b873e162e302653045678b28⟩,
⟨116,0x6b274df9d112583680e2057,40,0x160c439ca6a12b929764f6cbf217771db23b58774811e29823b0c7640dae1b5e3b380888e9b276e2fa456780742c5c5be0c11181b3026442459412c32544019cad295991a0801980398093⟩,
⟨273,0x34800b1054824405c02c,4,0x10ca20fc8df91be⟩,
⟨286,0x35939d008003fc1f20f406803341800ba05c02a4130091047021c0c204001d00b8058005,18,0xc6083f28fa44fc9ed904a2eca5ccc792812a022229489ed0e6e1cf858b8c098f46⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨112,0x3593a6f12583680e2057,76,0x22a47088dd011e23b855d07b20c18186a05d448686250bd206943580e3910fa21502fb86470a06141403813da04b2094400c0eda1d363b2052784b713085fe46d68daf1d9c0b0c17b869c2ff405a828f070f14fe52bcbfe00740126602c7370e7c2c5c5940b2e96af2dbe6088c0d981319e80c702d9910925442ca06928dc71b645694acc8d0400cc2f340398067⟩,
⟨116,0x1ac912581a80d005802b8140092029,13,0x1610000375c1120b9305740b98b5798223036604c18e05b3⟩,
⟨147,0xd64e7444960da04382000e2057,46,0x57c176229d860b076187090e3806bc3590dd70f822e785c985371c563a6c0d2806f304c005cb1716af2dbe6088c0d831c0b66371c6d90bff30004edc3df007417e039f0c098e44179a019c0398d2500cc2c345940070⟩,
⟨286,0x3757a6ece8892c1b40d906402180e206102b8140080028,25,0xaf80d5a1f040ab070e295c14e492a17f92f463b6876b0ee92ca0608888492a21a4a371c6d917fd30004edc3df0b0d⟩,
⟨147,0x35939d112583680e2057,49,0x40a019614800ce81151bae1f047640b930a7214dc6d78ece1c563a6c0d2806f0126609800b811e0f7c01d05f80b0d1c8858b873e16af3044606cc09831c0b662ca06928dc71b645694acc8d0400cc2ffc5e6807300ce5ff4c000070⟩,
⟨112,0x1ac912583680e2057,59,0x46e808a8b0e15ca1e807228175121a2fc070c85e9034a191c281825904a2006076d0e9b1d9012dc08802c32ff236b46d78ece05ee297429d97fa02d41c3c53f94af2ff8024c0380bcd00e65694acc8e7c2ca05974b5798223036604c682031c0b6644249510b281a4a01986d90067⟩,
⟨115,0x1a6fcdd892c1820ba058827813809803501a0052010,7,0x14d020502f811d6248818e05b3⟩,
⟨147,0x6b244fc24b07c83701b60d006783181820a804c021c0e206a01b80a4030010,28,0x29c85f94761979a0e6645c06eb80641ed01c80148040a020014d0b4218223036604c98a92f125924b1896112a2102204f400b87e3⟩,
⟨286,0x1ac9d4e892c1f20c906082a010e071035015c0a2029,30,0x12904ec01b80b0404987e3206e261063c8c7b195611c863f8cb62cba6088c0d9813063816cc69292c300cc34106d90067259201c09510017⟩,
⟨115,0x1bd7d37e6ec4960db06082c413008003501a00c205802b8140052005,20,0xc8c145433400810d6408f016a070805f001cc47589222ca05b7c18e05b31b8e4c54a5612f1⟩,
⟨310,0x1ac908003e81f20de06e02000e206a034014009e030,19,0x575c45c160f1bf2375c45b0c881c6a39b873e162e1ca8230472788c02df06088c0d9813⟩,
⟨147,0x6b2753a24b07c83241820b0054024410e08003881a80ae018,41,0xd4d0d5c261038e009323ae33e023d16df2584230072888c12df06088c0d98131c6a39b873e162e18f631e409b08be020036c808f08110f78392c00b8dc700ce4b189648070258601989510d04⟩,
⟨147,0x6b274de24b06482a010e08003881a80ae018,45,0x9840fc6353405c86ae08141c200498c7b026c230045f01000a685a10b6f96f82586341098a92f125924b189510073023c3a6c0bc8cf4301620443de0e4b1b8e005c08f8b2800e036c80338d2500cc6088c0d9813⟩,
⟨115,0x3593a6f125832415008704001c40d4057,52,0x2fde250ca76946b28d03b204be8aad0eea141827605050a1217742eb828504a4070806e05600582024c039811e027a20443de0e4b002e5974b4217193044606c18e05b31a4a01986e392c9258c4a88c05811f1b642ca074d817900e0019c67a1813⟩,
⟨147,0x1ac9d37892c1b60a804c02180e206a,8,0xa68157cbfc8eda22124a8898a92f1⟩,
⟨115,0xd64e9bc4960c905401c40d4057,54,0x8e5118f160c2c00a0b10db2bee47b4b079449290851acbed17ea240e5df0bac97e62fc85fa4a6094e42c6c3b0c7640dae1b5e3b38039962e3036442496180661a08371cad3131529584bc496492c62544526474d817919e8604c08f8b28012601c06d90067⟩,
⟨115,0x6b274de24b05401c40d4057,16,0xf78200429c0bf303122f345e10073002e024c67a0db200ce4b2403812a2⟩,
⟨115,0x3593a6f12582a00e2057,19,0x14fc08805380f3c390c039965d3044606cc0992a2063816cc69280661b64019caea0070⟩,
⟨147,0x353b9760e703781940c904381c40c2051,9,0x11701ed040dc2050c7918f611c863f8cb6⟩,
⟨256,0x4961c008003a01820b00548244110021,4,0x263e1c4438e13b7⟩,
⟨286,0x160070027813809804001f40c205802b8140040018,6,0x28a86460c5c19a035706b2⟩,
⟨287,0x3647a6f12587003200f007403781940c906082c015209104382000fa06102c015c0a0021,15,0x311c61a8c9720b232083828cf802005b7cc11181b1b8e602c7a7871c⟩,
⟨310,0xd91e9bc4961ce0e006401d00db06483041600a904382000fa07103081600ae018,17,0x708023e047804985342dbe6088c0d8e671b8e36c898a92f1258c4b08951180b⟩,
⟨147,0xd37892c39c11806d832410e071030815c0a2019,14,0x7d071b1308024c6558dc7262a4bc496492c625844a88c058017⟩,
⟨342,0xdeb892c1f408003e81840b00570280080032005,11,0x30dc63d8984188e320807d06ae0d645974b6f8dc7⟩,
⟨147,0x1b50d64e9bc4960c904382000e2057,46,0x8f870802ac024c09b0ec329c84954bf497a82f3c3d5c87110e1276e34005860e4b2c5c5974c11181b302644247338b281a4a4b0c0330d041b8e36c803395a6262a52b097892c9258c4b0803812a21040005c9e28073⟩,
⟨287,0x36a1ac912583a01800a904382040e2057,42,0x2dc008104b2090c15f047a07f024880bb097f01f4294829f80e014fa574829c17fd16185940b2e982225440c702d98b281b6452b097898022ba801c000b8ca72c6c3b0c6d7181b1d3636b40339813⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨147,0xda86b274de24b064821c0e2057,31,0x463c86597592fd2539057a811f27703b0c74d8dae1b5a024c9e2981b3026442459412c300cc34106e38db200ce4c54a5612f1259201c09510073⟩,
⟨147,0x6b274de24b04381c40d4057,37,0x182c161838ac20505340a705d941f880cf17e606245e697a8178449440498017302633d06820b281a4a01986e38db200ce569898a92f1259201c095100731c6a39b873e162e⟩,
⟨287,0x32f194912588c03500fa07903a01920b005481c40c2051,6,0x84810b328b410246558472⟩,
⟨287,0x3593a6f12582180e2057,50,0x30506460c5c19a035706b2023e36b876193da29c81c6c92892551a002c30bfc97e42f465d807780ed91db43ba47370e7c2c5c5b7cc11181b302644245940d25258601986820dc71b64019cad314ac25924a8896612f1262a01c04100073⟩,
⟨115,0x1ac9d37892c0e2057,45,0x941298251a0c140ec31d363b204a58984194e36b86d68daf1d9c03e829f8e4b0a701df052f0acf1c8621f442a0a730126005c08f882000e65974c11181b302616cc9510b281a4a01986e38db200ce52b0aea0070⟩,
⟨102,0xd64892c0e2057,42,0xb1b01761d8638ac4bf0dae0f821ef807d0e4b02203a6c00b853f0b3038d47780538161a3910c0000732ba852b00380db21b8e019c6928066165039b873e162e2cba6088c0d981319e84a8818e05b3⟩,
⟨103,0x1e40f106d03601920ba0588244114087,4,0x21e0472c7d411c7⟩,
⟨112,0x1ac9d37e6e84960da06c03001620a804c021c100079035015c082018,33,0x77a0c9e20542858a200c42212854b86840d261b8c0338a5e0a1c14dcb17169e2e0a16cc88492a21cb401980b78922002e6088c0d98131784285c5228cf4⟩,
⟨115,0xd64e9bf37624b07c03681a00c0054021c10006a030015c082030,35,0x35a038e15a72bd61a105208a9719e60bb45100a23054420543de16842d3c5c14c11181b1cb456646820e1b00cc54ec5e10a17148a39a8c0d18132c5c39f067a0da5⟩,
⟨147,0x19ba12583c81e20da06c03241620980438104042019,5,0x670aac1bb888492a2⟩,
⟨112,0xd64e9bc4960f806d03401800b1054026010e08003501800ae041,33,0xa370a0c2a5c23e0684012603702c0807000e654ec5e10a17148a39a8b170e7c30345974b4f17053044606c67a0cd61cb40198c09980d3014369400b8922⟩,
⟨287,0x19ba12585002000f907403841b80da06c034019e0c004e026010006002080c0040018,13,0x17da2914293cbda97b62f681a106d00621261c145429a97fd⟩,
⟨310,0x3593a9dcdd092c2000fd07c83a01b40d5064830013008704001800a20410180080030011,24,0x1b3e3b204c206620cb4142c318811f18f231ec2368c35207a569c2d992a2196c56906d286932d3c6088c0d9813⟩,
⟨362,0x3593a6fcdd092c1f20f106d03541920c0058826010e0800300144082018,39,0x901768b8c1e7640d01b9978b186a5f6c819948e149e1d0025b868b026c102837180673044606c88492a23016005c65b09222c2c39b873e162e30265690ad595ea1b4a14dc29c97fd⟩,
⟨368,0xd3784a019006a02080c0052005,3,0x54040b0bc2⟩,
⟨375,0x67441e20ba05882a0122028,3,0x1edc8e591c7⟩,
⟨377,0x6b274df9ba12583e41e20da06a83001620a804c021c10006a0300144082018,48,0x10408d03bb83b30c9e142c318811f2ad031e461a846805801a4c34a840a0dc605dc0b80bc202d414e428705372ffa5940b42169e3044606c18e05b322124a88c058017196c2488b0b0e6e1cf858b8c0995a42bd43694bfe053b⟩,
⟨393,0x3593a6f12584001fa0f907403681aa0d00648300162098048021c10006002080dc052021,37,0x5c9111819284cf91221d4c3b2089c903e2e545d3414317b62f720bb46cb8d68207a569cb42169e3044606cc0985b325442488ad587ec027a005ca4c12121ae21c70ad20da5⟩,
⟨393,0xd64e9bc4960f907883681ac0d006483001740b104c021c10006002080dc052021,25,0x12a3262c4bb86cc0d972f6c5d1081f08870312019cc0d910925442488b0b0e6e1cf858b8c0995a42b3257a86d2871c⟩,
⟨395,0x3593a6f133092c2000fa07403681b00d506803241580a004e024410e060,10,0x7b4157420a4557cbc515681e7035b47a38da5⟩,
⟨393,0x6b274df9bb12583e41e20da06b03401920c0058826010e0800300104052021,23,0x1928319018b25744b889fb818912fa5168a2e8d710e384a8849116161cdc39f0b1718132b485664af50da5⟩,
⟨393,0x3593a6fcdd892c1f20f106d03581a00c005882a013008704001a80c0041,42,0x8790ec82fb03a50439887f28ee517441408362b4e212854d05d70d161a10349818902e01fb03de16842d3c6088c0d85b322124a8800b8e3512443a88b0b0e6e1cf858b8c0995a42b565664af50da5⟩,
⟨147,0x3593a6fcdd092c1f20da06803241800b1054026010e080030015c082019,41,0xec810e635a83bb8984081c19d06b415a71094016816e82ed0d161a102e9025d0d26024cb2e969e3044606c2d992a2124458587370e7c2c5c5690acc8d042bd4396803318131b4a15b406e0017⟩,
⟨377,0x6b274de24b06d03001620a804c021c10006a030015c0a2041,26,0xbb85560ddc01a00c781701784024c2b68179031201c0491165d2d086088c0d831c0b66396803318132b32341000b8cb6⟩,
⟨424,0x66e84960f207883841b40d806803241740b004c021c082021,12,0x21e03d9877e8f602e8e5cd87a38fa80dc61c7088492a2⟩,
⟨425,0x337424b07903c41c20da06c03401920b004c024410e018,13,0x10f01ecc3bf47b017472e6c0f687a38fa808f444249510537⟩,
⟨432,0x3593a6fcdd092c1c20da06803001600a804c021c100079035015c082018,35,0x1ddc32788150a162880310884a152e1a10349844d081406a40d405390a1c14dcbfe962e2d3c5c14c11181b0b664a8872d0066302654ec5e10a17148a33d0bfe053b⟩,
⟨432,0x1ac9d37892c1f00da06803001600a804c021c10006a030015c082018,47,0x35d4ad395eb08141c706f18a410a141a986f80cf30b9c17142eb8a201446238840a844000e61ef00d8169e2e0a6088c0d85b322124a8872d15991a0838d47370e1b00cc54ec5e10a17148a39a8c0d18132c5c39f067a0da5⟩,
⟨424,0x337424b07903c41c20da06c03401920b004c021c082021,2,0xd406ee⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨432,0xd64e9bc4960f806d03401800b0054026010e08003501800ae041,48,0x2c0650b06f197d01a1237a0761978c146e2ccc79c050605da11f012e81a80f78288c2b180dc0b0206c0a9d8e1b1784285c5228e6a30345974b829822303633d066b0e5a00cc604cc06980a1b4a566468200171c6a39b873e162e⟩,
⟨310,0x6b274df9ba12583e41e20da06a83241800b0054026010e0800300144082018,44,0xc9e1ddc285835306e602987278c35285840cca4a87ec149e1d003458ec3026c1a4c22683d60a7206a028717fd2cd45a78c11181b0b664a88c058017196c58587370e7c2c5c604cad215ab2bd43694bfe053b⟩,
⟨444,0x6d43647a6f07c83c41d00e106e03681b00d006482c014008703000e0060029,18,0xb06942d2a8237e4be797da051e5edcbdb02ed1b2e35a0b421822303657a809e8017⟩,
⟨450,0x1b50d64e9bc1f20f106d03581a00c906002c013009004382000c004101b80c0052021,25,0xd98262c5edc323178b110e192837110342b4e4bb8a8501bc303658587370e7c2c5c604cad215992bd436943f6071c⟩,
⟨1009,0x1b50d64e9bf37624b07c83c41b40d606803241800b0054026010e0800300104042018,25,0x40411fc14282e705c511c410b80e1097d28ba35c48db071c0b664a88b0b0e6e1cf858b8c0995a42b3257a86d287bc⟩,
⟨1334,0x1ac912583e41e20e106d03541a00c906002c01220870400104070020,22,0xa5a868b2fca4ae848092b72f1246bc79c1747236c3d1c7d4181b254458587370e7c2c5c604cad215ea⟩,
⟨1375,0xda86b2737610007c83c41b00d006002c010004101c00c004001b,20,0x285e5f6c764147710e620d8414084a0bae1a2c34206932d3c6088c0d96161cdc39f0b171813⟩,
⟨1381,0x6d43593a6f12583e41e20da06b03241800b0054026010e0800300144082018,24,0xa1417382e284040880238847f055f07e21fb03de01360b664a8865b16161cdc39f0b1718132b485664af50da5⟩,
⟨1334,0xd64e6e84960f907083681a00c906002c0130087040015c082019,43,0x43c0a0e940028ac57dcb06942c285a5504a3a17d02fb85f48a57178c2f10102879d0f3800b40bb429b025d03505974c11181b22124a88b0b0e6e1cf858b8ad215991a0857a872d0066302615b406e0017⟩,
⟨1381,0x6b274de24b06d03241800a804c021c10006a030015c0a2041,43,0x135c2ea8cf30d80238812901c209d825f4a2e8d71236c1c7012e82c10f7814d806e056d0aca5974b48982230360c702d980171c6a58587370e7c2c5c5690acc8d042bd406c00bc8cb61cb40198c098da5⟩,
⟨1520,0x35920fd07c83c41b40d606802c0140060,23,0x5834a2b142d2b7851d0a1797cf2fb45f48bdb97b62f68365cad396161cdc39f0b1718132b485664af50da5⟩,
⟨1610,0x1ac9d4e83e41e20d506802c014009103e81a80d00660300124048005,21,0x17cf2f6e50a46bd8e4f186a1cc40db8df1033a37e46eb98223036604c71a8e6e1cf858b8af50da5⟩,
⟨1652,0x3593a6fd2167441f20f106d03581a00c805802801220870350180082029,44,0x25dc45246cb94002ade3d78bdc142c2e545cd8bee149528e451dca2e88251bc6056c6f2864a0f8e1f1440b0170027a5a10c11180b002e38d4b0b0e6e1cf858b8ad215ab2b3257a86d28bc21d8617c0c0d9813⟩,
⟨1734,0xd6483e41e20da06b03401700b0050024410e060,24,0x25dc45246cb8d7a22a05ee07af142c2fb85ca8b9b1495291c5218b0b0e6e1cf858b8c0995a42b565664af50da5⟩,
⟨1797,0x4001e80ed07083701b00d506803201600a004a024410e060,10,0xa7b11542a1a3d788fc177f2e6c5ed8bdc8d97⟩,
⟨1827,0xda86b2753b9ba0f804001e80f107403601ac0d506402e816009804a024411408704001f40c00510248104042018,32,0x21d64144a0c940005da31e46f18042178c3d906f88746186a14543748b402ad04bb86a887051c9e50b0a1697123044606cc098da5002e32d8bfe871c⟩,
⟨1827,0xda86b2753b9ba12583e41e20da06b032016009804382000c00510248104042018,33,0x130e18f21ba45e312ee186a36606cb8d7a2f705f4039192120d8c3b0c2f806e30e38606c88492a2196c58587370e7c2c5c604cad215ab2b3257a86d28537⟩,
⟨1652,0x3593a6fcdd092c1f20f106d03581a00c806002c0150098048821c10006a0300104040018,52,0x2f705f406cc8d51285a4c5819e80dd283a1914285837d1d90196843307770d341a7833c89800d162a48a2e8a4f0f7a3b0c36306740be00f6823d166a2d3c58587370e7c2c5c57a86d2818f17845974c11181b3026005c29d8a5e0a1c16cc9510537⟩,
⟨287,0xd64e9bf37424b07c83c41b40d606403001600a804c021c10006a0300144082018,47,0x20811a07770766193c2858631023e55a063c8c3502e01a4c23400b40580113420506740e4614e428717fd2ca05a10b4f12a2063816ccc058cb61c6a58587370e7c2c5c5690acc95ea1b4a063c5e1165d3044606cc098017⟩,
⟨287,0x6b274de24b07c83c41b40d606403001600a804c021c10006a0300144082018,38,0x14b097d0c94517476186c60be0102838e050a0d3c17382ea85c50bae298022008e205cc20580b8013d0fd81ef008f96842d225a78c11181b302616cc951180b2b32005c65b0bc2⟩,
⟨1827,0x36a1b23d4e84001f20e106a8280128091030012408a005,9,0x17b51af647f861a8de303360674ad215ab⟩,
⟨1936,0x3593a6fcdd092c1f20f106d03581a00c805802a013008703501800b004602080d8042019,37,0x85c27da21c83c00a5e109026003de881605641c8c4c0945d24241b182ab06ee2d5e602cacc8e351cdc39f0b1715ea1b4a063cb2e98223036604c00b82c317840c702d9871c⟩,
⟨287,0x3593a6f12583681800a804c021c10006a030015c0a2041,57,0x15802ae850b47640c18033652542ed85dd05645174471081612fa05b03de07901d8617c04c2071c0a0c140c276050500d0038c161857b0ada047c5e105652bd456acb0b01b002f239b873e162e2cba5abcb8c9822303633d018e05b31cb40198c098da52b32341000b8cb6⟩,
⟨377,0x92c1e20b104c01ac082021,9,0xe3f2396471c52f06e30ddc1bc45398e43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1381,0x6b274de24b06d03001620a804c021c100079030015c0a2041,57,0x14ba2ae25fa061a808006e608d0031040a00ce54ec1d98bc20a72142c29b82fc03a0188454d04b8027e1e78ad615a70d081a280b78b49148a58b8b281684063816cc88492a230163694acc8d040034005c539887d2ffa390c3498179023e396803309222d3c6088c0d9813⟩,
⟨362,0x6b274de24b06d03241800b1054026010e080030015c0a2041,12,0x12605a872d00662b32341065b0e43023e3a6c2b29813⟩,
⟨362,0x3593a6f12583681800b1054026010e080030015c0a2041,54,0x6c783da28ba11ac764094b1308198832d0a5e0a1614dc31095a700d01a1034587ec0f3c063c5e1016a2c2c334874d85650d2605e44910e6e1cf858b8b2e969e3044606c66b12a2063816cc72d006630263694acc8d041a5c33d000b8cb614e638e4721811f⟩,
⟨1381,0x1ac9cdd092c1e20e106d03401920b004c021c082021,3,0x6a0a9d962e⟩,
⟨2001,0x1ac9d37e7444960f806a83401600a805002000d606002b8124082005,39,0x5ee0be80d99286255f4ac015742ae230e061a819b05642e7c4c20d08139e3b203fd8bde1634569caf58b491cd458b873e181a2d5e5c14c11181b19e83968033181330163694173079e⟩,
⟨2045,0x6b274de24b06d03401600a804c021c10006b030015c082021,32,0x2f9e5edca160d970e0a35449090d3f0d8c17c0af515ab2b4858583e88bc20aca1b8c378871c303639b873e162e1cb40198c098da52b32341000b8e43⟩,
⟨2205,0xd64ea744960e807083681a00c906002c015009804382000f206b02b8104040018,40,0x10008d0be803b32860142c5938621152e1a1034982d4089a1e7820517fc035214e429d8e6e1cf858b8b28169e304416cc9510e5a00cc5664682001714e65ff4721953b148a2d24c0d9813⟩,
⟨2236,0x6b274de24b07c03681920c0054026010e080030015c0a2041,41,0x40e1ad01e7817680650220097406e0581113a569caf58b49148a39a8b170e7c30345974c11181b19e8335818e05b330166034c0515991a08005c3fe816a023e32d8aa48e5a00cc604ca9d8da5⟩,
⟨310,0x3593a6f12583681920c0054026010e080030015c0a2041,13,0x536026c22f072d006630263694acc8d04196c390c08f816a⟩,
⟨2001,0x1ac9d37892c1f00d506802c015009804001ac0c00570248104030005,22,0x22003da05f81f44735162e1cf86068b42031c0b663694721879e027e063cb2e98223036604c539887d⟩,
⟨2236,0x359397607c83c41b40d606803201800b0050021c10006b0300104052020,25,0x70528584848be786c62f6e10286cb84401aa21a2c69f85f030361fb0b0b0e6e1cf858b8c0995a42b565664af50da5⟩,
⟨287,0x1ac9d37892c1b40c0054026010e080030015c0a2041,39,0x1db4a2d09840d2611ac05b044d07b422f03e8853900d01fb03cf018f178404d83fe816a2ffa390c71c8a73023e32d8b2e96842d3c6088c0d831c0b66396803318131b4a56646820017⟩,
⟨147,0xd64e9bf37424b07c83681920c005882a013008704001800ae041,40,0xd08293c310948e0a165f701d9978c012210a4349840a0dc6019c29c8537012657a8ad5962e2ca05a78c11181b0b66442495115991a08005c08f89222a9254c472d0066302654ec6d297fd⟩,
⟨112,0x6b274df9ba12583681920c005882a013008704001800ae041,43,0x10280488067076614e429b850b03a0188425c0693027e1e78342017910fa29cc0b78a4500e039a804997fd2c5c39f0c0d16502d3c6088c0d85b322124a8800d0017023e2488a988e5a00cc604ca9d8da5⟩,
⟨112,0x3593a6f12583681920c005882a013008704001800ae041,11,0x6240398e4300e054c46820e5a00cc604c6d28922⟩,
⟨115,0x69bc1000790350168092041,2,0x50b8a45⟩,
⟨147,0x33a39ba12583c41620a804c0104050021,3,0x5dc37186ee⟩,
⟨310,0x674737424b08803c41620a804c014009203f0140080030005,10,0x160003d081405dc29c8537063816cc49117fd⟩,
⟨310,0xdebe74737424b07883001620a804c02000ae0500248104050005,13,0x25d058603702b681360d26024cb28165d2d3c0c702d98922⟩,
⟨104,0xdebe9bf3a39ba12583c41900c005882a013008002b8140082005,22,0x71f8a5e2396471c29b803d00d01a4c0bc8a7305cc05c03f601362ca05974b42169e063816cc4910bc2⟩,
⟨104,0x1ac9d37892c1b40c005882a013008704001800ae041,17,0x1700f78390c034018f178401c0491165d2d086088c0d8e5a00cc604c00b811f⟩,
⟨112,0x1ac9d37e6e84960f907083681920c005802a0130087040015c0a0041,39,0x1a105278621291c142cbee03b32f181a4c0488429089a1010bfe05390a6e14ec2e9053603505ff4b1716502d3c6088c0d85b32544005caa495312a7656acacc8d042bd439680331813⟩,
⟨310,0x6b274de24b06d03241800a804c021c10006a030015c082021,39,0x98c2ea86c011c407084be945d058203708db0d7107e21c70b2e96913044606c18e05b32b32341000b95492a7638d47370e7c2c5c57a83de0070036054c472d0066302601a008f8da5⟩,
⟨310,0x3593a6f12583681920c0054026010e08003501800ae041,27,0x1a782eb8a6011c4157c09b07ec0f7801c0af501b01c6a39b873e162e2d3c6088c0d85b3023e01a0a988e5a00cc604ca9d8da5⟩,
⟨112,0x1ac9d37892c1b40c906002a013008704001800ae041,44,0x1ad01038176879e045a019408805812bd622745a48a451cd401c03fe81ba1c8604d8a9d95312a9258b873e181a2cba5af0c11181b19e8335818e05b31cb40198c09980b301a60286d295991a08005c08f8068⟩,
⟨310,0x4001e80f107403841b80d806a83201600a004a024410e060,6,0xbe7942c2f6e1c146cb91e3⟩,
⟨362,0x1b50d9184001e80f107403401880b005201f40da04d,6,0x9a697cd1bc650b06268e4f⟩,
⟨393,0xd64ea7737424b07c83a01b40d806402c013008704001a80c00570280124082021,48,0x56815ec6eb850b1be2022402c8b4006c605a83388c350dd255a0977150a1aa204d83918ec324244d9c2f806c623c61b8c38e16af2d785c48c11181b19e816cc95100171c6a39b873e162e2b56566468215ea1cb40198c098da5⟩,
⟨432,0x3593a6fcdd092c1f20f106d03581a00c806002c015009804382000d40600280104040018,21,0x3d0d260b00226840a0ce814e4b28031c031e2f08b2e80172ffa174895105b32d3c6088c0d9813⟩,
⟨450,0x6b240ae049020808003200a,2,0x17b856d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨393,0x3593a6fcdd092c1b40c0054026010e08003501800ae041,42,0x2268695081430d48f19566036014e40e105d203125ff4b28169e1a080c702d9910925443968c05811f00d0063cb2e98223036005c74d8e1a1cf858b8c09806619a401cc5e1007019ac34b867a0da5⟩,
⟨393,0x1ac9d37892c1b40c0054026010e08003501800ae041,54,0xa2e8d8f2ad055984be871c1d9030d40c1069e155a066c0ce85dd0bae29806788cf300a223880ae02e6102c05c03f607bc0312334870d0e9b00e658b873e16842d3c5abcb8c9822303633582d98e5a00cc604cc058da52b3234106970cf4002e047c5e10070⟩,
⟨432,0x3593a6f12583681600a804c021c10006b030015c082021,8,0x23c61ff43718e5a00cc604c6d28e43⟩,
⟨1009,0xdebe74737424b06002a0130080028010407402000c0044010005,6,0x1e8693089a11e8b28169e⟩,
⟨104,0xd64e9bc4960da06002a013008704001800ae041,32,0x11781f448f1840a07b40fc429c81c203600b98bfe879e1c8629cc0c4818f178401c0034011f2cba6088c0d831c0b66396803318131b4a56646820017⟩,
⟨112,0x3593a6fcdd092c1e20e106d02c415009804381a8082021,16,0xce54ec0b800930dc61bb8378962e2d086088c0d981322124a8800b8922⟩,
⟨147,0xd3784a00f206a01800a4022005,2,0x5e0815⟩,
⟨287,0xda86c8f53ba00ce887842000fd07883a01b80d806a83401920a80438104060028,20,0x109c0d40045813e109430d46f1878029f253f49ff90342fca5e28bda97b63044606c00b95ac⟩,
⟨393,0x1ac9d37e6e849610007f83f41e20da06a83241620a804c021c0f206a0300144082018,44,0x186055c497314f9186a11b463c85352afa4ac46d00d97023e024cc03040a14bc019cbfe05390a1c14dc29d96843044606cc0985b322124a88c0580171c6a39b873e162e12445ff4aa495312a76569c6d295ac⟩,
⟨393,0x1ac9d37e6e84960f806d03241800b1054026010e06a030015c0a2041,54,0x32280722562019c6d012b92f6e5f94bc597891ad03ce027482ed08f8097406e058103123b20ad615a716a61a505228e6a2c5c39f0c0d165d3044606c67a0cd6063816cc88492a2301a6028acc8d04002e3b38034092200e05524a988e5a00cc604ca9d8da5⟩,
⟨432,0x6b274de10007c83c41ce0dc06d03541920a004381800a2011,19,0x55f8638155318f25e64bc7046d2f683d1061a8d971ad040f4c0595492a6254ec6d29039⟩,
⟨1334,0x1ac9cd203841ba0d604c011008202400c0044010005,4,0xa2a00d49770d51⟩,
⟨1375,0x6b2753b9ba12584001f20e106c03581aa0c9060026012008703801a80a204101800a4040018,42,0x32d050b0d06072406e84b80770009011a0373186a40f429b00b7170e2eb814780ba0290018809e87ec1cf85940b42169e3044606c18e001a002e2ffca988e5a30263a8828705b32544102829c97fd⟩,
⟨432,0x3593a6f08003e41e20dc06d03541920a004381800a2011,14,0x8fc14fd2f6c57dc6cb81b0302658b8ad592121ae254eca988da5⟩,
⟨1652,0xd64ea773480e106e83581aa0980208060022005,11,0x2987618c350a2a569cab412ee2cd46088c0d9813⟩,
⟨2001,0x1ac9cffe6e84961c907c83a01b80da06783241800a104c02040c005702080c0040018,38,0x33106831d90191428e157d2562293c74589801b405238aa094742f6e5f70bc5978c2d225a78c11181b1d9c54c472d0066302654ec6d295ab2b32341029d8a5e0a1c16cc9510537⟩,
⟨2045,0x1ac9d37e6e84960da06483001620a804c021c0d406002b8144082018,59,0xecc285868301ba12e025b8024028608d06f182ed29fa2e3079d90340fa231e41b9846d186a06c081e86740f7a157c20500672ff814e429b853b2ca05a78c11181b0b664424951180b2b32341000b8ece00d038d47370e7c2c5c2488bfe80702a9254c472d0066302654ec6d28189⟩,
⟨2205,0x3593a6f133092c45022110e83e41ee0f106d03541920bc058829012809104382040c0041,31,0x532499f144223f24d34a7e95f72c1e3b205aa0ec3296a062c95d12e2256a019c8e3962e3036604c88492a21d9c5524a98953b1b4a56acbf517e5⟩,
⟨393,0xd64e9bf37424b06d03241800b1054026010e06a030015c0a2041,71,0x3530761833d06a035a82dc877a1d90196843a0ab40d061378276098014bc1ef453f14ae2ff81028039089d24244d9ca4c0e8b28b45238aa094742fb85e2cbc617892f103ce002c806000b40b74176825d01b815b43fe95ab03125974b3516912d3c6088c0d92a2063816ccacc8d04002e3b38034092200e05524a988e5a00cc604ca9d8da5⟩,
⟨2045,0x6b242000fd07883a01b80da06c03541a00c9058826c122087,9,0x178a2fcc3ce095c8f4700ce58b888495ac⟩,
⟨287,0x36a1b23d37e74737424b08003fc1fa0f107083601aa0c9054026012008703c81a80c005002080c0040018,27,0x31e41d8957d256236806cb811f01260244c03040a14bc14e428705372ca05a10c11181b0b664a88c0580172ffa5524a9895a7⟩,
⟨287,0xd64e9bf37424b07c03681920c005882a013008703501800ae041,52,0x1b405edc98b178b0c8a3ce027482ed08f8097406e0581023e5ff003907fd1d90569c5a98694148a39a8c0d165d3044606c67a0cd625440c702d9980d3014566468200171d9c01a071a8e6e1cf858b849100702a9254c472d0066302654ec6d28189⟩,
⟨2205,0x3593a6f12583e41e20da06a832416209104382040c0041,25,0x89d24244d9ca2d148e2a8251d0bee178b2f185e24bc40f38256e3d1c033962e22124a8876715492a6254ec6d295ab⟩,
⟨2236,0x6b274df9ba12583e41b40c906002a013009004381800ae05002080c0040018,37,0xc790fa20ec43de92b1016036806cb8c352f6e40f4bc58674012210a420517fc0a7214ecb28182230364a88c0595991a08005c76700682ffa5524a988e5a00cc604ca9d8da5⟩,
⟨287,0x6b274df9ba12583681920c005882a013008703501800ae041,65,0xd4c1d860cf41a80d6a0b721de8764065a10e82ad034184de09d83a2c4c0145a2a8251d052f17dc14fc52b8bc6040a0f7a3ce0bfe005900c0016816e82ed00e4097406e056d11782274ad5811f031254eca9895492cba59a8b48969e3044606c951031c0b66566468200171d9c01a049100701b4a39680331813⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨393,0x3593a6fd2167444960f80640300150081035015c0980410180080022005,50,0xb738c152c8a0d400e3077a0118196843782b20d062e4c3a30a971bae28c451409d3130830e063d846800aa3b205a906941c182c685228be11cd458b873e181a2ca05a78b57970519e8019800d01702d086088c0d981305802f0818e05b3⟩,
⟨2164,0x1ac9cffe6e84961e107c83841b40cd060026010205702080c0040018,38,0x764160f156857dc34191fe0a3848485278e8b13005238ade14742fb45ed4bdb16912d3c6088c0d8ece14bc14382d992a20a6e58587370e7c2c5c396803318132b4856acacc8d04⟩,
⟨2237,0x1b23d3783e41e80f107403841be0dc06d03601ac0cf06682f0102041,18,0xab1945628ba5f3cbe915c91d285f9cbf214ba2ae23b0c5aa0ec82afa606c7670ea2⟩,
⟨112,0x3593a6fcdd092c1b40c005882a013008703501800ae041,56,0x18f202a845e92a80c8a14d49588da01b2e21d0ad595a42c2c0624ab30c350ce81a542050a5e02ee14e428705370a761ef40e1018f02e02f0808f80702ffa39b873e162e2ca05974b42182230360c702d9910925443968033181330163694acc8d04002e3b380340922⟩,
⟨287,0x1ac9d37e6ec4960f106d03541800b104c021c1020790350180082029,49,0x828069217389540646231c21fc95890f01b404ae49ff97b72fca1c70bac978b2f1201886b40f3a1e701ff402c82ed2b58569c1510ec3102a2d48b1705b322124a8876707ec027a5524a98953b02e0248800b96843044606cc098da5⟩,
⟨2238,0x6eac4cc24b08003e41e20e807083741b00d50648300140087030010406e030,16,0x2abe55d0af2957d1b305504bdb97dc2f165e3044390342b4e55a0a851531⟩,
⟨2238,0x1ac9d37e6ec4960da06a830010e08103c01c00d406002080c0052021,47,0xd4004588280bba3a984480de6175c40f8143028f05445ed81768c351b2e35a081e88be12fa5168a2e8d710d981b2838e0e7c0b664a88c058ece0fd804f45ff95492a623968a9d8170002e5a10c11181b1b4a56ac74d9813⟩,
⟨2249,0x1ac9d3783e41e20dc06d03541920c0058828013009004382040c005102080e0040018,29,0x6210d06145055a11221d9044e481f172a2e9a1028bdb17b9242452600d80d971ae25a78c11181b30262488aa4903d2a6254ec6d28ece⟩,
⟨2250,0x3647a6fd0066ec1fc0fd07a03c41d00e106e03681b00d6068030016208103c0104070020,22,0xb0693fe28ac5174be797d22b923a50bf397e427e620f4425068315683b20b4f182230363b384910e9b⟩,
⟨2251,0x3593a6fd0066ec4960fd07883841b80da06b03241800bc058826010e08103c0104070020,14,0xa5a8eb62fcc3a9081f08ca1d9c5524a98953b2b563a6cc099599⟩,
⟨359,0x37ae07d02680c005a005,2,0x4280167⟩,
⟨2251,0x6b274df9bbcbb892c1e20e106e03681ac0c906002c414209e04c021c10207802080e0040018,31,0x59c414064f0d062a4876188cb300c29782e712a825c4191829a169e3044606c2d992a2002e248861a903d1d36604ca98953b1d9c5664c058539⟩,
⟨2251,0x3593a6fcdde5dc4960f106e03681ac0c906002c414209804382040f006002080e0040018,25,0xec8156840f834197b60c42368028512b10ce2232cb4f1822303616cc95115991d9c2488aa495312a76369474d9813⟩,
⟨2252,0xa0030008203b01c00c004001b,3,0x1a0c2eb8a60⟩,
⟨2249,0x6b274df9bb12583701b40d606002c413008704081c00d40600288104052018,41,0x828077000bc5d70234051e0dcc05d00b605a8102846588c91cf8594009e8bff113a233045f07ec0b665a7861a903d1d36047ca988e5a2a7605c049100172d086088c0d98131b4a3b38acc980b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<97 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7a00f001d803a007200e001b8036006a00d00198032006214d81f88030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x108020c0410081010001fc03e807c00f601e803c807800ee01d803a807200e201bc037006d00d801ac035006900ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a011002180420082010001f803e else 0x184030406000bf017c02f404980bc017602e805c80b8016e02d805a80b4031202cc05900b1016002bc05700ad015802ac05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c33a0096012a025004900910120023c047008d0118022c04500890110021c0430085)) else (if page<4 then 0x2ac040407f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d2045807400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c3 else (if page<5 then 0x28e05180a28144028605080a08140027e04f809e813c0276192809d0139027004dc09a8134026604c80989825026004bc096812c025604a40940127024c04940920123024404840900e2c023a047008d811a0232046008b91c50228044c089010f021c0434086010b021404240840107020c04140820103 else 0x32206400c7818e031a06300c40187030c06140c20183030406040c0017f02fc05f40be017b02f005d40ba017302e405c40b7816e02d805ac0b4816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05540aa015302e005480a88150029e05380a6814c029605280a48148))) else (if page<9 then (if page<7 then 0x3aa07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c1038006fc0df01bd037606e80dc81b8036e06d80da81b4036606c80d881af035c06b40d601ab0354069c0d301a50348068c0d101a10340067c0cf019d0e4606700cd819a033206600cb8196032a06500c98192 else (if page<8 then 0x42a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207600eb81d6 else 0x4aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216)) else (if page<10 then 0x52a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b8256 else (if page<11 then 0x5aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296 else 0x6260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f803840bdc08802f605ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d6)))) else (if page<18 then (if page<15 then (if page<13 then 0x6a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a8314 else (if page<14 then 0x7260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa8354 else 0x7a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca8394)) else (if page<16 then 0x8243c7c2088410081e1038206840c081610282048408080e05e820304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d4 else (if page<17 then 0x8a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041f083c107420e041b0834106420c0417082c105420a0413 else 0x9241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e406c0238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b4116422c045708ac115422a0453))) else (if page<21 then (if page<19 then 0x9a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a0493 else (if page<20 then 0xa241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d3 else 0xa8c15142a205430a8415042a0053f0a7c062829e853c0a7614e829c85380a6e14d429a05330a6414c4298052f0a5c14b40d4852c0a5614a83eb045b0a5214a029385260a4a149029185220a42148028f851e0a3a147028d851a0a3233dc61905180a2e232428b011e119621d03e888bc0abe145428a0513)) else (if page<22 then 0xb10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad015982b205630ac415842b0055e0aba15702ad855a0ab215602ab85560aaa15502a987900aa415442a8054f0a9c15342a6054b0a9415242a40547 else (if page<23 then 0xb90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c50589 else 0xc10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba6174846605d10ba0173c2e705cd0b98172c2e505c9))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xc90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c3050609 else (if page<26 then 0xd141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433986720ce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a19303258649 else 0xd901b1c36286c40d861b0836086c00d7e1af835e88be0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad30561ab035586aa0d521aa035386a60d4a1a9035186a20d421a80465069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a34346068b)) else (if page<28 then 0xe0c1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20aca06a037086e00dbe05e436f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c9 else (if page<29 then 0xe8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e220400388070f0e1c1c34386070b0e141c243840707 else 0xf0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a40747))) else (if page<33 then (if page<31 then 0xf881f0c3e107c11a001f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b202ee01f83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c8878f0f1c1e343c6078b0f141e243c40787 else (if page<32 then 0x1008200c40108000ffe1ff83fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe4200403a07f10fe01fbc08f87ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d50fa81f4c3e907d00f9e06f03e707cd0f981f2c3e507c90f901f1c3e307c5 else 0x108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b84168111105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c4030805)) else (if page<34 then 0x1108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844 else (if page<35 then 0x1190231c46308c51188230c46108c1118022fc45d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c4430885 else 0x121e2438486890c121624284848908120e241848289031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608ea158423a447408e711cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf)))) else (if page<42 then (if page<39 then (if page<37 then 0x129c25344a6094b129405d84a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910 else (if page<38 then 0x131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f else 0x139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f)) else (if page<40 then 0x141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf else (if page<41 then 0x149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f else 0x151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50))) else (if page<45 then (if page<43 then 0x15a22b405678ace159a2b305658aca15922b205638ac615882b0c5608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90 else (if page<44 then 0x161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae330482b885708ae019fc2b7c56f0add15b82b6c56d0ad915b02b5c08a8ad502da2b505698ad2 else 0x169a2d305a58b4a16922d205a38b46168a2d105a18b42113a2d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45930b2500d001c05920b2316442c845900b1f163c2c7458e0b1b16342c640398b18162e2c5858a8b1416262c485888b10)) else (if page<46 then 0x17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c45e8b5616aa2d505a98b5216a22d405a78b4e else (if page<47 then 0x17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d else 0x1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd)))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then 0x189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d else (if page<50 then 0x1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c67c0c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a23140627816a else 0x199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab1950329cc150ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932325c64b0c951928324c6490c911920323c6470c8d)) else (if page<52 then 0x1a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a063408680806619fe33ec67d0cf919ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf else (if page<53 then 0x1aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d14 else 0x1b20363c2f80d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761ae835cc6b90d711ae035bc6b70d6d1ad81b180c581360e0a35ac2b38d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d55))) else (if page<57 then (if page<55 then 0x1ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d91 else (if page<56 then 0x1c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd1 else 0x1ca439447280e4f1c9c39347260e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e11)) else (if page<58 then 0x1d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e53 else (if page<59 then 0x1daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea51d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e94 else 0x1e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed6)))) else (if page<66 then (if page<63 then (if page<61 then 0x1eac019c7aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3c3c7478e0f1b1e343c6478c0f17 else (if page<62 then 0x1f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f810ffa3e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d80c168f5f1ebc3d747ae0f5b1eb43d647ac0f57 else 0x1fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e60b07cf0f9d1f383e6c7cd0f991f303e5c7cb0f95)) else (if page<64 then 0x202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd4 else (if page<65 then 0x20a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149027204c40948121023204440840951020203e407880e901c2036406880c9018202e405880a9014 else 0x212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a9054))) else (if page<69 then (if page<67 then 0x21a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094 else (if page<68 then 0x222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d4 else 0x22a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114)) else (if page<70 then 0x232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa9154 else (if page<71 then 0x23a447448e811cf239c23ac8e691cc239647288e491c8238e47188e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af020446b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194 else 0x24244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d3))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then 0x24a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a1213 else (if page<74 then 0x25244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a1253 else 0x25a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a1293)) else (if page<76 then 0x26244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d3 else (if page<77 then 0x26a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a1313 else 0x27224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd0097137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa1353))) else (if page<81 then (if page<79 then 0x27a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c99392 else (if page<80 then 0x28245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d3 else 0x28a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a1413)) else (if page<82 then 0x29265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a1453 else (if page<83 then 0x29a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a9494 else 0x2a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d4)))) else (if page<90 then (if page<87 then (if page<85 then 0x2aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a9514 else (if page<86 then 0x2b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa9554 else 0x2ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca9594)) else (if page<88 then 0x2c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d4 else (if page<89 then 0x2ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a9614 else 0x2d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a9654))) else (if page<93 then (if page<91 then 0x2da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a9694 else (if page<92 then 0x2e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d4 else 0x2ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a9714)) else (if page<95 then (if page<94 then 0x2f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa9754 else 0x2fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca9794) else (if page<96 then 0x30266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d4 else 0x6088c109820303e6078c0e981c30366068c0c9818302e6058c0a9814))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 15, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank38221]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6159) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6179, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank37673) j)) : ∀ i<6159, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
