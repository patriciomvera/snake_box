import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<98 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c1904032d01b5019d3285040e11040a03087503040c0f0230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060302a531c304073e54031d0c07090b025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,537) else (if page<2 then (0x1c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010131b8374009411f2e0702318a018008391f1816070202a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06022d33e9601f0a0e19100f090301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c046007095007022c31ad01f001020c080f0505030c1148100f100332a75710106702110e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c02018071103050700,550) else (0x36da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040332c701af0f3a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201f0080703150502049d2ed41b02d16218031c0901370b0301c304190304019d5b30e672020c2f180f0a100b0301ef381801a807211718080433b62f091728034620080502bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a160208070904338c03fe15080106090f080220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c0408050400,545))) else (if page<4 then (0x36d707051c0137060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a080230a302a3473907091f1138180a025b019d2f8603b3081750110802318801800408131c4107032ef302951c01251907030715031b1c21200813110101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233d16122030333fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0c050c00,616) else (if page<5 then (0x2d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f07012eef02b33d43081722370802319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a022eef02b33d43412e0603318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a901880502049d2eef02eb055b1f090107370a0231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac097603020211070301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f01390714050900,598) else (0x33af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070233c6280f06220811070231f32070082b0501028f021d11020a0229080101805b150c030917070236da301d0328050130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d08072005021f01402830050332f003a641071424060331b87a06401705032eef02b33d434116060301b728081804023485120807110f060201c11e02042e33e776060417060401ef010801bd2001b608120807120e090202a301af11030501da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a07010624050900,614)))) else (if page<9 then (if page<7 then (0x30030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0101cc318a581810083853080102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34b2042054111f070235a60b0107051c060233a34c030c1018060202e8019e2eea03bf2807180711090202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c0906032d01f92f8503b31801021c03060f0b0202e833a155180a0707070201b55b33e7600102250b04440a015a32f72c720a050401e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a4180403113f050700,593) else (if page<8 then (0x1c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a06020902100e0a0f06130503070b0202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c030080721060600,384) else (0x1c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f0602019f210137040401c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e0103060220070400,534))) else (if page<10 then (0x2d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c0201807050c080700,574) else (if page<11 then (0x2020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020204a201036201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e0208074109015a32f7305e100a0a070201e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c1c080700,442) else (0x1e01e01090b050101fc0309090401040101020b020003860d010202033030080131f3120e3e3a260601032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f38018621050536ef1008070811060336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050430bf02b71001a8040501b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07015a2d30df70104001371609013192740c052a11071911150a015b32f5107e3b050333ef0f071208071917080230a403e102380710060234f20e082104032d01b5019d30a901c03807220e21011f180d0301c0012e09040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103010090400,498))))) else (if page<18 then (if page<15 then (if page<13 then (0x34b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010101801d020110010101fc03040e0b0500,459) else (if page<14 then (0x3ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c030306380c0800,410) else (0x2a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a0619030204060235f7600a150a0701060906190603080e0131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c06084137090601200802020404080301202002022d31fd019f411e0109670803201e020210100202019e2ed202be41021c02130c18481f07020808080f120230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9300e0109180e0700,422))) else (if page<16 then (0x2008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a0131d7081c1b09180f0308022eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070102a52dfe02b36f2031011f18100a0130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a20117808100700,558) else (if page<17 then (0x33ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f85048a020330b801c00197030320200202200103101010030101e230fe02ca0709111f48180702380c0233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e050233af0103400808110400,460) else (0x3a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c01028f432eac03b3370a1f1804080a0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e01028f2eef02ca10161a481807490a011b02d1018903031b03d1092004021b02d10199030333ab226d03032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09022001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f20110800,506)))) else (if page<21 then (if page<19 then (0x32f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e33804060e10140700,435) else (if page<20 then (0x31db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060240090773040301c0201f0302040601329f035d200402019d319101802503183f090810050b02028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c03012108014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c160800,428) else (0x2be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e1805032eef02d90110070208071918070a0c022f8501ba01b91739016f0701121b53030101f92f850204028f432eac02f279050201b52eef02f210690502028f2eef02cb070815020406081818070a274810012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c06012fd80201de120d092c07141c0411340d0101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b28060102f0435d230401019d2f8603a3077005022eac03a31003042eef02ea211f0927060303a310081f40050230a303a211081f310f19080130a3028b01a8181f200907032f85028b43250b370e083f030608180d0130a303a31708611006012d028f2eef03b318031c0a070729080c013288047c04180500,564))) else (if page<22 then (0x2d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050133d970070f13050220010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a030320010308010334ef0110030230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a1707190900,436) else (if page<23 then (0x30fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405040190600,414) else (0x6003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338051b0800,467)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x1091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a021d0900,488) else (if page<26 then (0x32e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c0602019d2e30e30180221e48070335aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f09050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070101b52e6f2fdb063a01b504050709082010290e10080901161908170132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da221d0309131f0700,541) else (0x28f2eef02cb07081502040608181811271f20100134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800103400818030101b5019d1731ba0e2a070307071107570a160f01018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f4011072039090132e95f210f5202250702328f0180140448031c0908025f30700504030180601f030204380701328f631d03080d481f080332bd6f110f0849031c08032c31ad01f0030c090817193007180a0d0232bd6f110f0849060501f82f8627072101fc03281b110a0730fe27072101fc03281b0a0722071f09013710010180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6005052eea1b01eb01806006190901070a020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132e04f01fc1f0c15054238090232ac0180470830050201f82f8601a301a808381020092f0116210d010180400b34031e060135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a0702018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c474910200700,625))) else (if page<28 then (0x2eef02f04303032eef0390233704022f850104712dfe03bb03032eef03900204038b052b03032eef02d2070a0e051b0a07190a03328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a0403400315180307264008010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030331ba20180703070718080332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204328804084f04022eef02d901100702080719180a0430aa019f10340f0611070332b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010531db010502043703032eef03bb020432880105020c2f0303202020210400,395) else (if page<29 then (0x3970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040003941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c030080703022407003f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c848020231ba2513070307071877090132b801037131b102032eef03902303032eef02f03f03042eef02f03d0204086f07016a01012704140304018b01c018271107180967090132b80103432eac03b33740210600,436) else (0x31fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b0806012120260700,384)))) else (if page<33 then (if page<31 then (0x5001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b4010532970c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff10020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918280900,463) else (if page<32 then (0x34a9018601070140060110010308023e030131d9018708033d050110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f07012eef02b33d43370a06025a32f106781f09012e08012d35b8020331d9018f020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080133d41f18030302e8308803ee08102006022d33a901f807051c17070230fe02cb252b1f1822161809014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130a402a301af0f211906022d34a30711101a070529024f080c0236d70106038d0712300707290700,481) else (0x400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020334d0010433f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b101070140290600,417))) else (if page<34 then (0x48931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050201b5019d31d930110f2848080334a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c2140202100103040838030110010304200202081820030102060468102d0600,433) else (if page<35 then (0x33c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100001f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232f31b1040111621070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e21030332ae5807091817080812073f0b0201f72eac028b018030171807032f8501db3001cf060a20070201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504432eac028b01a808100604019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f030608300900,601) else (0x19c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f08024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a33703032f8a02c93014330503019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b81018040332a9180a1504031030020231f201d429020c0c24070234a2093769040334ac3505051748060334a2404821171006012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca300709310500,422))))) else (if page<42 then (if page<39 then (if page<37 then (0x1942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb203957c0402712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18040531da350a0e090712070202b702161812260a56310900,531) else (if page<38 then (0x35aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f51360900,504) else (0x33a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a060202e832932807071a06032d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e15141605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107370800,549))) else (if page<40 then (0x5a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301f807140d0f050233d401f8071110010e11080134d00f0210010e020f080101ff03020c0720060201fb04111116050233cd7c07071811080908015b33ae22132d37280703010605060709061a06090130a3028b019818101f200504380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070101b633c60906013069070235aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370070f1221370700,512) else (if page<41 then (0x33ac01043381067a030232fb4071030231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030102f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b300501019d2f86028b0180053b1f2908012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070135aa20204811050301f807050c040301fb040809040333c81010680f0211070201f9020421040333c81010680f12060333d401f8071110050301b6339f0648070f090207011f0b0101f807030e13050201f80711070c1d06010199070f03040199070708012011380800,501) else (0x3c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060133ac04086503091325080101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b073a0a00,511)))) else (if page<45 then (if page<43 then (0x19d2fd502023801c003041f021e020711263a10015b30a3038b1818173907013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b34828202107010309030c04050c0f070a10050c0333d01107060317071a02033b0b0233c9260514070a100502120a030110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c040301ff03060810200601039a0206010508040408040a02056502144005000180010132e15201f807141c12780801172ed9018a01c03f05040831400a0102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b06014040043d0400,534) else (if page<44 then (0x19d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108151b07070401fd0f3005020218070202d205020a0707020215110a0301c03f030e04032d3001c00f0504270705276401c02619050502a50c03090315030903090a042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f0603040401a91f071907020815080233d018070415110708065b0a0133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19050607050c0e0217071a0f074a0b0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e48090133c9180e19070a070e08045b2e32d80e0a16020f09050a0a0c0202cb0f09180f0908100f030601470d01061220112a46400700,591) else (0x2fd9029010203710062a080135d80677030331cb0202830816401a070333d005032120050630fe02d2081c04090e0a072206200c02021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f80708021706022d01b52e6f30a901b7093f180a070710110e0201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070101ff05030911050201a00f02070a050231e901ef19030530270f0208090b0235ad0184010b1007060235aa1078180207060333cd01831d040116060132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf0192026407111009032d028f2eef038b281801021c03060f0c0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0180400400,570))) else (if page<47 then (if page<46 then (0x80102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040201e333cf086f040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c092a410700,357) else (0x2001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b90631074405021020450300,410)) else (if page<48 then (0x602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189200402081802021b02d10199030332ef01020309150c204f09031b03cc021c0403101002021001030808080301200103100206490400,366) else (0x20010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030131d101db0c090c06060301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330a0a023201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202104b0300,491))))))) else (if page<73 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then (0x2040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf1402070f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04012d34a30c0309180c140c27100b020c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f4d0800,425) else (if page<51 then (0x33f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120040c4f0400,361) else (0x1c010130fe03da1a030135aa2020480e140601028f2eef02ea070a072011111d130b01080103021010030135ad7e06010b0d0a07011801022c33a00c090a0e06011929260b031e020803010401011e0102180802020602020130fe02d31e1a095f060230fe02d35050040230fe02d31e4939050230fe02d31e532f050201f80106030401f902041110050232bd6f110f0849060532bd6f110f4011031c0803049d2eef02f043180705130901570b00349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e027e02540500,407))) else (if page<53 then (0x2f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec5018003012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0406015b019d32a928071807025809005a30a403f403010180010130fe02cb2629091718070201f82f8602cb1f072011180a0e220b0106022003011c01d201f906051d570700,405) else (if page<54 then (0x31eb01de03030909040a020206080c17070a34110101e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a0133c9030c190305161109162a0b010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070332ef18070502020f29080401a001901f090f19060533d0081704061808100f09030c0309070504030d18100c030a0d021f050c010e0a170111070a02018733c9030c19050833c9030c0910030530070f0a0333c9030c17052510070807030b02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060130fe02cb090609100201051a0e081a1c0e0235a90f314908060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee5b0300,539) else (0x35ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090233cc0408170406201040090131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff06030830050331e946019a01250202061609040196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a090332af019a010e090e020206160a10050d0231e901e0030c19030516110a040b0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040231e94602019826040616021d02390c01338c0818062238060102a80e1109040430093709011503020401070a260a36600b00,528)))) else (if page<58 then (if page<56 then (0x34ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c610400,346) else (if page<57 then (0x26b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f31080230fe02cb260217180928080230fe02cb031c07042d0808210e0b0134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070001800101019d31d930203f050132fa2b4f10040108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063660600,402) else (0x2e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a30203432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101046b0200,382))) else (if page<59 then (0x20202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af09400402319902b0180707042d31080133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc01010180730200,453) else (if page<60 then (0x2d6004018c030c0918160a140b05018d0401bc04120a0410080513018d04018c0e010918160a10040b0702010187110033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf01807b0300,484) else (0x19907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a20040633ca020c090e0a160a1009050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f020101870a00,555))))) else (if page<67 then (if page<64 then (if page<62 then (0x1c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010131e801e1020831a00c2d4801a80f21160805319c102d04281c01a80c0310090309040e020f1103030b0109070c08130a090401cf0107019f291108071f060202c9100f110807100f080230e302e8020b090e110f021807050a0d0207090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b02080504328101e010030507060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f019907070a100f11300101870b00,480) else (if page<63 then (0x1b201bf1029040401c02018030401e10e0907040333d81007021e110e0205090202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c00137030430fe02cb180e19070a07080301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a1007040e01090e0a161109050a0a02510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a01380801870300,544) else (0x185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b2907050d01870800,437))) else (if page<65 then (0x1f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060230fe02cb03040811050505210a0333c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c3007042d32fb01df0305338701d0020501c31c02050a0e0208071108070331c401b60a1f120504070402a507073a01070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e23060231a5072d01f001020c09310701090c022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060131f202b10e013003150919090102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f110717011807010c10030503042c16080133c9030408160b160a070e140b0101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c9010760019807111038071201870900,515) else (if page<66 then (0x1807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d302015a31a701c801060817050507420b0110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b202201870900,519) else (0x2b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b0132b1019f1f041e0504050304030e1f060302c910200f040501a201b20e310e030d070301c03807030e01880600,551)))) else (if page<70 then (if page<68 then (0x3090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c03010838020220200202200103081802023001031010020230010310080801890400,427) else (if page<69 then (0x1ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e020233300701210c01f003090309130503130b0302bb30070927050131ac2d01f0030c091816080301a90e01090714060402a40102090309130404090413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222018a0500,455) else (0x2b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311018c0700,395))) else (if page<71 then (0x2008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af300e010918018e0700,407) else (if page<72 then (0x1b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290020431fa070920040101f0030c091b050301f30c0907140503030309090c0f1d1f080140010310021e030101f00f03060734060201f0030c091f1c060240010310041c0301400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030131d802cb0711071819100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af010340080801910400,380) else (0x2ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c040301ed1804031904060604140a0102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d109204001910600,421)))))) else (if page<85 then (if page<79 then (if page<76 then (if page<74 then (0x30fe4f01fc03040811040205040504180f0f0202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030133d0081007020216180d090201b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c1001960800,430) else (if page<75 then (0x2aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090131d1020601f006010809120d0811170d0110010232812001c0071107190710090101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab10100801990500,402) else (0x2a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc03091821050204010202200201018732a001a90304110e041b031d0b010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae1c02011130019a0700,433))) else (if page<77 then (0x3060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e07019d0800,414) else (if page<78 then (0x2b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f0302040830070102d2050201090707020215210b010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b08036a01e41c0903110311080204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f030204081001a00800,438) else (0x10020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c101009014f01fc030408090e02031411080c0101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040531a402b807030502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c010238080202040401a50300,374)))) else (if page<82 then (if page<80 then (0x5b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010333e0010310010302ba010402ab09020308200202021e0202041c020201f8070315040301ff0302131805025a30a402cb070817020f20090102a809030903211b07010c030507150c0318080102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240020601a90400,438) else (if page<81 then (0x220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024901a90700,405) else (0x1fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070131d901f0010e0918060303030903120504030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18040331d901f0010e091803041909010503050410080f11080133ca0608190803150801b009000e02400301100103020838030110202001af0400,420))) else (if page<83 then (0x1f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b80900060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a11070701210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f80711102001b60600,508) else (if page<84 then (0x2043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f807030202013901b80900,430) else (0x8080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c00700,373))))) else (if page<91 then (if page<88 then (if page<86 then (0x101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218080201c70400,313) else (if page<87 then (0x2bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c0301cb0400,333) else (0x1e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be18040201d40500,336))) else (if page<89 then (0x808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc0900,335) else (if page<90 then (0x1fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa080801e90500,310) else (0x1d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb02990200028202970200,278)))) else (if page<94 then (if page<92 then (0x1a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d502bf0200,280) else (if page<93 then (0x18d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a902df0200,278) else (0x7f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d801010199010101950101019102ff0200,276))) else (if page<96 then (if page<95 then (0x5701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018303a10200,227) else (0x3501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c03cd0200,216)) else (if page<97 then (0x2b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003903f70200,265) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a10200,56)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6220 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6220, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2194,0x6b244960f806d03000b0057,51,0x56746d415a02b1e51607688ecc16962ca021a09b812c852106788dae112410e05800e772d905cbcc2598441ce6610c74293fa2cb03becbfa8ef107e26090c130cef14d64f24a6b9829304a608cc110ee319dc44889618e6419fc60f06780d05⟩,
⟨1045,0x359224b0fd04041e20da06082e80f206102d0160040011,7,0x532820a95142a2a6110c1e0dd0⟩,
⟨531,0x1ac9ca4892c4480da06082e016009003c81840b0057,24,0x4260a842960ae6082a1bf0b43984b308833d4180859e1cc833f8c1e180907e26090c1314d7304460a46828b61⟩,
⟨531,0x359224b07c03680b0057,30,0x57312d62a1e36b810993da16c222489e4982529ae608cc11176e1dc63b7c6770cef22444b0c7320cfe305234147399843307859607428cf0⟩,
⟨1045,0x1ac912586a42020f806001840b0057,63,0x2ab84ac0fd2204a1a2074a050012c8040453f8b280c32264876606a70cbc2c60b6417092e5e612cc22182610264fe898a13c91cc833f867800171df4292453514d51c7c39dc5178dd016702cb87399843307859607428cf51c9e17082cf12c3160060b4c1595fd042660a468297962ff65e28bfb978c⟩,
⟨1630,0x3647a6d07883801a209104001e40d406102c015c070020,8,0x14081a788fd91f4195e5c24c259844⟩,
⟨1045,0xd64892c1f00c004881840b0057,50,0x7688a0722203b30a2a1455221a197820a97f72f185e28593172f3096611089113fa1df44f247320cfe19e060b05248a6a29aa38f873b8a2f1ba02ce05970e73308660f0b2c0e8519ea393c2e1059e25862c00c16982b2bfa084cc148d05⟩,
⟨1045,0x6b244960f806001840b0057,28,0xcf219d421c03f2082a170859c16c8309661102cf12c3267057ec5351829145e2c00682982d305657f41098e73308660f0b2c0e85⟩,
⟨1630,0xd64892c1f00c004882000b0057,55,0x3a3807f8ecc078247003870eff1dfa5fdcba8178f2f185e2cbc50b26141a612cc220cf522444b0c9fd1314002e29245350e3e1cee118879b11fe140c36b820a8e4f145e2c00c16982b1ce6610cb2c0e8527925354afe8e6419fc60f07aa0efa042660a46828cf0⟩,
⟨1630,0x6b244960f806002440b0057,48,0x28543bf8baa12eb2fea5fe8c08145623ca515c7660ed116942d2c32f0f3623fc3d50c22112227f44c5097612e825863be8c1493c929aa33c05030dae082a393c5178b001a0a60b4c1595fd042639ccc2196581d0a399067f183c⟩,
⟨1045,0x359224b07c03000b0057,53,0x33600fe20f409b88331bd850a872c92ea25d6603833e978b08701a401f906d50cbc28186d70415145e2c00c259844258639ccc219338262857ec9e48e6419fc60f067800171df460b4c158e3e1c9e57f473b8e852cb060b85248a6a30523414a6a8213⟩,
⟨1630,0x6b2449610107c02440b0057,49,0x158822ae56745238f79158841b07b78fd2237e33a474712001b5c3b304b2096a2a1e54504e48ed73096611073998431d0a4bb09618a6a27925354afe8b6127b43d50baf978e1f62105477d0213305234149fd0cf02cb0399067f183c⟩,
⟨278,0x37afa6e12588743e01c00c806302000fd07883a01b60c105c02c012208804001840b0057,15,0x4582868caf26843bfca7511222586535498a00171df460a45b08dd0⟩,
⟨278,0xd64892c1f009104001840b0057,54,0x77e92000a1a25a808089b51d980458b97984b308833d48910e7330864c5097612c3002e38f87278e771d0a2d849ed178a2f1e5d40bc5975f2f1c5fdcbc607020cbc4f24a6a95fd1ea85e90bc68fb11df4084cc148d0527f459607320cfe307810546780dd0⟩,
⟨278,0x6b244960f804881840b0057,46,0xa49148415ee480477f94ea1da23b306df0dbd022c611089112c31ce6610c742931427925354afe8b6127b43d50bc517502f165d7cbc717a42f1a5fdcbc60fb1082a3be810998291a0a4fe867816581cc833f8c1e065e⟩,
⟨278,0x359224b07c02440b0057,31,0x3bf48e991fe1b5c045832f175f2ea05e3cbc7178b2f143ec47aa112225864fe8b2c13141df460a49e494d52bfa084c7320cfe307833c06828415⟩,
⟨1119,0x35939ba12584041e20db06081e40b4011,3,0x36b8a87845f⟩,
⟨1630,0xd64892c1fa0f804001840b0057,56,0x1da233d8a1e069e280232bca150af7221a4baca75170922444b0c5b093da08be105467a8dd02f146038bc597a42f1a5fdcbc61009025610781f915fb1ce6610c00b81162d0e612cc2213fa279253547320cfe19e038f872795fd1cee3a14b2c183c1df4084cc148d05⟩,
⟨1630,0x6b244960f804001840b0057,33,0x69e0ca41170318096a034826d4766065e2d285c24b97984b308839ccc21983c2cb03a1499c131425d84b0c00b8efa1ba010781f901162bf6084cc148d05⟩,
⟨1630,0x359224b07c01840b0057,50,0xa00943c28542bdc97594ea1da23b306df0dbd0cbc5e90c07178d2f164024095841e2d0e612cc2212c327f44f24a6a80171df438f872795fd1cee2d849ed0cf008be105473998432cb03a141f901162bf6084cc148d051cc833f8c1e0cf5⟩,
⟨299,0xcdd092c2300db04c02400f2057,5,0x70602564c5000b8efa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨278,0x1ac912583e00b0057,48,0x29083c7cad913421b445e90bf1978d1fd640249410f59025636b832f045f07e404589ed04151c7c393c9e495fb1df44ba097492ec2bfa535410993fa19e039ccc218e771d0a5960b43984b308833d49618e6419fc60f0c148d05⟩,
⟨531,0x35939d012584041b40c005d02c012208703081600ae041,55,0x2ee061707b21f2c1f7479290e81ec41a209490f53256048b0326065a023a17dc2f18619178a25a834b06a70d3c1a103660a7f2d0e5b20b84984b22444b0cb200e771d0a59606e815c21a08005c76b8ecc2c9c33d8768964f022c399067f184430786088c119825⟩,
⟨1045,0x8743200da06802e81600a004d8244110087,6,0x8800f771e1641b0891176c⟩,
⟨1119,0x6b274db9d012584041b40ba058024410e06102c015c080018,51,0x301c1d98c411770324867506aa23f632bc20a8f121d283c947dd0f1a2ed65d989490f5325603ff8295850d2e12612c2cf12c31a0a590073b8e852cb0374023115d42b84341076b8ecc2c9c33d8768964f022c399067f1844307860945361832⟩,
⟨531,0x1ac9ce8092c2020da06002e816009104381840b0057,55,0x56746180f792994416cbaf980722b85e38bc505f715843ebc30c8f5427b625a04b506960d4e1aa83d8810e0a94042822f982d15f62c001098a4914d86094b43970930964b0c68296401cee3a14b2c0dd0002e3b5c766164e19ec3b44b2781161cc833f8c22183c⟩,
⟨1119,0xd3767442800c00540200078020,6,0x462066e0d0e1f743d80aff⟩,
⟨1626,0x6b274dd9d112583f81f80f907883681aa0c005d02c015009104382000c205e,36,0x10f025a846212000b92532820a8e94300e3c9478d176625243d4c9580ffe0d901c3822f96c82e86612c2cf12c33052590073b8e852cb057507688a7f15fe3b30c22183c⟩,
⟨467,0xd64e9bb3a224b11688742020fa07883a01b40d606002e81600a9048821c0fe07d03081780b0020,47,0x74c42b904d0cc607500e4855925a43f5028012c422b8416c7bc8a492b3a16fc8128c30237225904b50619082a1a1034b06a70d545b20b84984b308860f02cf12c3304c60a46e8001a002e3b5cc158a7f15fe3d50bb6175f⟩,
⟨467,0xd64892c2020da06002e816009104381840b0057,34,0x7ff06c80e1c074ca65176a300e5e38bc50f331ea84f6c32d0aff042660a468296401cee3a14b2c15c21a083b5c766164e19ec3b44b2781161cc833f8c22183c⟩,
⟨467,0x6b2449610106d030016009104381840b0057,25,0x93e0f60222447309740fba28b45800a2725b0536096d94d903a63b5cb2c16c8309661109618e6419fc60f0c148d05⟩,
⟨531,0xd6488742000fd07c83c41b80d005f02e816e0b00530258114036,15,0x5384c0714a328f25fd84ac0955221a5e58b200e771d0a5960c1e1487⟩,
⟨531,0x1ac9ce8092c2000fd06002e81600a804c024410e08003081600ae041,59,0x45848f3905b2fea5d3cbad8213204e212842b8768155c32bc6a906630d103dd42d902d60c18187027704f20d141dd83d886320bc6119006d055902140474295816e2d0e5b20b84984b30880c042cf11222586590008b0e771d0a59607320cfe3078374000b9825149229b068286cc⟩,
⟨1630,0x35939d008003e41d00da06a826412208a,8,0x21c8601894911c124504ac095915d4⟩,
⟨531,0xd64e74049610007a03001740b0054026012208703081600ae041,35,0x52fcc0214a728ae48047688b3a290e084c3bb0d052c80045873b8e852cb0399067f096a02dc042816b85e3023a005cb43984b0a56609489112c3308860f0180859e⟩,
⟨531,0x1ac9ce8092c1b40c005d02c012208703081600ae041,45,0xb3b1dfe1a84bfb975f301c5d40bc6178e2f165e28799903827b6084c16b861c0d14178c2ac811d0d985a1cc25984406021678aea00170a5619780e995c21a08590073b8e852cb0399067f183c022c44889619825⟩,
⟨531,0xd64e7404960da06002e816009104381840b0057,56,0x287e5154ace920022003b38a650ecc284c5660b1690f51da2528ca53953328006030bfd178a296240ec7d793d00f6238f84b4182d1ca02c00109810a12d414ac0b7065e304a5a1cc25984422444b0c68296401cee3a14b2c0e6419fc60f0aea15c21a08045800b81d3⟩,
⟨1680,0x6f5f4dd9d1125830015009804001840b0057,14,0x28208c405b216fc36416872d904b0c180859e30521f743d80aff⟩,
⟨1697,0x6b242000f907403681aa0ba04d8264122087,7,0x46e4bb88fc1300c48a095915d4⟩,
⟨1706,0xd6484001fe0fd07c83c41ac0d506802e016009b,22,0x9c5137229c258b4b1096392a664b98a6014b730206010bfb97f528ae5160b200e771d0a5960c1e15d4⟩,
⟨2194,0x3593a6ece8892c2000ff07e83e41e20d606a83001740b8058026012208701c00c0040018,35,0x1830280066d261e2184a12885728023ed8c071804300452fca53948412d4480435516c830966110c1316401cee3a14b2c183c2ba860ac57f8a4909f060a42cf12c3⟩,
⟨2566,0x6eaf4dd9d112587f03200d506803001780b004e026012208804381f00700370180090040018,19,0x3548191032f10520db8336905b0c183dd406f05000a4c5a50b64184b304c60a400b8aff⟩,
⟨2566,0x3593a6ece8892c1fe0f407883a01b40d506803001780ba058026012208804381f00700370180090040018,21,0xf7720b6441c8ae130f140c3c3089112c32fea6040a2b97602ff4516073b8e852cb03b30c22183c⟩,
⟨2754,0xd64892c1b40c005d02c015009104381840b0057,56,0x274058d8b1c8e0204e23d787ae02ce140c5fdca2c120112c85210a4394c1112423107660ed109f02ce459d02d90d201f7409887b02d0e5ab8c25984406021678aea00171c7c393c36406a103a6570868216401cee3a14b2c0e6419fc60f008b12c330522bfc1098d05⟩,
⟨2822,0xd7b6b274da24b118089043a10006803201800ba058026010007d03081600ae041,28,0x185c2ee034b0b0619ec3b44888145428aa4428b84984b308844889619640022c39dc74296581cc833f8c1e0dd00d9060a468297f7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1281,0xd64892c1b40c005d02c012208704001840b0057,45,0x50105b62ee06750caf160c3b30351170930966110180859e1ba034c067a982c0d901a84ae10d04258660a457f82131a0a40e00e9978a2f185e3cc07178b1e663d509ed8ac22c80045873b8e852cb0399067f183c⟩,
⟨531,0x6b244960da06002e816009104381840b0057,20,0x16762cf0280903815842bfc1098d052c8039dc74296581cc833f8c1e15d42b84341008b01d3⟩,
⟨1281,0x359224b08003681800bb05401840b0057,46,0x9bd94e7240e3a7cc0218021d984a4891412b025642ce42938a2705b21f743d816872d90612cc2203010b3c3ab4b200e771d0a59607320cfe30785750ae10d04022c507496d14d825b04b7496186ca16005364c148d05⟩,
⟨467,0x359224b06d030016009104381840b0057,33,0xa2716721564766052725b24a407998f5427b6140471f0e4f16005360a6c821303a65b20c2598441a084b0cc148d052c80045873b8e852cb0399067f183c⟩,
⟨531,0x359224b080830016009104301840b0057,48,0x420148416710a20b48259030c868408be1a9c53f8cf61d983b44b27164f1dae5a1cb64170930966110180859e304c590008b0e771d0a59607320cfe30783740771178a1de21b2c5800efb30523414c12982330443b8c89112c3⟩,
⟨467,0x1ac912583681800b004881840b0057,49,0x162127044ecc84c109d079650009ed855905c014a49590213305c29243658a6b29ae6088c00978a16003b887718ef11df6074caea15c22d0e612cc220d040602167889112c3304c60a46829640022c39dc74296581cc833f8c1e0462⟩,
⟨531,0xdd5e6e849610107c83c41b60c003081600ae041,33,0x4ef152e0dd063e03ad2b3a31d83260c300b4625a830c86840d2c1a9c34f0a7f19ec3b30768964e2c9e3b5cb4d96c82e125d0cc258dd025d817082cf12c3⟩,
⟨736,0xd37092c2800db06002a0100020,10,0x33c86752670231053518290fba1ec057f95fd⟩,
⟨971,0x1ac911403e41e20db04d82040c2041,3,0x2cf4c0b1810⟩,
⟨1657,0x6b2449610007c836c1800b005402440c2057,42,0xc07142530045004a5f8fb6294e52109001457079659807660ed116722ce817012920fe01ec0b4396c830966110b200e771d0a59607320cfe3078535497612e81df4170857f95fd0b3c4b0cc148d05⟩,
⟨1698,0xd64892c2000fd07c83c41c00db06b02c0152087,4,0x202440e496194d5⟩,
⟨2754,0xd64e9bb3a2230112087432018c08003c41d00d006002e816009e04e02441140880438200078020,27,0x25604b216371efa3de8342162120b64c64768942622d0504c8880efe22145150a2a96582d90612cc22183c15fe5e58bce17f7⟩,
⟨467,0xd64892c1800b004881840b0057,56,0x180e31f4620869e0d3447e48fd8caf158429fc76606a207965d7cba8178f2f185e34bc7178b2f143cd07aa13db0cf2084c2e10e3e30642bfc727982c1df457f498a14d52670074cb84984b308834102cf1122258660a46829640022c39dc74296581cc833f8c1e0dd0⟩,
⟨2822,0x69b84960ae0560184082021,4,0x28021b283661829⟩,
⟨2840,0x1bab08083e41e20c002080e0060020,3,0x19d0b270ed7⟩,
⟨2822,0xd64892c1b40c004881840b0057,37,0x52b304a1a84a0085012b84341096196401cee3a14b2c0ef530520b64180859e2d0e612c58c0b060fba1eac1fb846223c0479058011ef1a0a24180e981161cc833f8c22183c⟩,
⟨467,0x6b244960c004881840b0057,11,0x5004afe94d5160c47908f001d31cc833f8c1e0d05⟩,
⟨2822,0x133092c0fe07d0308144098011,6,0x75c0c0f08b8374063b0457⟩,
⟨2854,0xd64e74049610106001840b0057,53,0x339026e20986f0038e06a20e545cc0d4c152a0dd02678b0015342a6032284db134626e44b50b060bc6006030c83f230441a58353869e30461bf4c12969b2d905c24ba1984b22444b0c6828dd003a63b5c766164e19ec3b44b2781161cc833f8c22183c⟩,
⟨2876,0xd64892c2020da06001840b0057,57,0x105320f03f487ac92b00a52156434410252458193077185f50b48535c1f883f2160c25904b513db0c321a1022f86960d4e1a7853f86c315fe2c9867b0ecc1da25938b278ed72cb05b20b84984b3088167889112c31cc833f8c1e1824304c60a468281161ba0074cae10d04⟩,
⟨1688,0x6b273a024b10e87c02000fd06002c010006102c015c082030,44,0x2e6259bc52181b2074431f467b00a80d30023c34f0caf221a3b3cb3d170919ea590008b0e771d0a59607320cfe1ba0536053606fd07e4074c00d00183044608cc129122258622284b508742d90612cc22183c⟩,
⟨1688,0xd64e7404960da06002c015008003081600ae041,58,0x84209391da23f4842b86390c981dd83d885e30fba028c33a0ecc0d30222843a08c22d285b2037e8a4929b0341453603f21dc64a48c00976b2f366018bfc1804256405e800c18223046609489112c303a65a1cc2598442c8039dc74296581cc833f8c1e15d42b84341008b0b3c⟩,
⟨2877,0x35939a20d403a01700b0054821c0b0041,6,0x7998b2a2d0e612cc22183c⟩,
⟨3305,0x19d012583fc1fa0cc04c825c02200f,13,0xc760720562431914841fa23f4877198223046609489112c3⟩,
⟨1688,0x35939d012583681800b003081600ae041,64,0xbee4c3c03f127f04423d68167108419d2023c657910b28b03b307688b3916741a604610b3d2ff05dacc019804300c3f0474f92b225204a4891412b002f459e8b43984b3088341475696401cee3a14b2c0e6419fc60f06e815d42b84341008b0b3c29b029b037e83f203a63b8c00c18223046609489112c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2877,0x6b273a024b06d03001600a804001840b0057,55,0x2604322896a160c178c76880a322203978766145428aa4434bfc0455195e600cc02180108244ac821f81a22cf45a1cb4a174330966110b200e771d0a59607320cfe30785750ae10d04022c2cf0a6c0a6c0dfa0fc80e980183044608cc12912225862c0034c0d05⟩,
⟨3310,0x1ac908003f41f20f106d03541800b705802a4114087,15,0x58b487a9621294854cca0013ed2076590073b8e852cb060f0aea13db⟩,
⟨3311,0x36a1ac908003e41d00da05802a4132087,5,0x1009252060f0b2c13db⟩,
⟨3312,0x35939d012583681800b005481840b0057,44,0x13e3b302f18cee04760a844b4049f0a5605b80620cef2d0e5a50c25984406021678b2001161cc833f8c1e15c21a082cf037e83f203a63b8c00c18223046609489112c31c7c394058006981a0a39dc7429658⟩,
⟨1688,0x1ac9ce8092c1b40c005801840b0057,48,0x1b803b447661110221a5150a2a97f8195e600cc02180108244ac859e843f034433c0580069800300fc8c1118230dfa29b0a6c18252cf45a1cc25984422444b0c68296401cee3a14b2c0e6419fc60f00e995d42b84341008b0b3c⟩,
⟨1680,0x35939d112583681800a804001840b0057,44,0x5a61d501ee067c21c820704611806107a1cc452612b2252448a095807dd08be1a403d816ae2d90612cc2203010b3c448896196401cee3a14b2c0e6419fc60f0aea15c21a08045859e06c315fe60a468281d3⟩,
⟨2877,0xd64e74449610007e83e41b40c005802a413009004382000c2057,26,0x1f904380a52199c07c896419dc005cb4391221cc833f8c1315c21a0816fc961859e2d90612cc22183c0d862bfcc148d05⟩,
⟨2877,0x6b244960fd06d030016009804001840b0057,27,0x84815085590a520fc4c110ee3167a5a1cc25984430780c042cf112225866090c13011616781b0c57f98291a0a074c3480698⟩,
⟨3310,0x6d4359210007c83d01d00da05802a4136099,4,0x1de2600467792b2⟩,
⟨1136,0x6b272ee24b07e02600c205802b8104040005,14,0x23802d701b41564294984430780c042cf112225866098c148d05⟩,
⟨1136,0xd64e7444960fc06d030013008704001840b0057,37,0x14a729945000c06103b016225904b5066708700fc82380179002e5960b438e6419fc5750ae10d04022c2cf034805bf25861678b64184b0d862bfcc148d0503a63b30c22183c⟩,
⟨1136,0x1ac912583681800b004001840b0057,40,0x87022201f898221dc611c053f8ecc167a16fc67706902d90612cc22059e22444b0cc1218262c80399067f183c2ba857086820116167838f87278e771d0a59603618aff0d3060a468281d3⟩,
⟨2184,0xd64e9bb3a224b08003fc1fa0f907882e81600a804c0240082018,40,0x2ff05168c02142a294c20cc3a39639016638086f00271026202c815c0018305c0fc8c110a49118414a427c16ae309661102cf112225866098c149640307838f87278e771d0a59603ee87b0⟩,
⟨2877,0x359227f12584001fa0da068833016009903081600ae020,33,0xd5224fe1a70aac0c7d2b3a31d8b84984b3088374074f8ead195e4390c0312b22c8039dc74296581cc833f8c1e15d422444b0c9581292022c48a0ae10d04⟩,
⟨2184,0x1ac912583681800b005401840b0057,68,0x10ae40881340f5c059c42107e9148412d4562459e8a490b7a04c428480172ff04390771176b2216600cc021801300c1aa8959129224504ac044402d90fba14043d816872d5c5b20c2583010b3c448896196401cee3a14b2c0e6419fc5750ae10d04022c2cf0c1586c33052074c7688b3a1d982ce42380aff0d303414c22183c⟩,
⟨2877,0x35939ba12584001f20f106d03541a20b0054826012008704081840b0041,12,0x167605e481c00172d0e612cc2216401cee3a14b2c183c⟩,
⟨1136,0xd64892c1b40c005801840b0057,46,0x10902a10ab214a41f898221dc62cf43550cee27b622207660ed116722ce823806c31c7c2bfc727869816785750ae116873096611068203010b3c44889619824304c60a46829640022c39dc74296581cc833f8c1e01d3⟩,
⟨971,0xd64e9b84960f9078836c1800b00540184040011,39,0x50a8419945a016638086f017f81d983b4413883cb16722ce815c01310fba0b803d816ae2d90612cc22183c2586005c77d0e3e1c9e39dc742965808702bfcafe982e149229a8c1494d5⟩,
⟨531,0x6b244960c005801840b0057,38,0x22e00a812d418c033381a416723b3035103cb0870084c36183f2002e2bfc53515fb1df44bb0afe9314267011c0b4a16c83096611068212c31cc833f8c1e18291a0a04586e801d3⟩,
⟨971,0x6b273a024b110866015009904802000fe06102c015c08203f,41,0x24059c1cc05c1908413e648487e880db00fc18306a906320bc61a9c3260cf62d905c24c259844307834146e806fd07e4575077180183044608cc12912225864ac091415c22bfa34109490116⟩,
⟨1136,0x133092c2c00ff07e830010006102c015c082030010007c022005,7,0x31d861884570d2c02a03290dd0⟩,
⟨1136,0xd64e7404960ff07e830013208003081600ae041,48,0x4400b3863b108418623f4403f011b0c64178c238167a2d285c2437e83f203a63b8c00c18223046609489112c325245dacc0312b22c8039dc74296581cc833f8aea15c22bfa341008b0b2612d421d0b64184b308860f04830213⟩,
⟨971,0x35939d0125830015008003081600ae041,58,0x84209391fa4215c31c87760f62178c3ee80a30ce83b302380ed10796222843a16942d90241810986fd149229b0a6c03f21dc64a48c01176b2f36601895901a200306088c11982522444b0c0e98d052d0e612cc2216401cee3a14b2c0e6419fc60f0aea15c22bfa341008b0b26⟩,
⟨1136,0x1ac90e403a01b00d50680324132087,2,0x7a30f5a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨105,0x1ac9ce8092c1800a804001840b0057,81,0x119b23125010a9514242b182e7cad396212a5e484896501a41d98443c63a0c2e177011c063b045708aa32bc2090a3d16000f2c034967a2d280c042cf0dd0120c084ca6c0a6c0dfa34c067a83f21d3e4ac075692921f8248a0771980630045f0cc0097b52ff0601095901a200306088c11982522444b0c0e98d052d0e612cc2216401cee3a14b2c0e6419fc60f0aea15c22bfa341008b0b26⟩,
⟨971,0x4fe2210f805802000ff07e83d01e20e807003601aa0d0066032012806102c015c040011,12,0x2a404848b168d522b541a70ad4845718fa567463b17a8⟩,
⟨1688,0x27e0e703fc1e20d0067832818c08e,2,0x8c495a9⟩,
⟨1706,0x19c0cc06401840a2011,5,0xc071774115c2288455⟩,
⟨971,0x6b273a024b08003fc1fa0d005882640c205802b8104040011,63,0xe402f18c07010001f8c190221045e023835506981ebc3d4816710841fa45210ac483cb2af8443c238167a2e12612cc220dd0120c536077180183044608cc129122258648a074f92b01d5a4a48c01176b300c5ee0be198012f6a5fe0c0212b22c8039dc74296581cc833f8c1e15d42b8457f46820116⟩,
⟨971,0x1ac9ce8092c2000b104c82040c205802b8104040011,49,0x2ce0442421003f0fd10bee4b109659465195e0f2c7660ed116722ce8b3d184b30882418a6c00181d3e4ac075692921f8248a077198223046609489112c32ed65dc4c0312b22c8039dc74296581cc833f8c1e15d42b8457f46820116⟩,
⟨105,0xd64e7404960c005401840b0057,69,0x33900fe20d072c94242b5456a47688dc01d98443c63a0c2e177011c0098845708a2115465787b1082460b451e8b00079601a4bfc17b53008600474f92b225244ac00d1167a2d0e612cc220d051d5a590073b8e852cb0399067f183c120c084ca6c0a6c0dfa2c981f901d32ba85708afe8d04022c3b8c00c18223046609489112c3⟩,
⟨105,0x6b273a024b06001840b0057,29,0x12b230022cac9e40af300d25750ae10b262bfa5360c12968730966110682112225863414b2001161cee3a14b2c0e6419fc60f00e98213⟩,
⟨971,0x6b274dd9d1cbb092c2000f9078824010206102080e8060029,46,0x5cf8457273c0238c00839f294c1d1c40e16362c7202cc3f30e021bc01d9413880b2026202d815c00181dc60fc8c11167a2d5c612c89112c32c8060b071f0e4f1cee3a14b2c06c330521f747688b3a1d982ce4c22183c⟩,
⟨2184,0x11087f02000fd07a03c41b00d5066032013a094,5,0x152024244c5498797a8⟩,
⟨2854,0x6b274dd9d1cbb888443a1fc0f807202000f407883a01b00d506002e8162099045021c10206102880e8052020,31,0x1d5040e0264010a0170336832201b618302fa8888221e11c064d8caf2d285ab8b64184b304c60a448307dd1d982ce457f9844307848a00988017⟩,
⟨2877,0x1ac9d36e6eb2ee24b08003f41f20f106d03581a00ba05882640d406102c0140082029,47,0x37801388155059c2ee08420c2e1fa2046c97705f51110443c23816942d5c5b64c259844304c24183ee92281d3e4ac0756929230026008bb597b52ff0601009880171dc4601895916401cee3a14b2c183c2ba8570889112c3⟩,
⟨1281,0xd64892c1b40c005401840b0057,78,0x70102712c720b38a78908425a44b4c7e892ee25965198a328b3d164c04c400b97f82f6a604c8720ee22ed66010c011801300c3a7c959129224504ac029483cb1d983b4459c8b3a2ba8140434815c22d5c341089112c3304c3ab4b20182c1c7c393c73b8e852cb00b641809687163004587320cfe0b7a1f743d806c33052074c483021315fe01a4682859e2d90612cc22183c⟩,
⟨1281,0x6b244960c005401840b0057,24,0x7960b80afd85010b7a2c603ee87b02d90612cc22059e1cc833f8c1e0116120c084c3618aff00d260a468281d3⟩,
⟨105,0x359224b06001840b0057,39,0x46a4bc18fc127da48a09580179002e2cf0ae10ef50bb44c10a6a93c0277c4f242808aff00d2084c0e98dd02d0e612cc220d040b3c4b0cc148d052c80045873b8e852cb0399067f183c⟩,
⟨467,0x1ac9ce8092c12206002c015c070020,38,0xa438d6f0eec1e9807c01212d0e612cc220a491a0a29b000c0f8f23ae3b8cc11182329b047f8295865e2c2836b8ae10d042bfa590073b8e852cb0399067f183c022c44889619825⟩,
⟨467,0x6b273a024b06002440b0057,45,0x96809aa521c0350d6f0f6247bcc168b000a8c074c2ae052b1f1e19788eb91fe2d0e612cc2203010b3c3414b200e771d0a5960b0a0dae00d2399067f183c022c5360ae115fd1a083b8c00c18223046609489112c3⟩,
⟨418,0x1ac9d3766881f20f107083681ac0c0054026c120058,11,0x49d80d1168730966110c1e15e700306088c119122⟩,
⟨418,0x35939d012583000b0057,41,0xf672b1e40e07b417eb2f504f20c029804300460049eb94be297a4f6c0d101d31dc65750c1115e72b84608cafe94d8304a341089112c31a0a590073b8e852cb058506d700691cc833f8c1e0116⟩,
⟨467,0x6b244960da06002c015009104381600ae020,49,0x829010a19b41910a7f12c8140006f0ecc290e4c446a908c41b2e35bc28b851d09f00f0416c96582d0e5a50b64184b30880c042cf18263052585023111fe0fba1ec057f81a21a0a49d8af381161b5c01a47320cfe30784b0c6820017⟩,
⟨531,0x11802c015c0700370148064014005,2,0x26a806a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨467,0x359224b06d03001600a8048821c0b0057,48,0x2fbc3684bb613391b1621e046204f804261b644b21311290e1afc6cb8d6f0da21b7838701d3002e5a1cc25984406021678c1496401cee3a14b2c161423fc1f743d80aff0344341493b15e7022c36b80348e6419fc60f09618d04⟩,
⟨1281,0xd64e6e84960f907883681ac0a804882180d4060,21,0xd5d23ac5794a4e182230023b887718ef122444b0cb200e771d0a5960c1e161423fc5708af38dae⟩,
⟨467,0xd64892c1b40c005402440b0057,29,0x2d90a4e1b78a0091e423c0074c28092762bce5a1cc2598441a084b0c180859e1cc833f8c1e1829022c36b80348e4f15fe1ec068281a2⟩,
⟨467,0x6b244960c005402440b0057,30,0x8758d90256247000a880171df4074c3d816873096611089112c33052590073b8e852cb0585008b0aff034434148ff0dae00d2399067f183c⟩,
⟨1303,0xda86b242000f907403841b40d605802a412208a,9,0xf541e683b88a5e8e9a3078596075693db⟩,
⟨467,0x359224b06002440b0057,53,0xed122202d30a2a145515845fdcba8070e2f1e5e30bc5978a14fe368879b0f341d983da47aa10121df44ba0974931429aa4ce028b91de27b6074c8ff18441a08448896198292c8058506d700691cc833f8c1e011615fe38f872781a21a0a39dc7429658⟩,
⟨49,0x6b244960da06002a00b0057,61,0xecc284a29fc74f866d290e1d504198747103800c40598b7e1bc009c409880b6057002c800c182e07e4608852488c40a52149c27c02d90da649d8aea15e72b845a1cb5716c83096611068203010b3c4488961982630523ab4b0a0dae00d2399067f183c022c393c0e987dd0f602bfc0d10d05⟩,
⟨49,0x359224b06002a00b0057,54,0x6d497e22b6460144b514a004d01d1c40e00b31bc009c495882b8016404c409108c407e4005c36a8a6a2bf63be897412e925d84c5099c00310fba1ec0b4396ae3096611096198292c8039dc74296582c2836b80348e6419fc60f008b0e4f15fe068868281d3⟩,
⟨1680,0x6b244960da06002600b0057,53,0x2ce00761290ac790331e6843bc7b413c901f005e43699687309661102cf182915fe38f872781d3297a6004c0213d72bce52f8aea15c227b6005c4b2103a1dc43a68b0a0dae00d2590073b8e852cb0399067f183c1d5a341089112c30062045868281a2⟩,
⟨1680,0x359224b06d03000b0057,53,0x14f42c7258a0b109382240e21e096e92d825b44b6c71b09061f783ff867792280d20604c4b21802300240e877115d427ae52c074d15e72b846110682112225863ab4b2016141b5c01a47320cfe30782bfc71f0e4f0344341473b8e852cb04f6c0188116⟩,
⟨1727,0xcdd092c2300db02c0104032011,4,0xab2026000b8efa⟩,
⟨49,0x1ac912583000b0057,43,0x56c8a420da927aa5f88bc7978e2562402429406bf07e44f24afd8efa25d04ba497614d50d2000c40e98e3e15fe393c0d116141b5c01a4b43984b30884b0cc148d052c80045873b8e852cb0399067f183c⟩,
⟨105,0x2000fd07883941b80c105d02e0140040,3,0x538457794ea⟩,
⟨401,0x6b273a024b05402440b0057,65,0xaea195e30b85dc06960d3c06446e00ecc00d233d8b108ed12948529ca5f89240f641ec4c01810e0a9404286d70ae60a5654ccab395e725cc47508f5865e15a25a1cb84984b30883414b200e771d0a59605b095131cc833f8c1e14c2006253605360d3019ea5750ae115fd1a08045800c18223046609489112c3⟩,
⟨418,0x1c108003f41f20f107403701780b7,7,0x5384a51180e30065e88bd197a1⟩,
⟨467,0x69b84960f106082c4150028,3,0x1eaca1a1418⟩,
⟨1680,0xdd5e6881f20f107403701820be05b82c0120061020008003a005,11,0x6887660af7013e0694b4a184b2a2653081f91823⟩,
⟨401,0x6b273a024b05402600b0057,54,0x57715e726b236b834801d31aa44ca0191007e0c64178c269023312481ec415085550a9c28b424f852b01881c24b43969430966110180859e1a0a590073b8e852cb0399067f183c16c200c453615d42b8457f468201160030608889112c307e40644c119825⟩,
⟨1680,0xce8092c2000f90740354182099,9,0xfc1250648a077198223046609489112c3⟩,
⟨1745,0xd64e6884960f907a03c41b80d606082e815209f048018404001d,41,0x132522fe44007a90f5c284a5200a000f00301c40d0bc617fb03445e98bd217a22f465e847661327013e0694b4a184b3088590073b8e852cb060f0a8994c21dc60060c11112225864f281f91823⟩,
⟨401,0x1ac9ce8092c0b0057,52,0x269c579c56e8dae0da23548191007e0c64178c2690233145a0a84062070907e42b0c9e500da032214ac34800181dc65750c1115c2304657f4a6c18252d0e5a50c2598441a080c042cf11222586590073b8e852cb02d84a898031022c399067f183c⟩,
⟨1745,0x1a6ed1f88942000fd07a03c41b80c105d02e01640b00540280128040,7,0x4dfca8697a224102bbc57494ea⟩,
⟨2754,0xd64e9bb3fd9d111284001ee0f407883a01820b805902c01500a004a010007402c,16,0x2c6e5884a2d97f827084dfcbd217a224102ba4419882c30785960c16982b⟩,
⟨2755,0xcdd047013e09b04c01f40c202d010006c030005,7,0x21419200de09e8175c32d9826⟩,
⟨1745,0xd64e9bb3a224b11284001ee0f407883a01b80d606082e016c0b005402801300940308080030005,36,0x2900510cb14945b2ff04de49bf97a42f44482057493050a4c2b0c42b884a106c2b0876606d128e45a50c25984430782d84c16982b2ffa60b852484f80b3c4b0c2939829⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1745,0x6b244960da054026012206102c015c040005,63,0x25a80a70bc5177030b85750caf0d2c1a786e00ecc00d233d870116211da25290a5386d1297e48c8a99956725cc600c5650ae60a4e143416c96872d5c5c24c2598440602167889112c3305259005b09513298460b071f0e4f1cee3a14b2c07b01a0a0644aea15c21a0804588f58e6419fc60f00188dd0⟩,
⟨2794,0x4cc24b08003f81f80f107403941c00da06b03041740b7050027c122087,27,0x45a08b094541ede5128900159b29943dccbfc175f2ea0601cbec97782f485e94bd117a115da4ca07ba85d70b3c4b0c5b091eb⟩,
⟨2854,0x1ac9125836817409104381840b00570148084032005,71,0x50fcace940128a03b388aa12001f2c44eca6517f82ebe5dccc0397a42f4a5e88bd08ae9260a17dc3180aea1d9801a4b108ed12948529c4b2096a0a7214c8109854e2d0e612cc2203010b3c60a4682982d305606446e812e624642b2889112c3297e600c573070e23d62d84b200e771d0a5960a6115d42b843410a898031022c399067f183c⟩,
⟨2876,0xfb04001ee0f106b030416c0af056028013e09b048821c08001b,12,0x28fc3eac7ad8f5c2ef04184bd08aed264a175c8f58f77⟩,
⟨2754,0x3593a6ece8892c44a10007b83d01e20e806b03041740b805b02a0130094048821c042018,44,0x1c0458a43a613792f4412f49040ae90b6c135c98286300a4c2cf042b884a106c2b08a3909642d76612cc22183c16c260b4c158e3e1c9e39dc74296580f6047ac38717fd1d2814acc170a4909f060a42cf12c3⟩,
⟨2794,0x49616007e03e41ee0f107403941b40d906082e816e0a804f826012208704001840bc05802b80e8042018,30,0x9bf94542ff049a865789ec2f485e88bd085b212d41c4057683b415d44ca02eb865b19ea34102cf12c316c2544ca61046223d6374038714a7⟩,
⟨2754,0x6b244960da054026012208703081600ae005,59,0x2e6054b84cf0b6c135c3180aea1b803b300348cf61c04588476894a4294e2b0829584f8164c5c24ba1984b3088167871f0e4f0f6006449731232159444889618e94297e600c573070e0dfc1b44c148d0523d62d84b200e771d0a5960a6115d42b843410a898031022c399067f183c⟩,
⟨1745,0x359224b06d02a013009103081600ae005,19,0x3b7c5610ae60dfc1c383689122258660a46828b612a26530808b11eb1cc833f8c1e0031⟩,
⟨2754,0x19ba12584001b40c105c02c0122004,13,0x11c715d6535cbb717a130443b7c7788018002e44889618b61⟩,
⟨2762,0x1ac912583e41e20e106d0358182091,10,0x9a711d32bce590073b8e852cb060f0aea15c2⟩,
⟨1745,0x6b244960da05402440b0057,30,0x871934b15a246fc91412b00da236b85650ac223d6448896198291a0a590073b8e852cb02d84a898e6419fc60f0a6100312ba857086820116⟩,
⟨2762,0x1ac9d37674416c03a0148044014005,14,0x5987471bc00b4c05a07d412c85ab8c2598443078393c2140131⟩,
⟨2794,0x1a6ece8892c2200fd07c83c41d00dc06082dc14209803080c0030011,30,0x65780a6228e215c8ae1436148e18c02930af7264e0688a750b612a265308c15852b149213e02cf145e0a4e0060c110529304c60a489112c3⟩,
⟨2854,0xdd5e9033fa24b06082fc16e07d03081600ae030010007c022005,19,0x25a826d8b0606e81a58053038e1b80215c768943629242ab8b3d169b2e12612c6e80652⟩,
⟨177,0x36a1b23d2067f737424b08003f01f20f407403681820b7058026012006102c015c060029,40,0x12d402d00588dc01c04532876894a4294e52fcc0198072f465e8457b8b26260a13d007300a31d985a50b570b612984149c1f90018304414a416c86f706021678b43984b3088609889112c3⟩,
⟨2876,0xd91892c1fa0f907883a01b40d806a83041600a8,6,0x9da8e9f1d5a544ca6115d4⟩,
⟨177,0xd64892c1b40a804c01840b0057,52,0x15d2068857512e6167853a80588aca085000601f9182228bc2924294852709f00b6437b967a2d0e612cc2203010b3c44889619826305259005b095131cc833f8c1e14c2006260b4c158e3e1c9e39dc74296580f6034140c895d42b84341008b06d1⟩,
⟨177,0x6b244960da05402600b0057,30,0x29302d925fc4c8c387134e2bce36b8058968730966110180859e3052590073b8e852cb0399067f183c00621ec068281912ba857086820116⟩,
⟨177,0x359224b06d02a00b0057,50,0x3ea09230f843d708420fd215944b6096d8a690a120fcc93a001721c83b88bb8979b2ed6601895912282560162805895d42b843410180859e22444b0cc1496402a26399067f183c298400c408b182b1c7c393c73b8e852cb01ec06828191⟩,
⟨531,0x359224b05402600b0057,54,0x8f117f815985e9852397e12fbc5f8c38511d01b4447f84b207050e1c36b8109854e02441fc0294168730966110180859e2244590073b8e852cb02d84a8994c2022c1ec099c131425d24ba09618a6a28bc535401881911cc833f8c1e00171df402c4c148d05⟩,
⟨1745,0x1a6ece8899849610007883a01b60c105c0280122088,17,0x14222b105004ace8f771ef25150560920016c24bb09618f0f28bc535477d1829⟩,
⟨1797,0xd37674438010006082e016e0b0050026c08003a,6,0x523941e15da2ba4c16982b⟩,
⟨947,0xdebe9b44960f1068832012207f03e81d80c205802b8100074018,17,0x3b3180e2ee06208cea19241a786e00cf61ba05c242cf183208c432bc8fd91f9⟩,
⟨947,0x359224b05402440b0057,56,0x1b5c4ac41d989b91da23bf4a4a975f2ea0604cbd317a52f445e8438292a220fc3f48a42096a0da23b3057811bf1ea6612cc2211222c8039dc742965816c2544ca61011630584c5097612e925d04b0c77d0a6a30525178a6a80b1006234140c88e6419fc60f02c50213⟩,
⟨2794,0x6b274dd9d10e003f41f40f907883701820ba05b826c08003a,28,0x28605684a52145b221a5298a1517f830065fc0a1b0a4729246040c07980d15ee5438a7511222c8039dc74296583078544ca61145e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2877,0xd64ea744961c005402840b0057,65,0x143f18d231d01d88caf0440086810e807f280220b0a0f0af7164c18c00d20ecc15d459e8b4a184b3088590073b8e852cb02d84a8994c2022c60ac99c131425d84ba497412e5258651787320cfe30782924a6a842805702b281f903b32bf629a800b8efa016260a43d801911a0a0c042cf070e1b5c4a080188213⟩,
⟨2877,0x6b2753a24b05402840b0057,55,0x44286170caf0d2c1a786e00cf61d983b44a871495301c604cbd317a22f422cf4b84984b30884488b200e771d0a5960a89811625d84ba497412c328bc53547320cfe30782b281f903b32bf629a800b8efa016260a43d801911a0a0c042cf070e1b5c4a080188213⟩,
⟨2877,0x359224b05402840b0057,64,0xb46028c5930ecc15ee5390c0717a6246048d0c0118061e3052809510f5a17702cf40578dae25041c38b3d169430966110b200e771d0a59605b0951329840458c15982c26704c5097612e8258651780188e6419fc60f052494d5042610a056503f2076657ec53500171df402c4c1487b003223414180859e⟩,
⟨177,0x1ac912582a00b0057,70,0x8850c2e195e1a5834f0bb81b8033d8057841e1b5c4ac476894a11ff25254c01976830265e98bd197a11d981c145780b3d159410a01f903b30426005ca2f0a6a2bf63be897412e925d84c50a6a933801621ec0b3d170930966110180859e22444b0cc14964016c2544c7320cfe307853080188116305838f872781911a0a39dc7429658⟩,
⟨531,0x6b2449610007403681820b805802a4122087,7,0x5e9056f978d1f5a3ec49618b61⟩,
⟨531,0x359224b08003a01b40c105c02c0152091,11,0x471c56f8aeb2edc5e8476f8ef1042644889618b61⟩,
⟨947,0x359224b04c02440b0057,59,0x5884a2414152b3a3bf8ac4126e2214474c9ea92000da225904b500f80e045fdcbd217d12ebe5d40bc7978c2f1a5e38bc5978a1ea83ec400b85281df44bb098a14d52b9e084cb43984b3088341089112c330523414b200e771d0a5960a8994c2022c06449e500b10062399067f183c⟩,
⟨2877,0x3593a40cd1892c3800fd07002d80b005701d0080022005,72,0x68e312c2f7083914881a701108642030c0a8c2288851038a5c60b6897312df45a90b5316a3037a37803b004bd099e26e4768943c00fe215c40e038e06e80fe426d86520c0818c0557132715ee53a8767967a2d365aecb84984b308833d466783010b3c60a45b0951329840458c158e4f10264f2805880311cc833f8c1e0dae12c834140c8801a⟩,
⟨2877,0x6b244961c007002e816c0a104c01600ae005,53,0xb060d2c1a786e00ed12878215c1c70374155c136c3290af709e84c1405180e61d982cf452483c009f003e4b4a169b2e121678c13182916c2544ca61011630564f2805880311cc833f81d994840d0c259068281912d0e612cc22183c22444b0c6d7070e⟩,
⟨3306,0x334994908c026012008a02c00dc04000a,6,0x10882a10a520fc4c111824⟩,
⟨2877,0x1ac912583681740b605082600b0057,62,0xac8003b28b612909e28f68059c4070a4014002ff03c0081a18032f185fecbd317a42f445e8cbd08b3d01f240e000c0ee319d42590b43984b30880c042cf1122304c60a4b201513298438f872781911a0a39dc742965807665750ae1070e1b5c2b745b093ca0162399067f183c022c00c49618d04⟩,
⟨3311,0x69bb3a20fd07c83c41d00d506082dc15209b0438100074036,16,0x300c5288bc510ef26d44e509c00a47124a53a8891151329844f28aea1025⟩,
⟨3312,0x69bb3fa24b0e006d82000c105c02dc1600a604f821c074036,5,0x147912464c9c9940fd4⟩,
⟨3313,0x6b272ee24b07a02dc13c09404381840b005701d00d8032014,38,0xa3b9400240e5e3cbc593801e68291c167092504764c1431812ee2d0e612cc2212c3305259005b095132984045871f0e4f0322341473b8e852cb04f2805880311cc833f8c1e1823⟩,
⟨3421,0x1a6ece8e5dc4961c008e04001820b8058027c0fa06101d0080028005,9,0x85064820b02d213270cb616789619829⟩,
⟨3313,0x359397712587001aa0b704381840b005701d0080032005,31,0x48b067892ee1aba5a50c14951329844f28aea00da1d9833bc07c1687309602c40c88b610062590073b8e852cb004586828e6419fc4b0cc22183c⟩,
⟨3312,0x69bb3fa24b0e004001d00c105c02dc1600a904f821c074036,7,0x5e3480e1799271433c09939025⟩,
⟨3313,0x359224b0e003801aa0b7048021c0b005701d0080032005,47,0x2c1834b069e1b803b44a490925034a18c067804ee047608cc15083f219e23b30677970925860c042cf18291a0a590073b8e852cb02d84a8994c2022c60ac0c893ca016200c47320cfe1b5c03684b500f82d0e612cc22183c⟩,
⟨3421,0xd64e6e849610007c83a016e0b00548260120086,10,0x8510eda2f145d2477a0ee21de2596089112c3⟩,
⟨3638,0x24b0e004001d00c105c02dc1600a904f825810e036,9,0x178d2f3240704aa938a28f24c9c9941025⟩,
⟨2097,0x359224b0e003801aa0ba05b828412008702c015c032005,63,0x20c4a5194001d985e288778dc027284e0054d14011da250d8a49092522b84b289828a661c6c13bc27704f204660a841e305b90b9616c02e2883c19e203e006d16872e86612cc2203010b3c448896198291a0a590073b8e852cb02d84a8994c203224f280188e6419fc60f0aea01160e1c36b881280b1⟩,
⟨2854,0x6eaf4dda40ce8892c3800f907883a01aa0c105b82a413008703081600ae0360100060022005,32,0x9de2a5c1ba085f0742215c7688b26286c524855709250ca44c1431805261d9833c0677969b2e86612c5b09513298460ac9e504f830521678961852b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨3311,0x6eaf37424b0e004001820b8058027c1300610100060022005,10,0x3f031901bc13d099385d70cb616789619826⟩,
⟨2097,0xd64892c3800e006a82e816e0a104c01600ae005,45,0x38e10ae0dd0a1b0aae15ee136c32913050c6014986778b2614920f0029584f810625a6cc2598440b3c4b0c5b094c2305606443870dae1aba0ecc9e500b12a2600c4b200e771d0a59607320cfe30780458c148d05⟩,
⟨2097,0xd64892c1b40ba05082600b0057,29,0x102e2f4c5e90bd18831002e357459e98291a0a590073b8e852cb0544ca6103b32b842b745b093ca0162399067f183c022c00c49618d04⟩,
⟨2097,0x6b244960da05082600b0057,22,0xbc117a5234e2b7c2ed130410622b74682059e25862d84a8994c2022c4f2805880311cc833f8c1e03b3⟩,
⟨2854,0xd64e9bb3a223007c83c41b80da06082e81520a004d8250120040,42,0x8a8113b2588564099297732ea05db0a2d918328aa5e90bd117a1278a5004574939727004e287a90f5c20383cd076f978c15cc4488b20183c2a265308c16982b1c7c393c73b8e852cb04f28bfd1806⟩,
⟨2097,0x359224b06d02600b0057,47,0x259007c102e002e5e90bd18ef50a4e2b7ca0e943b164c1bdc6d712322bce4b988768e3710625708b43984b3088341089112c330523ab4b200e771d0a59605b095132984045872781911a0a4f2805880311cc833f8c1e03b3⟩,
⟨2854,0x3757a40cfe830417e0b703e81d80bc04f,9,0x86b152e215c768943629242ab8ba1984b⟩,
⟨2854,0xd64e9bb3a39a20e003e81f20f106e03041740a904e026c12c09004381d80bc05d02000e806c01d,31,0x5e34bcc901c12aa4e28a3c8af7164c31d8606061103483b30575169430966110b200e771d0a5960c1e1513298460ac9e50017149225a88128964⟩,
⟨947,0x1ac912582600b0057,56,0x205c5e98bd217a3164c0c8803f06300b46134827784ee09e408cc51689640542026007c00de07e4005c383052814d457ec77d12e825d84c50a6a933810620eccb2c16872d28612cc2212c306021678c1318291a0a2d84a8994c2022c06449e500b10062399067f183c⟩,
⟨2097,0x6d4359210007c83a01b40d605802a4136099,3,0x575067715c2⟩,
⟨2854,0x34dda3f10e870032018c08003041700b004c824410e040,3,0x2ba47c511bf⟩,
⟨2877,0xb003800fa06102f01600a0020,3,0x352034e069e⟩,
⟨3310,0x359224b05d02840b0057,69,0xc2e177044282288455195e2cf432905a3013e36b8941070e2d285c24c25859e224460b000b978f25165fdcbc618042ff63b30a87180e25d04bb0c2203f2164c5e90bc6975f2f1c5d40bc5978a20123be8c16982b29842d84afd883107664f280588e3e1c9e0644a8980312c8039dc74296581cc833f8c1e011625863410c148d05⟩,
⟨3310,0x1ac912582e80b0057,58,0xa40143c2c525004a00140e2b205154a0f14ed15d82b305768ae90e0a33b88910b61298460b4c158a6a2f1e5fecbc517eb2f485e34bfb978c2a1c6038bc590091df460a497412ec10620ecc9e500b11c7c393c0c88d052a2600c4b200e771d0a59607320cfe3078045868212c3⟩,
⟨49,0xd64892c0b0057,22,0xa6a8cee10620ecc9e500b11c7c393c0c895130062590008b0e771d0a596068212c31cc833f8c1e0d05⟩,
⟨177,0xd64e9bb3a20c005401f40f2057,10,0x40409f7145e1ec057f8e4f2e5e612cc22183c⟩,
⟨278,0x3320da06802e81600a004d8264122087,5,0x4151ea65d98baf1769⟩,
⟨401,0x3593a6ece8092c1f80c005402400f203a,10,0x33e843f08342af81f9184430785360c119825⟩,
⟨947,0xd64892c2020c005802a00f2057,65,0xfab287e44008aa131e2634415c6cf979c26225d6c2fb906d0c083f587bd14c10c643c58840108c2fc65f7478f01161f163d4c0c88ee324504a14c1115c20a56608cafe94d8304a02c468211222586341469305722b66172476616152e86612c2cf0ed719e43b44b0b0e6419fc36b86880cf5308860f067a0031⟩,
⟨3310,0x1ac9d37092c1f80f807883841a00c005802a413007f03b0164030016,34,0x25d09850eca25907d50faf2f183c2829083c107e411385178aff1dc66094c11052b0a5014a469296bb3096611089112c3304c60a473998431d0a4fe8b2c183c⟩,
⟨3311,0xd64e9b84960fc07883841b40d806002e815209904a01e4074018,22,0x2d20406081a19f421c18250778608c93a98222edc2c007718edf1df63ef0c22183c0b3c44889619829⟩,
⟨3312,0xd37092c2800e806c03001760a904c81fc0fa048,13,0x9361eb221d45800ef511ce536096d94d9283a50ec9619829⟩,
⟨3311,0xd64e9b84960fc07883841b40d806b03001740a904c81e4074018,3,0x48a067795c2⟩,
⟨947,0x6b2449610107c0300160057,53,0x43811260fd06c817e22f1c3cd071f0f5915fe393c77d15fd19de33c09450cee27f40ecc2e48ed11d985858ad996151dae39dcb64174330966110682059e2586399067f18291a0a349867a0cf209da2f642b90dae1a2039ccc21983c2cb03a140188cf5⟩,
⟨232,0xd64892c1f00c005802a0130057,50,0x20a97602fbc5f8c58d02ce23fc09c8074013101ce20204620a2f0f602bfc72780181dc66094ae118220a5614a029484f81a4a5ab8c2598441a08167889112c31cc833f8c1318291a0a34982b90dae1a2039ccc21983c2cb03a140188cf5⟩,
⟨2842,0x1ac9ce8092c2000f106d03601ac0ba0580264122060,19,0x17dc98886041b4018c8bf18f1e022c3e2c8ff0f53250a36b877198223046609489112c3⟩,
⟨913,0xdd5e9bb3a024b08003f41e20e106c03541a20c005402640f20600240104060011,35,0x19b85a5860c1da2178c1c88390015831d06170bb81b466078ace90ea011c1048ad0155b2b1e32bcb3d16c8309629b094280183044608cc12912225865740517841a⟩,
⟨3310,0xd6484001fa0f106c03541a00a004c822810e060,8,0x2ae043a8bef0d6b1b405960ae80dae⟩,
⟨2842,0x1ac9d37674049610007883681b00d606002e81600a804c81e40c0048,19,0xe444610abe19dc06441f90b1a1dc66088c11928514d86094c22183c22444b0c6d715c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3311,0x1a6ece8892c2500e106d02e81500a104c81a0070018,11,0x5c76f80b52edc14241fa127522444b0cc1487b0⟩,
⟨3313,0x1a6ece8e5dc49610007e83c41c20d806b035419c0cc06402e81700a60500264110087,21,0xf1d2a764bb8a00962911105094a90176730245ec4bd60fbe21c83fe889112c3305248a0ae815d5⟩,
⟨2007,0x1ac9d37674449610007e83c41b00d606a82e8140099048021c0f206002080c0052016,36,0x16963b443eb8da8097e2590a42128d19e20b383b283f204e404f805b16ae30966110c1e0a2f101004c400b958f2ab65674ad00d6c1c7c393c73b8e852cb044889618dae⟩,
⟨3313,0xd64e9bb3a224b08003f41e20da06c03581740b0050026410e0790300104052016,10,0x1f90a6b08521f143eb8d6a22444b0cc1495c2⟩,
⟨2842,0x1ac912583e01b40c005d02c0150057,53,0x14c120f2538476d95202ab647f8ac78da024226034bef17a72ecc5d247788cf119de5754ae80ecc101028bc05887b015fe393c58d16ae309661109618e6419fc341469304ed17b215c86d70d101ce6610cc1e16581d0a00c467a83b32450570868200e8⟩,
⟨232,0xd64892c1f00da06002c0150057,42,0x6b503f407e402d87660808002e02c47278b000f563bd447394d729b05364a0e943b16345708b57184b3088341089112c31cc833f8c148d0517b236b86880e73308660f0b2c0e85006233d41d980e8⟩,
⟨232,0x6b244960f806002c0150057,25,0x3f2016c1f7c40408c4002e1ec057f8e4f14d457ec77d15fd01d05ab8c2598443052341473998433078596074283b3⟩,
⟨2015,0x359224b08003fc1fa0da06803001740b0054828413009004381a80c0057,29,0x888245846986c517f62f026040bf0945828ae33f073b8e853052341469300312baa3d98ae10d0427f436b87320cfe307844889619658⟩,
⟨2015,0x1ac912583e01b40c00580284130057,76,0x2f184608851118628860b38969148410ae1dcc11003982b120e4c1a803b118e856745dc008e2b40556c65787df2cf42f644098a49003060acc160e4f1ecc1138ae10d0427f4399067f0ed1169613dc21c03f209f01b4c6810ee3304414a4c131122076603a06928dae1a2033d4c148a2f25861678b64184b15fe609429585720062341473998432cb03a14c22183c⟩,
⟨2015,0xd64892c1f00da06002c0130057,74,0xbf18da3230c4ca499c948410ae1dcc1cc158907260ec463a159d17700238ad0155b195e35dc3ef8ed1169613dc7b315d0087011381f906d3145e340857f982c30560060771982530442924295852909f03494b3d16c8309661102cf112225866098c148d051a4c2f642b90dae1a2039ccc218e85006233d41d9881327f403a0b2c0e6419fc60f0ae10d04⟩,
⟨2842,0x33a024b07903a01c20da06c02c0152099,8,0x304443a0c11928529b0609489112c3⟩,
⟨3311,0x6b274dd9d112584001e20da06c03581740a904c8180082018,32,0xb481018206822b08700b381de0caf211629ac93a8d8330445db8bef17661dc63b7c7788fbc2cf4612cc22183c0b3c448896198291b5c4a2891415c2⟩,
⟨1682,0x6b244960f806d0300160057,37,0x6920e1c60387f8178b20123bd4a0e943b19de38f857f8e4f16341f7cae118441cee3410c148d051a4c15c86d70d101ce6610c742803119ea0ecc9fd00e82cb0399067f183c⟩,
⟨232,0x359224b07c0300160057,73,0x14f2286e215cb140ed107264ba85a5808e0cfa224ca420c74177010e0ad915a02ab632bc1fa070e1b523644bf1180e30265e38bc5978a1e6838f89450a491eb2005c57f8e4f305860ac2940a6a1df44ba097492ec2bfa535434913fa01d00ecc73b967a2d90612cc2212c31cc833f8c148d051a4c2f642b90dae1a2039ccc21983c2cb03a140188cf5⟩,
⟨947,0xd64892c1f00da06002a0130057,31,0x340c50400e7101028bc3d80aff1c9e0060c1298220a5614a489112c31cc833f8c1318291a0a15c86d70d101ce6610cc1e16581d0a00c467a80e8⟩,
⟨401,0xd64e7404960fc07c0300150057,26,0x4fb88080fbc2c0072407a623de47908f001911d985cbcc2598441cc833f873998433078596074280e8149229b068294d8⟩,
⟨401,0xd64e7404960f806d0300150057,34,0x1c883f2157c340c677161503223b8cc111823250a6094c2211222586399067f0d051a4c2f646d70d101ce6610cc1e16581d0a00c467a890601d0570868203b3⟩,
⟨913,0xd64892c0f206a01c00c0052008,8,0x1bc00a0c14396ae30966110c1e0808⟩,
⟨177,0x6b244960f806d0300150057,43,0x1f5c77194d707e80fc41f902b80722340c5040ecc101028bc05887b015fe393c0c883b32b84611068211222586399067f1824304c60a46828d2609da36b86880e73308660f0b2c0e85006233d448300e8⟩,
⟨177,0x359224b07c0300150057,43,0x5f8c8700da307e80fc850400b6101028bc00b87b015fe393c29415fb1df44ba097495fd29aa02c4b57184b308844889618e6419fc60a46828d260ae436b86880e73308660f0b2c0e85006233d448300e8⟩,
⟨401,0xd64eb1f3a024b07c03c41c20d806b02a410e011,12,0x1f7848a0ae100cf2bfa5360b43984b308860f09618017⟩,
⟨177,0x1ac912583e0180057,70,0x6bf8d692b6452109c10ed12f685f64796920b1696603cc0698120cce4b70aea95d02c2a24d833e8f5924504a2836a95c21a4a4b742ed130425b0535496d12db27920644c1b18321dea60789e013be279a0fdc8ef0af327f402c448300e81b5c344073996581d0a610cb64184b308833d4682059e2586399067f183c305234146930031⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨232,0x1ac9ce8092c1f20b004c015c082038,49,0x5f706444c446a90a7f1adc3b309178d971ade01708e811fe008e01c837096941a4c590073b8e852cb05750ae115fd1a083b8c06d16141cc833f80398dae0aea14ac67a803100306088c11982522444b0c180859e2d0e612cc22183c⟩,
⟨115,0xd64e7404960c005802a0130057,91,0x5b04ba4062115623adc53a0a751242216c25c04bd0e98041c6f0018900f831241ad85ac0b5630b82fb9591262254d06a909681adc3b30a43922f27120b500988bb81b2e35bc3d88e3e23a047f8c168e5015f62b3c58000e800e658506d700da0ab8159c2ba852b2d0e5ab8b5d973c3096611067a83010b3c34146930cf409da00c475696401cee3a14b2c0e6419fc60f0a6c0a6c2ba85708afe8d0401623b8c00c18223046609489112c3⟩,
⟨401,0xce8099849610107c83c81e20d806a82c0132091,18,0x90014ca022c60247ff0f2823823d4ca6c15fd1dc66088c11982522444b0cb27964e⟩,
⟨947,0x6b274dd9d012584041f20f106c03541800b005402640c2041,29,0x5e30c98028c44503f2118406444b5068414fe1b30b2c16942d90612c53600183044608cc12912225863b5c768964f1d985938c22183c⟩,
⟨278,0x1ac9d36e8fb3a024b08083e4160099048815c090040,49,0x86310b431d07d591fb2b722ee04f481162ecc3ee84f7948412d43ff878c8f1a032214347a997433096341469300312c8039dc742965829b05750ae115fd1a083b8cc111823304a4488961858a25243b5c768964f1cc833f8c22183c⟩,
⟨278,0xd64e74049610106002c0150057,53,0x82601661d246f002d301681f504b50b0608aa10483e486fd07e4045809887b1305a394057d8b0007663b30768964e2c9e59e8b57184b30880c042cf0d0529b0570800c1822304660948910bcd1b5c49d803980b11a4c57f47320cfe30784b0c6820031⟩,
⟨401,0xd64e74049619807c8358132050018008003c011,20,0x59c42101108fd100fc18c82f1967a30966110c1e15fd1dc60060c111823304a44889619292⟩,
⟨947,0x6b273a024b0fe04001fa0f907883581600a804c8184082030,58,0xa3810222050482c8810ed12c424dfca150b3a262a4b28965930611144b101cd065b03220238657910d2cf45b20c2598440b3c536000c12921f823b8cc11122807e4608cc1286fd0cbc448896198013004600cbb59771300c5fe0c0212b22c8039dc742965830785750ae115fd⟩,
⟨947,0x6b274dd9d012587f02000f907883581800b005402640c2041,51,0x409c4ac14a71fa4215c3bb07b11da21f7431c864c0bc619d044508741128028c59c8ecc07665a50b64184b3088292400c0fc11dc6608891406fd087e0fc832f11222586608cc1294d814d85e6cc0312b22c8039dc742965830785750ae115fd⟩,
⟨115,0x6b273a024b06002c0150057,58,0xa04143f284431d06170bb828aa5150238045708aa32bc2090afb16000eccbfc17b5087e601037e83f21d3e4ac832f0116179a36b893b129200e63b8caea18222b84608cafe8a6c29b06094b3d184b3088341089112c31a0a34980188ead2c8002c473b8e852cb0399067f183c⟩,
⟨278,0x3593a6ece8892c2020f90788300150098,14,0x22f8a7f0d903b306d7164e2c283b5cb64184b308860f0c148aff⟩,
⟨947,0xd64892c1800b005402600c2057,60,0x4e23808167144f140c48044b21484290e53044490ecc1da204c41e58b391674006077184f730442310aea05290a4e13e0ae106c80aea1fc0b4396ae2d90612cc220cf51a08167889112c3304c60a469300312c8038f87278e771d0a59603ee87b015fe045803980b11a0a399067f183c⟩,
⟨1271,0x66e849611807082841300380148058020005,6,0x152003d07821c38180859e⟩,
⟨1630,0x6f5f4dd9d106002a013809b04c01700ae03c01b8080036005,18,0x41480850cda0c88462050009f00b50b4396942d900c043ee87b015fe0378c131829⟩,
⟨1682,0x69bb3a213605b02a00ec0410188084036016,7,0x13002e186b111881f743d80964⟩,
⟨1271,0x6b244960da06002e81600a804c024410e057,54,0xbef0da12ed84ce46c588780d241b6432f13111aa429fc4b20d6e1d98521c91791d01b2e35bc27b91fe08c45a1cb5d984b3088167896198291a4c33d027680312c8039dc74296580fba1ec057f811600e634147320cfe307836b81d995d42b8434100588017⟩,
⟨1271,0x359224b06d03001740b0054026010e057,50,0x2d00374006e5a341cf87542de85be040e051101662df83f30de004e209c809d83f2118814a427c003d00ca1b4c27b8131002e5a1cb4d96ae30966110c1e0cf50b3c4b0cc13182919e413b40188ead0162393c3ee87b015fe01cc68283b3⟩,
⟨1281,0x6b274dd9d112584001f20f106d03601ac0a804c02180c0041,29,0x6159425902948a6b293a0fc4c1105011dc43b8cb4396ae30966110180859e22444b0cc1218263052590073b8e852cb060f072787b0⟩,
⟨947,0xd64892c1b40c005802a0130057,28,0x5a8037836f0527260813dc00b85012d0e612cc220d0406021678c1318291a4c00c457f87b0022c01cc0588d051cc833f8c1e03b3⟩,
⟨337,0x6b244960c005802a0130057,13,0x1702a23be81d9968730966110c1e182915fe1ec00398d05⟩,
⟨947,0x6b274dd9d112584041f20f106d03541800b0054021c0c205e,15,0x29fc4f98ecc0cb4289cb27164f1dae5b20c25984430781f743d80aff⟩,
⟨1271,0x3593a6e0fe04001f20e806d03541800a804d82641220870308104070030,24,0x29cc4df49bf8ecc24162ce496e92d825b450741ee06a108c45b20c25984430784a487e09228300c600895915d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1626,0x6f5f4dd9d1cbb892c3e010007f83f41e20e806883301800b605802040ec038018008002c005,19,0x396403d80850b48516c41486442b7419b4ac484c712c85210b5d96c80b3c4b0cc148aff⟩,
⟨1626,0x3593a6ece8892c2000fd07c83c41c00da06b03001740b004c824010e07601800a402c010,49,0xf5f2b4238088d782711eb40b3884214a71fa419688858ed116740f701f916ae2d90612cc220e3e1c9e1f7457f92921b5c04c400b98030e1c3f04914176b300c5f2888697f83008600495915d42b84590073b8e852cb060f089112c3⟩,
⟨1626,0x1ac9d37674449610007e83e41e20e006d03581800ba058026412008703b00c0052016,36,0x103801fc1cf8221011c02c815c065a195e4434b3d16ae22444b0c00b98012ff0601095915d40b7a1f7457f870e1f82590073b8e852cb048a0ae1059e2d90612cc22183c⟩,
⟨1630,0xdd583f018006102080e0060020,3,0x2ce433a0ecc⟩,
⟨947,0x1ac9d3767444960f907883681b00d606002c015009904381d80bc016,33,0x11a90bb44c1032d065e09ee5e0c284870e300c3f0474f92b2076661102cf0ead2c8039dc742965830781f743d80aff0b144a48aea12282b8436b893b12c3⟩,
⟨947,0xd64e9bb3a224b07c83c41b40d806b03001600a804c81d80bc016,26,0x58c08c40d9629ac959182230023b8c77883b31b5c575093b15c23088448896198292c8039dc742965830781f743d80aff⟩,
⟨1626,0x6b244960c005802a00c2057,31,0x19e41e58b1805c01708b64184b3088167896187dd0f6057ec4620a6a0766054405884ed19e433d069300311cc833f8c1e0d0430522bfc6828073⟩,
⟨1657,0x1f20f107403841b60d804d8264122060,6,0x8758d9023fc47008911614⟩,
⟨115,0x359224b06002c0150057,63,0x2a865796f31b521444bf107e6300a3780a508271016c2b2815c03f20daa19e4b0a0dae0cb404c4462001714d457ec77d12e825d24c5099c03b30b1405443ee8e3e0f602bfc72780732cf45ab8c2598441a084b0c180859e305234146930cf419e413b40188ead2c8002c473b8e852cb0399067f183c⟩,
⟨337,0x690334411807882c413005701c0080014005,5,0x7a600e40b5006d052b⟩,
⟨337,0x34dd9d012584601e20c005882a0130057,18,0x58011ef0a8c1c240a8855c0a560c042cf0a4929b029b000c18223046609489112c3⟩,
⟨947,0x37579d012584041f20f10308104060011,18,0x2f180a30c983b30768888a2c9c593c76b96942d90612c00c18223046609489112c3⟩,
⟨1626,0x6b274db9a211088743f81f00e404001fa0f407883a01b00d506802e81620990450184090041,16,0x23617dc6170888177011c0887969430966110c1e0ee300306088c119228⟩,
⟨401,0x1ac9ce8092c3f810007e83e41e20d606882c4132020,29,0x12c40cb64b2c0c89465195e24181f614d81f823b8cc111823304a448896192282ed65dc4c0312b22c8039dc742965830785750ae115fd⟩,
⟨1682,0x35939d012583e41e20d606002c415009902c8120082038,42,0x64c04120cec607832d01910cbc59e8b64184b083e3a7c9490ead30026008bda97f830084ac81d98dae24ec34981f60ee33044608cc1294d822444b0c48318442c8039dc742965830785750ae115fd⟩,
⟨401,0x3593a6dce8092c1fa0f907883601ac0b104c8184090041,31,0x19680c8841f1d3e4a48756980130045ed4bfc180425640ecc1f60ee33044608cc1294d822444b0c48318442c8039dc742965830785750ae115fd⟩,
⟨401,0x3593a6ece8092c1f20f106b03001620a804c8164090041,52,0x1da2529c32609580bc6225044500a316723b300c88f5c21083f483bb07b212e81f74349179b2ed660187e092b207665a50b64184b3088590073b8e852cb060f048315d400304a4891403ec1dc66088c11982529b057088910dae24ec3498afe92c3⟩,
⟨1626,0x3593a3ece8092c2020f907881840bc05101800a402c011,31,0x2cc4130de0071c02d03ea03740c8a25a82f18b0601463b30768964e2c9e5a50b4d96ae30966110c1e00183044608cc1291222586107c7280455⟩,
⟨337,0x35939d01258300150057,80,0x233631aca04152a28485630ad38b9f2c4254bc90912ca03483b308878c74185c2ee023817f82f6a5f0cc02180230023f0474f92b20cb4115c22a8caf0f621048c168afb160006445e6841f08c436b81f6122824ec4a480a880181dc65750c1115c2304657f4a6c18252cf45a1cb4a184b3088341089112c31a0a349867904ed00623ab4b2000b11cee3a14b2c0e6419fc60f04830073⟩,
⟨401,0x3593a6ece8892c2000f907882c413006102d0164082029,19,0x50048f211e007961410294852709f015d4b64184b308860f02cf12c3304c60a448307dd⟩,
⟨1004,0x34dd9d107882e8162091,3,0x50048f211e0⟩,
⟨1626,0x6f5f4dd9d1060026012007803281800bc05a02c80c005202000d8058010005,28,0xb400dd001b968d073e1d50b7a16f81038144405983f20a5200f42de96872d365b2009d982630521f985bf02720fba2bfc09896ae⟩,
⟨1626,0xd64e9bb3a224b060026012007803001780b405901800a402c005,16,0xda619686f0027100ca5ab8c25984430781678c1318291c9e1f7457f8131⟩,
⟨1626,0x6b244960c005402600ae005,33,0x23f0548037836f052726080fb032d168730966110180859e304c60a467904ed1d5a24183ee8191022c1ec057f815100e602c40188d051cc833f8c1e0cf5⟩,
⟨278,0x359224b06002a0130057,20,0xa023be800b865a0322045867a8d041cc833f8c1e18291a4c00c4058807315fe1ec00a88d05⟩,
⟨401,0x6eaf4dd9d112584041f20f106002c40c2038,10,0x1f606c3144e2c6076b96c8309660a44830aff⟩,
⟨1136,0x1ac9d36e6932ee22110e87f03e01c808003f41e80f107403601aa0d005d02c413208a0438184090041,13,0x11b0bea30b84440bb8221e11c0b4a184b308860f09140017⟩,
⟨1136,0x1ac9d3767444960f907883541800ba058826412006102c8120070010,56,0x10522590042866d291e0c8806d860c25a44b4c2fa92ee25965198a3284701da2344c59d03dc07e45a50b64184b304c60a4c160e9f1d5a6004c0117b52ff0601000b8ee20cbc1c388721806296e5750b200e771d0a59600c89122258634989141292120c2bfcc22183c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1136,0x1ac9d3767444960f907883681ac0c005d02c41320900308164090029,62,0x617110f0152519840e139d177002cca5216291eb43d786f00e0221081d941388fd201640ae056504702d5c0c04c160e3e1c9e3a7c75698012ed65fe0c020131002e3b882de859e2d90612c32f070e21c86018a5b95d42c8039dc7429658032244889618d262450570894909060fba2bfcc22183c⟩,
⟨1136,0x6b274dd9d112583e41e20da06b03001620a804c81840b2048,28,0x23565074a1d847009ee3b88bca9806296e3a7caea15c222444b0c6930ead2c8039dc7429658120c4a480c887dd0f602bfcc22183c⟩,
⟨401,0x359224b06002a00c2057,30,0x17003cb07d8170853515fb29aa11c00c88bcd2d90612cc220d040b3c4b0c7320cfe307860a401880b1120c01cc3ee87b015fe05446828116⟩,
⟨115,0x1ac91258300150057,59,0x2381cf8caf103836a405997e21bc0601413894a101640ae056501310daa0fc800b867914d457ec77d12e825d24c5099c12762c2836b80c881160fba38f83d80aff1c9e054448300732cf45ab8c2598441a084b0c180859e3052341469300312c8002c473b8e852cb0399067f183c⟩,
⟨178,0xd64e7404960c005801840ae041,51,0x1a1040a8a7f1fa410c82178ecc1da242101d9964e2c9e3b5cbb512902f1c0fd479990e81eb214ac36605752d90612cc220cf51a08349801896401cee3a14b2c0e6419fc60f09ed8073016257f452494d81a0a29b077198223046609489112c3⟩,
⟨178,0x6b273a024b06002c00ae041,19,0x156429580e8163436b80590d26006259000588e771d0a59607320cfe307801ccc1295fd⟩,
⟨232,0x6b273a024b06002c00c2057,68,0x281046009c01637240e4c68a4014701fac3f487bd12c925f252d884201a430085da8bfd979c1d985e34bc7178b2f145938b27850d201220c491410e81eb214ac2ba96943096611067a8d26006259007320cfe30784f6c03994d82ba85708afe8d0401623b8c00c18223046609489112c31c7c394058000b21a0a39dc7429658⟩,
⟨178,0x35939d01258300160057,43,0x15544b400720e1240e82958517295e2c68b0a0dae01d038f87280b00016400607719822304657f4c1296873096611068203010b3c44889618d051a4c00c4b200e771d0a59607320cfe30784f6c03980b1⟩,
⟨232,0x37afa6ece8830013609804001fc0fa06101c0080036018,16,0xc60193056186880cc45a50b64052b0030608829498263052448853f8aff⟩,
⟨232,0x1ac912584041800b004c02440c2057,77,0x4f40c98046c5460c2e1cbc54bca29137114f04e08a519200177052d8a650fba2fee6010c03978f2f185e34bc5978a1f545a50ba18d262c8039dc742965827b660b05e6852700305750ae105281a0825a881289640d0829fcb6400731dc660882949826224428dc0740ecc2c9c3b44b2780b11cc833f876b86c815fe60a42ba8cf5006202c868292c30b3c612cc22183c⟩,
⟨232,0xd64892c2020c005802600c2057,36,0xc9813d033e00a308700fc80740ecc1da25938b278ed72d285b20c2598441cc833f8c1e00b10d902bfc05904f80b3c0060c110529304c60a4682857519ea00c489112c3⟩,
⟨232,0x6b244960c005802600c2057,58,0x217850407e42cec41989741ea83da0bfc138012c83cccc02180121de40ec81c14b127ae4fb40740ee3305c5708c110a490a5014a429384f82d90612cc220d040b3c4488961982630523498b200e6419fc60f09ed807301622bfc71f0e4f0164341473b8e852cb015d467a8031⟩,
⟨278,0xda86b241d00da06c02e81600a904d8264122087,7,0x46e4bb60ff02f144024c1e1658⟩,
⟨278,0x36a1ac9d37092c1d00da06c02e81600a904c8250122018,6,0x1de83bc022c11889619829⟩,
⟨337,0x6b241f20f106d03581740b70548264114087,7,0x414c84210251fa43d64b2c13db⟩,
⟨278,0xd64e9bb3a224b07f03f01f20f106d03601ac0c005d02c01520990400184074018,43,0x8ac22e02ce0870532885103f130446024bc50ee21dc63b7c778815112c825a834206f9022c48a0ae1167a2d90612c2cf112225866090c1318292c8038f87278e771d0a59607688a7f1d986110c1e0aff⟩,
⟨278,0x6b2449610106002c00c2057,81,0x15981dfc5148a51920012ac46a491714131cbc420083c1319151840947e917f72f045da8baf97502f385e58557096412d45e30bc7178b2f1424d834210091eb2170877d12ec26284ce008b0a7f19e017247660ed12c9c593c76b96c82e86612cc220d040b3c448896198291a4c33d067916401cc833f8c1e13db00e602c457f8e3e1c9e02c86828e771d0a59606e80bcd0aea33d401880e8⟩,
⟨232,0x359224b06002c00c2057,42,0x3420ed112c84fc89ea980414fe2ce4bc7978d1d98402435105c21df420c408b00e81ba05b20c2598441a08167896198291a4c00c4b2000b11cc833f8c1e007315fe38f872780b21a0a39dc7429658⟩,
⟨278,0x6b244960da06002c0130057,55,0x563c7b38f680a4e08fc4ba02ce2fd65ea025209641e6652f83699033300a6010c01180121de40e877115d40a2e52c49eb93ed2b845a1cc2598441a08448896198291a4c00c4b2013db00e62bfc71f0e4f0164341473b8e852cb058506d700e81cc833f8c1e00b1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨278,0x359224b06002c0130057,42,0x6d491fe2fc00fc885382a1059c00f42ac80170dc014a0afd8efa25d04ba408b16873096611096183010b3c60a469304ed0062590073b8e852cb001cc57f80b21a0a58506d700e81cc833f8c1e00b1⟩,
⟨178,0x1ac91258300160057,36,0x2b6452106d493d52fc05e3c85390091eb23be897412e925d820c408b16141b5c03a071f0e4f0164341096198291a0a34980189640016239dc74296581cc833f8c1e0073⟩,
⟨232,0x19a208c02601200570208080014005,3,0x1564039052b⟩,
⟨232,0x1a6e12584601e20b105482600ae016,18,0x150803d0ab2149c9e4982501d01b4c180859e15e647781fb80171dea4f00c1493be⟩,
⟨278,0x3593a6ece8092c1f20f106c035815c0ac0548264082030,17,0x87912be4fb40a894042bfa5360c2211222586590073b8e852cb060f077a9829⟩,
⟨115,0xd64892c180057,61,0x14f42c6c58e443c162129bc604c9c111a93002482cbc18fc11d3e4f5c9f692282ba821e4ae1093625ba176898212d829aa4b6896d93c9022c3d640740ef527804ef88ef0af3120c02c89ed80732c803ab40588e771d0a5960b43984b308834102cf12c31cc833f8c1e18291a0a34982768031⟩,
⟨177,0x35939d012582c0130057,24,0x15dc5750b2013591d4c36b82b905752b8414acafe98251cee3a14b2c0cf51a08399067f183c1a4c00c45b08073⟩,
⟨178,0x49610007e83c41c20d806a83401900c105d02c0140060,13,0x15072a406038bd493492fbe5f8055c0d9a2baa57409618b61⟩,
⟨232,0xd64e9033fa21d08003fc1b40d806b03401820ba058028013609104381a00c004001c00c4052005,16,0xea4215c024943c059c2bb420a97a62ec05f8c6c7976c2d5c612cc22183c⟩,
⟨278,0x6b2737424b10e04001fe0d806b03401820b005002600c0018,9,0x52626224cac6d00aed2fbc5e845b08dae⟩,
⟨232,0x6b244960f805802600ae029,61,0x4152ec00b38bf183911b1e03a0bb601161da23aac5150ecc016414748ff050d01ce006077195c2304429245040dae0a5014a427c08080fbc34402b68d251ce659607429843308833d46678d040b3c44889618e6419fc60f0c1318291a4c33d00188b6100e660ac7278d05306c60c8c1600b1⟩,
⟨229,0x6b244960da05802a0130057,69,0x3a310ae0dd054b8ed1286c2ab80728af709e82b2852493050c380f0027c00e60aea36b896b070e15a2005c5758adf1dc45e98bb89803300c3b30a5b8b3c2ba85708b4a169b2e86612cc220cf51a080c042cf112225866098c148d2619e833c8276803116c260acb200e771d0a5960a898e6419fc60f0a6100e80f6002c46828073⟩,
⟨229,0x359224b05802a0130057,30,0x3870ab7024436b800b87f01df4535499c00e52c8003a03d80e771d0a5960b43984b30884b0c7320cfe307860a46828d2600622d8403980b1⟩,
⟨232,0x359224b07c02c0130057,72,0x24245fd85c1945500485644ac7944100fe00ecb109401106612909c113800e6e48b49c882ce07e4407079a103304260060771982e15bc543cae11822149236b8294052909f034402b68d251ce6610cc25984419ea333c682059e22444b0cc1318291a4c00c45b08e3e1c9e341473b8e85306c60c8c1600b127f459607320cfe30784f680728073⟩,
⟨59,0x359224b06d02c0130057,54,0xac8145b007651042ba8f682c4250041670dae2ff012909c11380002e2b7c79a103315ba6010c0090ef1dc45e98a5882131c6e4f5c9f68cf51a08167889112c31a4c00c45b08e3e1c9e02c46828e771d0a4fe8b2c13da01ca3ab4a8980e800e6399067f183c⟩,
⟨59,0x1ac912582c0130057,47,0x36a47b495b212d4155401e82a107e4474c3870ab71b5c15d400b85282bf63be897412e925d8535499c003b2a2603a09ed13fa01ca5960b43984b308833d4180859e22444b0c7320cfe307860a46828d2609da00c45b08073⟩,
⟨177,0x359224b08003681b00d606082c0132060,13,0xedf156c2bac56f90e32450570889112c316c24a449410dae⟩,
⟨177,0x1ac912583c41b00d606082c0132060,14,0x9180ae821c85e98bf18d9101624a08a878dae22444b0c5b09291⟩,
⟨229,0xd6484001f20e806d03601ac0c1058026c132040,9,0xadf15ae5e98c019806296e5750ae11291⟩,
⟨232,0x3593a6e12583e41e20db06c0304132091,16,0x20fc3f48a4206d11ea646fc94896401cee3a14b2c183c2a2657f477d1829⟩,
⟨169,0x3593a6ece8892c0fe07d03080e8070029010007c022005,21,0xb0612d402980548749103802cc6f0027105a659e8b57184b308860f0180859e1c9e04c421402b8⟩,
⟨169,0x6b274dc24b07c83c41b60d80608184052011,48,0x103801fc053022108b825a83ea00a90b46027c7688ecc292a2ba8c0997a630026018a5082b8159410a0b3d169430966110180859e16c25900c1e151329aa4bb097492e8258629a800b8efa1c7c393cafe8e771d0a596020f1829⟩,
⟨59,0xd64892c160057,79,0x31d06360f7a07f25538b1b90780c8a2ee076896212468168c4b2128b29724fb8a5b95e5013e4f44bfb98042ff65f0c7660f322f1e5e30bc6978a0d443d6480487b0015210781f900e81c7c005c727982c2bf63be897292e925d857f407295132c803a985e68cf31ba002c4948803b1cee3a14b2c16942d36612cc220d040b3c4b0c7320cfe307860a46828d2609da00c45b08073⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨229,0x1ac912583e0130057,33,0xe7019e15b473996581d0a610cb43984b308833d4667803103a64f281f9140523d6005c77a98291a0a60d8c19181e281050d0a0c003b00e6399067f183c⟩,
⟨231,0x19ba1258460176098048015c052005,8,0x5a80378383852726080c042cf1826⟩,
⟨229,0xd64892c130057,38,0x2ba8dae0a5652bcafe9825220a517807394c22c80039473b8e852cb05a1cc25984419ea341089112c3006251888f581d32794005c77a943430523414a0c003b00e6399067f183c⟩,
⟨232,0x1a6e12582b815806b,6,0x42c08351c9021b84239831⟩,
⟨278,0x6b2449607903500c0052008,2,0x1c887de⟩,
⟨337,0x6b274dc24b07883a01b40d806b0304162099,43,0x1f504aa87c21eb842107e9179b2ed62b28c0312d825b629a4a5b945e2ba81a40ae112c306021678a3100171dea60a49488e3e1cee3a14b2c0ea6022c03a015c03f2280a50d0a0c11eb03a64f28483183c⟩,
⟨337,0x3593a6e12583c41d00d806b0304162099,4,0x28bc57f4a6a8151⟩,
⟨49,0x6b24496057,25,0x1511c48045807400e505700fc8a0281d3286850608f593ca120c00ec0398d26006234147320cfe307859607428d04⟩,
⟨59,0x375624a08083c40f2058,5,0x161312d4543c4e49505⟩,
⟨115,0x1ac9d3783681b2079030815c03200a,20,0x946288423489b812d4584cab28bb905b62ce02a196872e5e612cc22183c145e2c0c0188d26⟩,
⟨229,0xd64e9bf3440da06c82600f2057,22,0xc070401be0b6c26a8bb912d4369c6d90073061c608829598232d0e612cc22183c145e2c0c0188d26⟩,
⟨337,0x10007e83c41d00e506e03401780b0,5,0x17f830205150a70962d⟩,
⟨401,0x1ac9d37e7444ce0f107403701880b0054024410e07903081600ae005,28,0x2ff25ed8a2c10ad1326412c708162102a247d07aa94ea177226480ca896a1cee3a14b2c184b19ea541401d984430782ce05818031⟩,
⟨531,0x6b274df9d107c03c41d00e106d03641600a804881840ae005,33,0x150700b6604015407ed28ae1e3876889fd161c2c205dc91fe2aca5b64c258cf52a0a28bcae10d0400763498c220b38160600c47399843307859607428074⟩,
⟨401,0x3593a6f07c03c41d00da06c82c015009804881840ae005,34,0x403879d0a363b8c4db019112d4584c10998220a526098695172f3096611067a8d262b9854ccae10d04304a039459c0b03006201cc03a0e73308660f0b2c0e85⟩,
⟨531,0xd64892843a1f00ec03e01e20e807003641740b004c0244114061,15,0x44344c911f412d449c4b098b030076349873998432cb03a14c22183c⟩,
⟨531,0x6b274de0f807883a01b40d905d02c013009104381840ae005,29,0x190194e2ee4789910c2aca370c10997f72fa25d7cbc6178e2f143d507d88f6a3096541401d8d261ce6610cb2c0e8500626110c1e0191⟩,
⟨531,0x3593a6f07c03c41d00da06c82e816009804881840ae005,38,0x6f601511bf253a85108992137025a8b0991f42aca2ee44fe8e3e0a36084c73b972f309633d4a828a2f2b985708682003b1a4c611059c0b03006201cc03a0e73308660f0b2c0e85⟩,
⟨531,0x1ac9d3783e01e20da06c82e816009804881840ae005,48,0x301c5e88a83933d00b620609b0961329d40aa0525096a1da22d043c7086e108e297c5dc89b419da28349fd15731c46084c03a16d92e5e612c67a9505145e5708682003b1a4c6110c1280e516702c0c0188e73308660f0b2c0e85⟩,
⟨696,0x36a3ac9d3783681b209804301e40c2057,7,0x146c0398e3e062239dc7429658⟩,
⟨736,0x1b50d64e9bc1e20e806e02c012207903081600ae037,22,0x8fa0e1502a238246f60de71bf253a851089b6132426e0b97984b2a0a28bc01d984430782ce05818031⟩,
⟨947,0x1b50d9182000f206102c015c092038,6,0x6f389fb179e5cbcc259844⟩,
⟨531,0xd64e9bc1f00f106d03641740b004c02440c2057,23,0x25a8b0982e02aca55cc5dc83b30570005c1098a2f1a4c5730ae10d0416702c0c0188e73308660f0b2c0e85⟩,
⟨174,0x3593a6fce883c41d00e006e03241600a804c02400f206102c015c030005,36,0x1bd838f80a8878e0d4602b820c03f20a5260986950e771d0a5960b5716c82e1233d4c1a003b29d42648a828df9144226e04b5161316705cbcc259844307828bc5818031⟩,
⟨971,0x6b274df9d107a03c41d00e006e0324160098048021c0f206102c015c030005,27,0x441838794250d486048bfd178b21e43d9481e1025015c5960c1a003b30882ce07b5099212d460f058194862908584ca828031⟩,
⟨1136,0x3593a6fce883e01e80f107403801b80d90580260120087030815c030005,37,0x110720445fe0c071025134e5f3cbe817ce2f9a065470a927117720f2ca7509b6132452104b516132e5e612c67a950500763498c220b38160600c47399843307859607428f6a⟩,
⟨1271,0x3593a6f07883a01c20da06c82c013009003c81840ae005,33,0xcd2a0e0fc8c08052928ae609867c8e4e1c8439004fe8b0817723718ab296581d0a33d4a829834145e5708682003b1a4c6110c1e0b38160600c40398074⟩,
⟨174,0x1ac9d3783e01e20e806d036416009804801840ae005,42,0xc0793e029c237b00570df91c2a53a851089b6132426e028d82b812d411c0b0984f700e601d0b97984b2a0a28bcae615ce2a665708682003b1a4c6110c1280e516702c0c0188e73308660f0b2c0e85⟩,
⟨174,0xd64e9bc1f00f107403681b20b004c02400c2057,40,0xe083b88351981202a253846f60df929d428844c909b812d4584cab28bb907660ae000b80ae2e125cbcc259505306828bcae615c21a0800ec693184416702c0c0188e73308660f0b2c0e85⟩,
⟨174,0x6b274de0f807883681b20b004c02400c2057,33,0x3f2085214a403982e1304c1cd8184078e1a542ee45128a0d27f455cc71180ae2d5c612cc220cf5145e3498c1280e516702c0c0188e73308660f0b2c0e85⟩,
⟨1136,0x6b274de0f107403681b20bb05802a413009103c81840ae037,25,0x180e29c85e2ca6b0fb1134e0ae071f02e0132439dc742965816065730ae715c21a0800ec693184430785338a828031⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨115,0xd64e9bc1f00f107403681b20b004c01840ae005,51,0x5368bc794d610a021387d88cf91066588428d8e421c8021b8423815113fa2c205dc91fe2aca584c4b5047000e6064403a0cf5145e5730ae10d0400763498c22182501ca2ce05818e73308660f0b2c0e8514d250eca0e94ce042602b8a828031⟩,
⟨115,0x6b274de0f807883a01b40d905802600c2057,23,0x584cab2896a17720b801d982b8002e01cc5178d262b9857086820b38160600c473998433078596074280ae⟩,
⟨115,0x3593a6f07c03c41b40d905802600c2057,41,0xbc6195e535814e02a81da22e545a083080f1c2ee46768d0a141a4fe8ab98e2300e6084c0570b382db25cbcc258cf5145e2c0cae615c21a0800ec6930031308860940728e73308660f0b2c0e85⟩,
⟨174,0x1fe0fd07903c41d00e106082dc160091,6,0xbd21457267a53a88ff11d3⟩,
⟨401,0x1ac912503f41e20e8070837016e0b004881e40b0037,15,0x2d2c4c98ed1015c3840b1081512cb02c0c01d9844307853a8a8291fe⟩,
⟨531,0x3593a6fce883c41c20dc05b82c012207902c015c092037,36,0x1c7c37b03c714e105ce603818517a22f424cf476888e3161c284868513fa1c4606448e98e772cb05ab8b97984b19ea28bc01d89b829d42c207428b03308860f0a828031⟩,
⟨696,0x11802c015c09203801b806402800a,3,0xa9811a04d5⟩,
⟨1136,0x4001fe0fd07903c41d00e106a83341820b0,4,0x3020515ca83958f⟩,
⟨1271,0x6b274de0f107403841aa0b004c024010007902c015c092037,30,0x66801708e00fc8294851b0570609825189a71c9c0c2051089fd2cb05a1cb97984b19ea5414c1a0a2f007626e05840e85160600c4c22183c⟩,
⟨176,0x1ac9d3783e01e20e806e033016009804801600ae04901b80c0040005,35,0x5446578dec031c28484fc8bec30543938c13052907e402c007c167a2d0e5cbcc258cf5145e00ec4dc14ea161039ccc2196581d0a2c0cc22183c2a0a00c46171834⟩,
⟨1281,0x8003fc1fa0f107403941c20dc06c830416e0b0,7,0x4cf4bd3135a30240544a7094ea⟩,
⟨1284,0x1ac9d3781e40ec06a0330160092038,7,0x28486f00bec2e5e612cc22183c⟩,
⟨1281,0x6b274de0f807883a01c20d906a82dc160098048015c092037,30,0x16d851b0610141070816210a02005c05804701da21b384718b4b09ee541451795cc007626e05840e73308659607428d26160600c4c22183c⟩,
⟨90,0x3593a9dce884001fe0fd07883a41c20dc06d03541820b004c02400f206a03201600920370180090040018,33,0xc2e00b40a8c33f019407e4005c29497f81dc46098c08181206041e743d714e10e2837b06f00e3e1cee3a14b3d16ae2db2612cc2214ea1c464fe8b2c183c⟩,
⟨115,0x1ac9d3783e01e20da06c82c0130057,50,0x173878e061001682348ed10e6c128c36708e3161c286c5090d0a27f4388c2808213161026e05dc948412d4369c6d90dae00e66094072803b2b983498b4396ae2e5e612cc220cf52a0a60d05178e73308660f0b2c0e85160600c4ae10d04⟩,
⟨229,0x6b274de0f107403601aa0c9058026012207903501840ae037,38,0x8dc079d1dd63b7482317b42fee5fd4bfd145427be58b4a9a0dec05c0201c71f0e771d0a5960a82803b23e826d8aea89921bf228844dc0b382e5e612cc22183c145e2c0c0188cf3⟩,
⟨229,0x3593a6f07883a01c00da06c032416009804881e40c2057,46,0x67b8d590a361a582348c2e2af81c3ca8397b82f486040bfa945728b052484d380e509462884a430992137052104b516131cee3a14b2c16872e125cbcc259505306828bcae10d0416702c0c01d8cf300626110c1e11f4⟩,
⟨404,0xf883c41d00d806482c0140091,4,0x1f4e3bacbfc97fa⟩,
⟨736,0x6b244cc1f007e83e01e20e806802c00c2057,24,0x1c2037fc680162119f23b44b1694562e5e612c59c0b0328a83978a2a803b19e639ccc2196581d0a00c4c22183c⟩,
⟨229,0xd64e9bc1f00f107403681920b004c02440c2057,29,0x16281da237f05038b1d1d980b80a2a819423a6374407291f42e5e612ca828a2f00e62ce0581803b19e639ccc2196581d0a00c4c22183c⟩,
⟨1281,0xbf02000fe06e030815c082037,2,0x4c08985⟩,
⟨1303,0x2000f407883b01d00e506c03401920c406082c0130090,9,0xed9215e4118bda174e2fee5fe8a2a13df⟩,
⟨1303,0xd3785802000fd07883a01ca0e006c03541920c105c02c013009003c81840ae041,17,0x18260a5234a81f910f50a86106038206a30a2e549cb168cf5306833cc59c15d5⟩,
⟨1309,0x1a9d11405802000ff07e83d81e20ee07003541820b705802000c2058,11,0x1a586ac8c2e0e1e53c4a8397a4302c6040a431492⟩,
⟨1303,0x3593a6f07883a01c00d806a832416009804801e40c2057,38,0x29483f20a86106035217f80a3a5294b141826132660a87080dec2c42145c6fc8a21290c26484dc148412d4584cb2c17092e5e612ca829834145e2ce0581803b19e600c4c22183c⟩,
⟨1309,0xd6488743900f607703a01ce0d806a8340192087,4,0x273c3d708258f46⟩,
⟨1626,0x46013809004582180b005701c006402c00a,5,0x3c7056612a01090704⟩,
⟨1630,0xd64887439019c07e83c41d00e407083601aa0c904c02400f2074030815c09a00a,37,0x69b08aa18401f905000a521968c1311260e0844c876e851d2c5033e02778e941da2288468016872e125cbcc259844145e33cc59c0b031ba2556ca75150500625884b2c183c⟩,
⟨1682,0xd6488c443a1fc0e403fc1fa0fb07883b81d00e706e03601aa0d006482f0160087,9,0x118629fa3d487ae11070a3a3d187b515d5⟩,
⟨1630,0x6b2753a0fd07c03c41d00e106c03541920b004c02400c2057,63,0x4ea44268469213c0b383c5912c04240b502a18edd0a361a4852514d62c5033e441a0e4010dc211c52f8dfd094619787600c2e284a537ca838e10301c5ed0186978f2eee5884bfb17f72fea5fe80a882e029d45754ae81687309654145178b38160600ec6798e73308659607428031308860f06e8955b⟩,
⟨229,0x6b274de0f807883a01b40c905802600c2057,57,0xc182222560076e95a60a3a5824bdf17b430265ee0bfb17f72fea5118a9196281d8058846170ed11d2829e86f78dfc188235485038b2814fe27dc7470b1d162e3b3032f155b0a2e0394b97984b306828bcae10d0400e62ce0581803b19e639ccc2196581d0a00c4c22183c⟩,
⟨1303,0x35921a908003fc1fa0f407883a01b80bc05b82c014c087,8,0x2044441cbfb980e2f185e2cbc50f6a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨405,0xd64e9bc1e20e807003541900b004c01e40c2057,49,0x180d2a0e3f200668f5807e4407084e8fb10a2e40940ca8017304a14a428d852b05b61a9836e9492290c5210b099709309660d001d95d529d42c207428cf32a0a0c2067c8e401c846110c1e18261c9c27f45dc8a2f19ea2ce05818031⟩,
⟨1303,0x3593a6f07883a01c20dc06c02c0122079030815c0a0049,32,0x2e064077115a622324d3cbb017e12ff4515ca2c11d323fc39dcb2c184b2a0a00ec5840e8519e633e47200e4213fa28bc67a8b38160600c4c22183c⟩,
⟨1630,0x353a118066026012006b0308124082005,7,0xfc829480cd00e00c20c130e4e⟩,
⟨229,0x3593a6f07c03c41d00da05802600c2057,38,0x16d85430a36005c32f0517194e11c0ae8019519f23908720030813fa2c205dc80e52d0e612c67a9505306828bcae10d0400e62ce0581803b19e639ccc2196581d0a00c4c22183c⟩,
⟨405,0x1a6f08003fc1fa0f107083601aa0c806082440c2051,13,0x134f2fc45698c088c742a0e2f006539834177257408ff11d3⟩,
⟨1303,0x52015006802c014009204601d00b805800a,4,0x260aa00c6829c⟩,
⟨229,0x1ac9d3783e01e20da05802600c2057,47,0x14a416d83f2032a1ba022885172c2660985a0830810dc211c52f896a1da22e546950bb9144826d06768d0a27f455cc71180e500762ce067996d92e5e612cc220cf52a0a28bc7399843307859607428b03006257086820073⟩,
⟨405,0x34de10007e83a01c20da06c03541a00c906082c0122060,6,0x77597e31ae23668ae811d3⟩,
⟨405,0x3757a6f12503c41d00e106d03601aa0c905802440f2060,20,0x2fc63bac6d00d711aa42cd45a50e8e1d98065472c94540328474cb9e184b1606543ca82955b⟩,
⟨1630,0x6b242000fd07883a01c80d806a83401920b805b82c013008003c81600ae037,32,0xa3611a428e870f2f685e90bfb97f5294a58a0a2b9458292437f42518993144239dc74296872e5e612cc221505145e2c0c01889b81c205884b2c183c⟩,
⟨1682,0x12505f82000fd07a03c41d00dc06802c010007f03b01640ae037,13,0x180e2fec5390a2a8ec01cbc2a685460985160653a8a828cf2⟩,
⟨1630,0xd64e9bc1fa0f807883a01b40c90580260100057,66,0x1ba06440c600e608990c741dc4569828e8da92f684c8c38717e12fee5fd4bfd133f294a58a0a2b945829243b44349052b0ada13b4679065e1cee5a6cba1984b19ea333c5819834306c60cc6d21484137025a86d9019500e639ccc218e8530885754b10815129d45740ae10d042a1e5414018955b1b5c0394b2c183c⟩,
⟨1682,0x46013809004582180b005701c00dc03200a,2,0x26a865a⟩,
⟨1697,0x66e823c09e04c02400ae04f01f00dc040018,4,0x6ee18c01cc052b⟩,
⟨1626,0x6b274de0fd07c03c41d00da06482c0130057,60,0x9aa19682b906a1226431d077115a60a3a36a4bda030d25fc4c8cbf097f72fea5fe899f94a52c50515ca2c14921da21b385510b4b0cbc58840a895d029d439dcb43969b309660d05178b031b48543ca82896a290836c8aad81951b5c039403995c21a0839ccc2196581d0a00c4c22183c⟩,
⟨1630,0x3593a9d07f03c41d00da06c032416007d03c81a80c0057,70,0x1e418260c2210bc4230c2e05f0548cb8d951910a254f8648885f263c19b0991870e1b4036a46a917e22f685f641868b331bde5fe4bfb97f52ff4378070114551c0c397854b8a4f130a3b44b64173c2e86607473815c21a08543ca82955b1b5c2d284fb8a2f14fe38f873b8e852cb033c85940b032e5e612cc22183c137025a86d90031⟩,
⟨349,0x3593a9dce8899c3e010007f83c41d00d006482c015008003e81d00d406902080a0022005,29,0x86108421d840ae843618e83808520077e185c56a4a2196361cb25058a23145528a85cf0c259844307825a853f8e3e1cee3a14b2c0ed2⟩,
⟨349,0x1ac9d4e899c2000ff07883a01b40d806a83401920b8058026012008704001f40e806a0348104050018,21,0x51d294a58a0b109527208c5ed0bfb97f502ba0fc829498260f5c40c000b983c2cb05210c12852b⟩,
⟨1309,0x668c43a0ff07082dc10c01e,5,0x630225444c876e9778⟩,
⟨1698,0x8003fc1e80e106e03601aa0d006202dc1300860300078038018,9,0x6310a004ce49160da924225f7828e852b⟩,
⟨1698,0x1b50d64ea743e00ff07e03c41d00d806a8324160098048021810007603a01a40c005e02b80e0030016,48,0x7e23b8c20687040b181a882d3968d2e6a291425c87611d8035483088e022a6e58b853d0b35185c58d8b140e59288c5154a2a16582d365aecb9e184b19ea543ca82896a290836c8aad8dae14fe3b30c22183c160600c42950ed2⟩,
⟨115,0x3593a6f07c03c41d00da06482c0130057,63,0x319463a06a10c8844a8899070f0a3a5f0c77117a62efa5fd4bfd06a202ba524832f052b0ada13b467908071c7c2ca04fb8b4a1d1c2d04766065a032a556c73b969b2e5e612cc220cf5199e60d0c1b1833145e2c0cae10d0400e63690a878dae2a0a52104dc096a1b6403940188e73308660f0b2c0e85⟩,
⟨349,0xd64e9bc1fe0f107403701a00b004c02180f206002c015c092020,25,0x51b05b614101868e102ff45884a2c01511cee5960517950f1b5c26e04b50db229d42c207428b03308860f0a828031⟩,
⟨405,0x1ac9d3781e40b005702480dc040019,16,0x142814105f604a3061011a416d96872e5e612cc22183c145e2c0c01889b8⟩,
⟨115,0x1ac9d3783e01e20e806d02c0130057,63,0xb309f00ee2301e6048a708b831bd82d88509029d17d838f8c12851b0a5606545c30c742b4032bc0ae8017016011c076886ce11c62d2c27b81912ba053a8aea8b0817b22ee40398e772db25cbcc25984419ea60d05178b032b843410a878dae2a0a52104dc096a1b6403940188e73308660f0b2c0e85⟩,
⟨90,0xd64e9bc1f00f106d02c0130057,49,0x2e70f1c0c2002d0213304a14ac0ca8ed10e6c1b384718b4b1436284868515d017b23b305dc89f727f455cc7118073137052104b5150f1b6436b807295c22d5c5cbcc25984419ea3410a829834145e39ccc21983c2cb03a145818031⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨115,0x6c8c1fc079030815c082037,11,0x381828089931da25d0c67989b616705cbcc259844⟩,
⟨229,0x6b2445010007f83f41e80f106d82f81780b7,12,0x29e25294afa16282c425390a739816302060f0b2c15fa⟩,
⟨349,0xd64e9bc4520f107403801920b004c01e40c2057,36,0x1aa432481e5801718fa3b8063a07010a861c10aac11f40d485c24c1a003b1d2428844dc0b382e5e612cc220a2f2ff032bca2b965800e626484b5161330782c0c0188cf3⟩,
⟨349,0x3593a6f07c03c41d00e005802600c2057,48,0x31c562c5ca01900d3c005c385051b1c9c0ae070a8bb902ba32bca2b830b01ca52480398e92094653a851089b6132426e0a42096a2c265a1cb84972f309633d4a828a2f00b42ce0581803b19e639ccc2196581d0a00c4c22183c⟩,
⟨400,0x6b241fc0f807883a01c20db06802c00c2057,32,0x19f239006ff8e3e1c2037b0b1081512bea53a87660df9140e34007688e772e5e612ca828a2f16702c0c01d8cf31ce6610cb2c0e8500626110c1e0dd1⟩,
⟨531,0x6b242000ff07e83c41d00e106d83401820b004001e40b0038,19,0x288474a0e922c125390b14181630200544a2b95fa2bea53a8b2c172f30966110c1e15f7⟩,
⟨971,0x6b2753a0f807883a01c20db06482c00c2057,38,0xc0996092fea3b00a230a7a2c5030b874a0def1bf831045940a7f13ee3a3858e8b171d98084cafb81902ab65cbcc259505145e2ce0581803b19e639ccc2196581d0a00c4c22183c⟩,
⟨349,0x1ac9d3783e01e20e805802600c2057,34,0x5c20b8618fa31d0ad00caf042633e46018e421c8027f45840bb907960574b76984b19ea5414c1a0a2f00b42ce0581803b19e639ccc2196581d0a00c4c22183c⟩,
⟨349,0xd64e9bc1f00f105802600c2057,40,0x178c32bcafa95fa0a2e584c7688b9512d42d04184086e108e297c5dc8ced1a1426d851213fa2ae6388c0ae803b167033ccb6c972f3096611067a8a2f1ce6610cc1e16581d0a2c0c018805a⟩,
⟨971,0x1b2307f02dc10007902c015c082037,16,0x9dc12d85478761132624644da16bb2e5e5d0cc258a2f137026147689844⟩,
⟨1136,0x353a2310fe07803901c408f04001fa0fa07883a01c20db06c03241780b004f026012006002b80f806e018,15,0x44c83508ee218e84118ad2152b1b52539ca2615f52b9e1c386cf155b⟩,
⟨1136,0x6b274de0fe07c03c41d00c90580260100057,72,0x103621183508c742b4836a46a90b331bde217c6f0066c1c0c293c53f89d11d9811c05aa932323a61c386cf17e2301c5ed0bd497f92fec5fdcbfd14551d80397854d0a8c0ada33c869303cb130a269c768969b2d905cf0ba1984b308833d46679834306c60cc5178b0300b4543ca829484137025a86d900311ce6610cc1e16581d0a556c6d7015d⟩,
⟨1271,0x1ac912503fc1e20e8070836c1a00b004001e40ec058,11,0x3b301098b282e5e612cc22183c145e2c0ca879505⟩,
⟨1284,0x8003fc1fa0f207883a01c20db06c0340160060,5,0x17e11b52515cafa95f7⟩,
⟨1626,0xd64ea743c210007f83c41d00d806b03401920b0,17,0xc862a32411863a15372b5258a0a2a94542ff05ed0bd697e12fc05f78c1e1658⟩,
⟨1136,0x3593a6f07c03c41d00c90580260100057,85,0x6a110c228ac17b139518e85ccc4f495a9148a53cca7904b930260c343b096292fee5fd4bfd0de01bd8515062388431cb230b859a8a772bec564c6a9132323a61c386d48d9d0cb438f853f8e8e14542d0476605040ada13b469304f7292457dc76904701cee5a6cb5d973c3096611067a8ccf1a0860d0c1b1833145e2c0cae7805a1b48543ca829484137025a86d900311ce6610cc1e16581d0a556c6d7015d⟩,
⟨1136,0x1ac9d3783e01e20e806482c0130057,31,0x53c8b14181602a25248afb94572bf457d4a750ed11d982d2c5a504702ab661105818e73308660f0b2c0e8500b4543c6d71505290836c80ae8031⟩,
⟨696,0x1ac9d3783e01e20e80580260100057,42,0x66801707e4146c294958f0570609827b84a31c9c0c201e58a2113fa5a1cb97984b306828bc4dc01912bea01685840b03308825a86d714841b6405745ec8bb908e033d47399843307859607428031⟩,
⟨1271,0x4001fe0fd07c03c81e20e8070836c1ac0d006402c0130060,5,0x126f2fa01410a2b95cf⟩,
⟨176,0xd64e9bc1f00f107402c0130057,65,0x2cc27043b809b980e52c5a2e0c7490dec16c4286c5090bec1c7c0a7428d8b86002e31d005815a02b1e32bc27b98250a5652480ca8ed10d9c238c5a582b8032257d4a750b0817b22ee42380e772db25cbcc25984419ea3410c1a0a2f16060168a878dae2a0a52104dc096a1b6405740188e73308660f0b2c0e85⟩,
⟨90,0x6b274de0f807882c0130057,49,0xda92b6a49c0a7917e22f9e604cc08980f301a5390afd14922bee3b447490b4b14363428afa94ea17b23b305dc89f72ae6388c05809b8290825a8a878db21b5c057402d0a2f1ce6596074298432e5e612cc22183c19ea2c0ca828031⟩,
⟨176,0x3593a9d07d03e41e20ee07003681920b004001780b0057,29,0x150e1aa43b306490ceb195e5154bfc18041d3e5418ab397093096611075696401cee3a14b2c183c2a265308a8280312ba857086820dae⟩,
⟨229,0xd64e9bc3e20f1070036816009804001fc0b0057,69,0x3f20a2414a4c13159808a2230c3548a4f0d4e1a5816d869e0ce23b309ca870f2a1c528ca5209e913de54ccae614bf29666038bdf18032f700c34bd317f62fee5fd4bfd17092c8039dc74296582a265308a8295d42b843410a420974177202c07600a9a130a26e472f050112d4584c58180312e86612cc22183c19ec36b802d1834⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨176,0x6b274de0f1070036816009804001fc0b0057,52,0x3006603c4f201a22a1c53a87660c411aa41c386170c920d265640657945b28aa03945dc80b02e1260d0b200e771d0a5960a8994c22a0a34c067a95d42b84341002d14841cbc14047600a9a130a2c0c67b0dae2e86612cc22183c137225a8b098031⟩,
⟨176,0x3593a6f07f03c41c00da0580260100057,60,0x22fc4cb089386a10e0844c88890ef11dc041147010a8a2b3631d0aac11f428aa5fe0bec977d300860045dc949d296e15d45e68d260160397871f0501130a26e44c8148412d4584c6d7169b2e86612c67a8b033068590073b8e852cb0544ca61150500625750ae10d0400b43b44c22183c⟩,
⟨229,0xd6489284620fe07e83e41e20e106d03541920b0,38,0x9bf920b21e448c4a3c112d2a323ac89d9154d1d805884a6f94e12ba053a874f8ead3004601cc0097b5300852dca2a94be2a265308a22955b2c8039dc74296583078579ca8295d4⟩,
⟨349,0x46222d07883a01c20d80648304160091,3,0x3bac7d391d3⟩,
⟨401,0x1ac90e403bc1d00d806a8340192088,7,0x5884a93954d215e42c8c1e1658⟩,
⟨405,0x24a10e870023810007082e016c0b004c02400fe07d03080fc06c018,17,0x1801cc4474c11130516aa14a43180aac304c258c55706bc2a0a1930581852b⟩,
⟨669,0x334624a114888438010007a03a01b80d806a83401920c405c02c00fe03f,8,0x22642ab07701230208c4848a8297b5⟩,
⟨669,0x3593a9d114888438010007a03a01b80d806a83401920b8058026010007f03e81d80dc06102c015c014008,28,0x162637e86170dec2a46549c14e852b1c7c084872106bc145c354c54c0e771d0a5960b43973c2e86612cc22183c160654140188cf6⟩,
⟨696,0x11803081600ae04101c0064014008,2,0x1090543⟩,
⟨1136,0x6b243900ed07403941b00d006482600cc018,5,0x51b208c3780a9b8dfc⟩,
⟨1271,0x3593a9d0f607201f80f107783b41d00e406c03541a00c904001980c2041,14,0x6f00b311b683104a070c2e2a465464aa696212cb03b30c22183c⟩,
⟨1136,0xd64ea743d81c807e03c41de0ed07403601aa0d0064826010006603081600ae00a,16,0x424150c51b847014f013dcb43984b14fe3b30c22183c160600c41670191⟩,
⟨401,0xd64e9bc1fc0f106d032416009804001840b0057,68,0xc6044a4899019504943b8015c04a3208c373432606bc145c29e0a9b829d1530588467d8e1008e00b380c8815d14fe3b3007285011cbc5114a2a955b2d0e5a50ba1984b160660d0a5f177d2f4c0c34a579801300a5facc0117b5300852dcaf380b02984590073b8e852cb0544ca8280312ba85708682005a19ec3b44c22183c⟩,
⟨669,0x1ac907f03f41f20f107783841b40c8058026010005e02c015c070036,54,0x55609630a56257823206bc09de534091704a61532354c7591212276458dc76015202c42537ca7095072ba053a8b43974330962c0c76898441d3e3ab4bcd97a6295e601cc0097a8300452dcaf394c22c8039dc74296583078544ca8280312ba857086820e5e⟩,
⟨1136,0x34de16007883b41ca0c804001f40f606102f0160078020,6,0x34d8ca71a9e566053c1834⟩,
⟨1271,0x3593a6f0db06a01e20ef076832016009804001fc0fa07603081600ae00a,49,0x84e0f5e42744ac02a8059c13c814d84cf17802e1863a13b22c6e569ca208dec2c4211c0c12852b1c7c0b6c72108650d782ab86a98a982db25c24a8298342c80016873b8e852cb033d85dc85011cbc5d0cc259844307829fc5818031⟩,
⟨1298,0x359206102b812403200a,4,0x5b6150c5818031⟩,
⟨1136,0x1babd3783f01e20ed072832010006102f0160078020,10,0x6208d43185c11c0acc1709309660d072c8ecc⟩,
⟨1626,0xd64e9bc1f80f107783b419008003f81980c205e02d016008c03c01c00d804000a,34,0x3000d7122a000053001dc14f45b7c14d8dfa17f237806208c030d362e101c48bc018e8569cb1084702cb05b64b769709309660d05dc8e5e1cb23b30c22183c⟩,
⟨669,0x1ac9d3783f81e20da06802c013008003081600ae038,47,0x37e86f00b35152a1bc035e065a19f62e5427b8a7f1d980a74b9e0cf5297a5e6c18694af19ec064472c94452bce140472f1455297c02c0a8995d42b843410a6115052c80016873b8e852cb03b4458180312e86612cc22183c⟩,
⟨401,0xd64e9bc1fc0f106d034016009804001840b0057,71,0xfc883685290774609830c87ae1d984274a8702a3059c35481d8829b0d360e245e00c742764569c6f38e021d8033ec5ca8e3e15322a6054a86b7145c1f7414e8e5e28aa5b64b7697092e86612c5819834297c52f474f95e71d5a5750ae1176019ec3b44c2205121772064418694af0160590073b8e8530785960a898d0429840168a828031⟩,
⟨669,0x12507f03f40fe07e83e41d00dc06d03601600a0,6,0x75914d01d804d20a871505⟩,
⟨401,0x6b274de0fe078836816009804001840b0057,46,0x5450cfb1bc01af0598869b1a823104766029d18e830b86e38dc22b40563c65781912e125d0cc258b0330683a7c7569807300252dcaf380b02984590073b8e852cb0544ca8280312ba85708682005a19ec3b44c22183c⟩,
⟨229,0x3593a6f07f03c41b40b004c02000c2057,66,0x31811292264552077c8ee02a324118a9b8dec1bf419300ca8b351518140471f0e591cbc3504766144528aa0574072955b0a562ee42ba8bcd1a2a06446e896942e785d0cc258cf516063b44c2214be2efa5e98a5798052f5a6004bda9804296e579c05814c22c8039dc74296583078544ca8280312ba85708682005a⟩,
⟨401,0x1b50d64ea744621f00d403e41e20e106c03541a00b004001fc0c0057,61,0x79d0e984d9888104b613ce51d8490920b166a50989c80ecc0c643808b1095d0246635485aa9323287e569c6d48da118e813b83298d5913002a6072c8e5e288a5154b5d973c2e86612cc2218032fc46014a5b94c22c8039dc74296583078544ca8295d4290825d04dc898512d436c85818031⟩,
⟨405,0xdeb82dc13009003b01940bc05802b814009204602080dc05c00a,20,0x1036609841e8529090012081f90df100c0017c09b818d0536000027284d503f2133cb6c8974⟩,
⟨1630,0x7f01fa0fa07c83841aa0c1,2,0xa8715d0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨176,0x1ac9d3783f81e20da0580260100057,76,0x33c202400b87671dc44ef0895884a149e5038766065e304a14ac2b381951bf838086f0145b1d8021ac6420e5e153426005c30c7e18e82ee461715a02ab647f8ac78caf032238f84c289b9132052104b50db201ca5facc01030d296e3a7ca5e94af297c579c0580ed12e86612cc220cf5160660d075696401cee3a14b2c183c2a265308a8280312ba85708682005a⟩,
⟨229,0x1ac9d4e87c02000ff07883a01c00d005802000ae020,18,0x34d0c3218e8310461715a91d985138a2a94581cee3a14b2c170930966110c1e0dae⟩,
⟨401,0x6a743fc10007f83d81e20d105f01840be057,5,0x15a118e853c463e8d59⟩,
⟨1698,0x3593a6f07f83e41e20e006d02c0100057,56,0x224e4c74770148f208a58a0b10934829c253a876615580d4a34985dc869e0d2606446a9069a195e039438797f8301c604cbec97a630086008c009806297e5248a5394842c2636b8b84984b308860d0b200e771d0a5960c1e1513298454140188d3019ea5750ae10d04⟩,
⟨1700,0x4421c008003fc1820b805802b8158021,6,0x9a014cf299c4404382070e⟩,
⟨1702,0x6b274de0ff07c83c41b40d005802000c2057,49,0xef92a32413c5dc8bcd0d361a9063e8c41186431d0a131537185c56a4a2196281d985138a29945528b05c24c259844306852f8bd314af30045eb4c0097b5300852dcaf386a22984590073b8e852cb060f0a89950500625750ae10d04⟩,
⟨1705,0x3f81c00ce06302c00ff07e83e41e20e806e03601aa0cc06082c014009804802000c205e02c014009a018,21,0x5000c20609834d91320d484500881143c22a053589a4150e284a53a8c011803296e5308a8995d4⟩,
⟨1702,0x1ac9d3783c41b40b004c02000c2057,56,0x26804cac982863109fe14a41f906350c0c106034d8c411d981aa463e8512179a31d05dc8c2e1b8e3708ad0155b23fc563c65786a62e12612cc220b0330683a7caf38ead2ba85708bbb97542f4c0c34a5786a20160590073b8e8530785960a898d0429840168a828031⟩,
⟨1705,0x6b274de1c80e304001fe0f907883bc1b40d806b03401920c4,10,0x77c9519209e590073b8e852cb060f0ae115a9⟩,
⟨1785,0x6eac4941fe0f004001fe0fc07c83841bc0d806802000d8060,8,0x1a863b006a914951b525414a420db2⟩,
⟨2007,0x34df9bb11883e41d00b00520190092037,5,0x16d002e43bc7711132⟩,
⟨1785,0x1ac9d3783c41b40d00580260100057,71,0x4c448b08da0226c474c1cc07d707620e2499c8d590df22ef45c302db17721aa463a0dfc185c50989c815371cb256a4b140e5e289c514ca2a94582dda612cc220b03306852f8a5a97602ea80c34bd6981330025ed4c0214b72bce5750ae1096a0e1e5248bd314af0d4402c0b200e771d0a60f0b2c0d042a2652106d906a629840168a828031⟩,
⟨2015,0xd6483fc1fa0f907883841b00d5068830416e0b0,18,0xa47935c2c504d20a7095d029d4590073b8e852cb03a7ca8994c21d5a60f0aea1492⟩,
⟨2029,0x8841e80e506e03601aa0a5,3,0x48489c7122d⟩,
⟨2032,0x34de2310f004001fe0f907403941c20dc06c03541820b004c02400c004f02480dc03000f,11,0x368c99c932307301f5c3f69802296e5308aea0dfc⟩,
⟨2097,0x4521c007f83d01d80e807283841ba0d5068830416e0b0,5,0x138a267a4dcc9ad9534⟩,
⟨2032,0x3593a6f11883fc1e20ef07083601aa0d105802600c0057,53,0x3f2054614a41490cf2304c2e0c1c487d726e21fc03f688311bf858a0adb8e5e2db25bb4c259844296a6008c0214b72c8039dc7429658307857504b50caf23fc0b6c581830d0e1e5248bd31513290836c8a61005a2a0a00c45c30bb92ab631d0ad01834⟩,
⟨176,0xd64e9bc1e20da0580260100057,37,0x14ce267a3ac49ae0ec029e253d03f807df0df25248a5394841b641a98c09980730025e98a5b94af2bce1a8805815d42b843410b200e771d0a5960c1e151329840168a828031⟩,
⟨1698,0xda86c8f53a23110e87e039810007c83b81d00e006803241700b705802000fe076030817809e03e,36,0x20b643541e391391830115c30c8d52185c1a783538c34246853b438211302224444476614bf1de23b88a5114a4208a58a47010a8a2e125d0cc2598442ec05ddc69314a1⟩,
⟨1702,0x353a1f80e607002c00f907883a01ca0e006d834019e0c906082dc16008003081780b0037,12,0x2afc30b06170d520d2c1a9c38789ef297e58c0a8994c2⟩,
⟨1698,0x6d43593a6f07883801a00b004c02000fe057,52,0x231244c08890ee22a7c4114b1086a618e81a889370d2629425ef8c0197cf2f865e98bfb17f72fea5fe8a2a97091a086074c1a16401cee3a14b2c151329840168a8295cf016033d8a4209b9130a3978280896a2c2636b858180312e86612cc22183c⟩,
⟨1702,0x12508c42000f107403801a20b805802600c2021,28,0x23e80fc80af05292728441431886c713d050d8a45132c002e1c3c77117a62f1e52104ba096a2c261c1020c05430c6a1acc5819505⟩,
⟨1785,0x1babd4e89281f40f907883a01c00d906a034416009804001840bc057,18,0x7660ceb2a1c49b8c0917d20d4c354834f0c921a4c5c24c258d042a265308a828caf⟩,
⟨1698,0x1ac9d3783f81e20e00580260100057,46,0x76606a52a1c2ee46a90bcd0d341a78c0706a630046018a5086f9195e1a887600a9a1c7c26144dc8990290825a867b16131b5c5c24ba1984b160660d0b200e771d0a5960a8994c200b4541401895cf01603b44c22183c⟩,
⟨1785,0xd37e69046211c07883841a00c805802801300610288104040018,18,0x191060c06dc03782800f6f1f2c0060771111907e432702288ca717725d80c110529⟩,
⟨2097,0x66eb34624a0e005f82000fd07c83a01b80b004001fc0dc05e,13,0x180e30045438a5f8ec01d282a6454c0aac29d45980a611505⟩,
⟨2194,0x6b274df9ba11883f81e20d906802c013008003701840ae020,55,0xa6c6f00b95152a0a8c1f90f9619f63b8854c112515584c142800c2e0c32310476608310d361be429498262d285b64b84974330962c0cc1a16401cee3a14b2c1513298454140188cf61da26110c1e0d261b863728bb017772f4c14ac289030d177255a002d06a2⟩,
⟨2195,0x1ac9cdd8928462100078832014003f,12,0x2bc406c4678a2e155c60f0b2c0b032a0a005c7711132⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2547,0x3593a9dcdd88c42000f107783a01900b8058028010007f03081600ae049,28,0x1e681eb8167015505362f0063a15a71c04378067d8b951530224c00b8ee2305444c872716d92e86612cc22183c006233d8bc78e5e⟩,
⟨2553,0x1ac9d3788c41fc0f107783641a00b004c02000c2057,41,0xf5820da45d47ba92c81dc40fc836384180e0814a43630892304c27cc72f0b033068590073b8e852cb0544ca611505006202c07689844307834986e18dcb2ec05df4289030d177255a002d06a2⟩,
⟨2555,0xcdd668c4941fc0fc07002fc10007e83e41d00dc05802000fe05e,10,0x54d0e941d802ab0a5f950e29d45980a611505⟩,
⟨2194,0x3593a6fcdd08c41fc0f106c834016009804001840ae020,68,0x18e455f863a0b8617340a6c6f00e0604300a8c1f90f961dc4140060b0c2e0c32310476609fb0d36390037c852911246098b4a16d92e125d0cc258cf5160660d0ae780b019ec3b44c220d261b86372c6e517602f4c14ac289030d177255a035117c32fea600cbfb980e2fec51544fc96401cee3a14b2c183c2a260168a828031⟩,
⟨1835,0x1ac9cdd87f03500f9074037016008704001fc0c205702480f806e020,33,0x186004837b02521382059c0d8c395901c1e66206c461885f149e19c4766150e1d802a6828089b912e85d0cc25984430782c0ca611505006233d8c150017⟩,
⟨2555,0x3e20fd07c83c41d00dc068030416e0b0,7,0x544a5114ea2a265fd4c0197f7⟩,
⟨2566,0x6d4359221d0fc06d82000f907703a016e08703f81dc0ae036,15,0x3f609ce8956205258c0a3e0e02297e33ec74a183c2cb05308a828031⟩,
⟨2568,0x34de27e08003c41dc0e806f036c1a00c8058021c0c2051,12,0x1f0054e4634957e18e82f00653983417725f0cbfa9455⟩,
⟨2599,0x36a1b23cff86d81f20c105b821c0fe07603781780b00570278124074036,12,0x9e4256081494a4099e21407010b8610d63210c259844⟩,
⟨2194,0x1ac9d3788c41fc0f106c834016009804001840ae020,58,0x7c0153918d255f863a0a27185c310434d8a08149e2a605030ecc13f6258c3958ee2112660a8899182811245c24ba1984b303a60d00580cf61da261106930dc31b9637285dc95680d445e6cbc797c32fea600cbfb980e2fec51544fc96401cee3a14b2c183c2a260168a828031⟩,
⟨2195,0x1ac9cdd092835019e0c803c41d00e106d836413008703080a0042018,19,0x1ea4992932a1f623e6080883f2259014a436306c7304c54146e18dcb304a14ac20c0b03⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<96 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x8000fc01f003d007800e801c8038006e00d801a8034006600c8018002f005c00b4016002b005400a40140027004c0094012002300440084010001f003c007400e001b003400645610018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x1040204040007f00fc01f403e007b00f401e403c007700ec01d403a007200e201c0037806e00da01b0035806a159401a0033806600ca0190031806200c2018002f805e00ba017002d805900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210041 else 0x18e031806280c40186030806080c0017e02f805e80bc017602e805c80b8016e02d805a80b4016602bc05680ac015602a805400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c02140420083)) else (if page<4 then 0x21404240840107020c041408201030204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407300e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8 else (if page<5 then 0x298052c0a501490290051c0a301450288050c0a10141028004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131026004bc097012d025804a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045408a011302240444088010f021c0434086010b else 0x31a06300c5818a031206200c38186030a06100c18182030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02b8056c0ad00e702b205600ab815602aa05500a9815202a0053c0a7014d))) else (if page<9 then (if page<7 then 0x3a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034206800cf819e033a06700cd819a033206600cb8196032606480c7818e else (if page<8 then 0x57008481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d4 else 0x4a609481288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214)) else (if page<10 then 0x5220a40147828e051a0a30145828a05120a2008b0287050c0a141c8828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a8254 else (if page<11 then 0x5a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7014d829a05320a6014b8296052a0a501498292 else 0x61a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf027b82fb05f40be40ca82f805ee0bd817a82f405e60bc828b82f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e119d4196816f85120d240b7816e82dc05b60b6816c82d805ae0b5816a82d4)))) else (if page<18 then (if page<15 then (if page<13 then 0x69a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e else (if page<14 then 0x71a0e301c5838a07120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e else 0x79e0f381e683cc07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb839619d20e541ca039307240e401c7838e)) else (if page<16 then 0x81e1038206840c081610282048408080e1018202840408061afc201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0 else (if page<17 then 0x89e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8054842d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b0414082610482088410 else 0x91e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238846f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045e08ba117022d86aa08b4116422c045708ac115422a0b0608a611482288450))) else (if page<21 then (if page<19 then 0x99e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490 else (if page<20 then 0xa1e1438286850c0a16142828485080a0e141828285030a04224c37c86a10a0013fc27f04fd09f813ec27d04f909f013d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0 else 0xaa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147028d851a0a32146028b05150a28144c2888510)) else (if page<22 then 0xb2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa0553 else (if page<23 then 0xba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca0593 else 0xc241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d3))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a028e86270c4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a0613 else (if page<26 then 0xd261a44347845f08e01a38346868c0d161a2834486880d0e1a18342872b0d081a0c34106810d0019fc33f067d0cf819ec33d06780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197432e065b0cb2196032b86560caa19503298652 else 0xdb21b6036b86d60daa1b5036986d20da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa035380e511241a9435186a00d3e1a7859e869d0d381a6c34d06990d2e1a5834a8694)) else (if page<28 then 0xe321c6038b87160e2a1c5038987120e221c4038786a40e1c1c34386070b0e141c2438407070e0c1c1038187020e021c0037f86fe0d4c1bf437e06fb0df41be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da else (if page<29 then 0xeb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a else 0xf341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b))) else (if page<33 then (if page<31 then 0xfb41f643ec07d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a074c3d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b else (if page<32 then 0x103a207040d881a1032206040b8816102a2050409881210222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fbc3f707ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbc1f743ee07db else 0x10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e)) else (if page<34 then 0x1142228044f889e113a227044d889a1132226044b8896112a22504488890111e2238446888c111622284448887110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f else (if page<35 then 0x11c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a2 else 0x1242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e2)))) else (if page<42 then (if page<39 then (if page<37 then 0x12c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a24904918922 else (if page<38 then 0x133c26744ce099b133426644cc0997132c26544ca0993132426444c800730a020f2c4c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b18962 else 0x13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c03eb89af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f)) else (if page<40 then 0x1442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a1412281c5028a04140628085008a0013fe27f84fe89fc13f40ecc4fc09f713ec27d44fa09f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de else (if page<41 then 0x14c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a42148228fc51f0a3d0e0a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05130a251448288c5110213 else 0x15442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a62))) else (if page<45 then (if page<43 then 0x15d62ba45740ae715cc2b945720ae315c42b845700adf15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5648ac8158e2b185628ac4164c2b045600abf157a2af055d8aba15722adc55a8ab415662ac85580aaf155c2ab45560aab15542aa45540aa7154c2a945520aa3 else (if page<44 then 0x16602cbc5970b2d16582cac5950b2916502c9c5928b2416462c885908b20163e2c7858e8b1c16362c6458b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af000d22bbc5768aec else 0x16e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859d0b3916702cdc59b0b3516682ccc5990b31)) else (if page<46 then 0x17662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b74 else (if page<47 then 0x17e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e689f317982f2c5e50bc917902f1c5e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb4 else 0x186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf4)))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then 0x18e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34 else (if page<50 then 0x196632c86588cb0195e32b86568cac195632a86548ca8194e32985040ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c75 else 0xfe033e00c88cf619ea33d06798cf219da33b06758ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4)) else (if page<52 then 0x1a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a343001d8d0b1a1434246840d071a0c00c4682005a0d4402c00958d011a0033fc67e8cfb19f40b800c80cf9 else (if page<53 then 0x1af835ec6bd0d791af035d86ba8d741ae635c86b80d6d1ad235a06b38d661aca35906b18d621ac235806af8d5e1ab8356c6ad0d591ab0355c6ab0d551aa820c46a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d36 else 0x1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d205041b4636886d08da01b3e36786ce8d9c1b3636686cc8d98016436586ca8d941b2636486c88d901b1c36346c60d891b10361c6c30d851b0802c46c10d811b0035f86be8679))) else (if page<57 then (if page<55 then 0x1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc31b8437046e00dbf else (if page<56 then 0x1c8038fc71f0e3d1c7838ec71d0e391c7038d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dff else 0x1cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639280740e491c90391c7230e451c88390c7210e41)) else (if page<58 then 0x1d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e80 else (if page<59 then 0x1e023c0077f0efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec0 else 0x1e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e223c407878f0e1e1a10547858f0a1e123c207838f061e0a3c107818f02)))) else (if page<66 then (if page<63 then (if page<61 then 0x1f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b28f641ec63d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f43 else (if page<62 then 0x1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1c3e347c60f8b1f143e247c40f87 else 0x201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca)) else (if page<64 then 0x2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1038206e40d881a9034206640c8818902f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320224040807900e201a4030805900a else (if page<65 then 0x211a4230845908a211242208439086210a420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc368907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a24140827104d else 0x219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e))) else (if page<69 then (if page<67 then 0x221c4434886110a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce else (if page<68 then 0x229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110 else 0x231c46348c6118b23141a608c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150)) else (if page<70 then 0x239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f else (if page<71 then 0x241648289049208240e481844412052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac1f611ea23d247a08f391e623ca057405711e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e88194 else 0x249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then 0x251c4a34946128a25124a209439286250a4a10941928225024a0093f127d24f849ec93d127924f049dc93a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c else (if page<74 then 0x259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a1a4094a129325244a44948128f else 0x261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6096b92d625aa4b5096992d225a24b4096792ce)) else (if page<76 then 0x269e4d349a6134b053a4d289a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f else (if page<77 then 0xfda4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350 else 0x279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f))) else (if page<81 then (if page<79 then 0x2820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0 else (if page<80 then 0x289c5134a26144b28945124a241447288a0544a2207df13f6510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca091411 else 0x291a0688a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f)) else (if page<82 then 0x299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e else (if page<83 then 0x2a18542ca8515092a101978a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce else 0x2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a36546835495192a30545ca8b15152a28544ca8915112a20543ca87150d)))) else (if page<90 then (if page<87 then (if page<85 then 0x2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c else (if page<86 then 0x2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c else 0x2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc)) else (if page<88 then 0x2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c else (if page<89 then 0x2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c else 0x2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c))) else (if page<93 then (if page<91 then 0x2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd else (if page<92 then 0x2e9c5d34ba6174b2e945d24ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d else 0x2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f)) else (if page<94 then 0x2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f else (if page<95 then 0x301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf else 0x184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 61, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6141) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6220, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033) j)) : ∀ i<6141, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
