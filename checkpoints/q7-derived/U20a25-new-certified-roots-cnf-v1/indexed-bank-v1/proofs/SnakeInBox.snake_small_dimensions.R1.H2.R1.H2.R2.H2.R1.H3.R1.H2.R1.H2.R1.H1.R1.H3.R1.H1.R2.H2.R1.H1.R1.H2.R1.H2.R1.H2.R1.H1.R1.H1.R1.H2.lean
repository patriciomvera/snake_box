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
    let pair : Nat × Nat := if page<96 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0907025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,524) else (if page<2 then (0x33e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070232a75710106702110e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d031503050900,532) else (0x31863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040332c701af0f3a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d080304180602019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b0220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f0408050a00,553))) else (if page<4 then (0x2f8502b301b7092f05032d33fb01b73018050333ac097603020211070301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336d707051c0137060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a0802318801800408131c410813090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233d16122030333fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f05330c050800,581) else (if page<5 then (0x1ef010801bd2001b608120807120e090202a301af11030501da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a022eef02b33d43412e0603318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141414050800,590) else (0x1e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070233c6280f06220811070231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022eef02b35d2308392e070232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d08072005021f01402830050332f003a641071424060331b87a064017050301b728081804023485120807110f060201c11e02042e33e776060417120e24050a00,582)))) else (if page<9 then (if page<7 then (0x2d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34b2042054111f070235a60b0107051c060233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a015a32f72c720a070341050900,574) else (if page<8 then (0x1b7090116091f060301c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a0181060800,359) else (0x32f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f02080800,606))) else (if page<10 then (0x32d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060230fe03d20f3a040301af1435030330df039b2908110503019d31a9724e2e0a060330fe03d20f32040430a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210711081000,566) else (if page<11 then (0x1f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d0701083802026201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c080700,396) else (0x4a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc0309090401040101020b02005a31b90e01b70202251818180102071509014d110103860d010202033030080131f3120e3e3a260601032119040f050236a01f081a11070601070703050a09240f0103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f38018621050536ef1008070811060336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050430bf02b71001a8040501b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07015b30b10180080632211708025a32f30b02022548011905030402120a0402161613013192740c052a11071911150a0134e80a0e3004027c0c05052e011f011e09025b32f5107e3b050333ef0f071208071917080230a403e102380710060234f20e082104032d01b5019d30a901c03807220e21011f180d0301c0012e09040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a0a0700,507))))) else (if page<18 then (if page<15 then (if page<13 then (0x18060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd0b0200,520) else (if page<14 then (0x20e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400,406) else (0x3381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100e020f0400,400))) else (if page<16 then (0x30b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0918100800,539) else (if page<17 then (0x40438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d8018230180602028a60601f2612060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f85048a020330b801c00197030320200202200103101010030133946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a07090f110d00,444) else (0x3a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f090220010310080202020638110400,482)))) else (if page<21 then (if page<19 then (0x36e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c03012108014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e31804031130140700,462) else (if page<20 then (0x1f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b28060102f0435d230401019d2f8603a3077005022eac03a31003042eef02ea211f0927060303a310081f40050230a303a211081f310f1908012f85028b43250b370e083f030608180d0130a303a3170861100601028f2ef001a20a0e019f09070602411126390709100101cb2ef302952b101108181008371010210e02319c018006083908110717080a013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060240090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c01870603380103180103020602170400,470) else (0x32c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f0701121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f03020c30180700,490))) else (if page<22 then (0x3920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050133d970070f13050220010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a030320010308010334ef0110030230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117190a00,453) else (if page<23 then (0x5b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a010503963c0309181a0600,411) else (0x40838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe01090813050204010202401b0300,450)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x20010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff121604022008381d0400,502) else (if page<26 then (0x2d33e9601f030e0729080132ac01804708302106010180400b34031e0601019d31910180182844060202bc32f30b04081d481f03061c1c0c0135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a0702028e2fbf5401af110c2c2907011e0a0e0b070f02018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f09050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a000180010132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c03012001030208381f0400,598) else (0x329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204328804084f040230aa019f10340f0611070332b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010531db010502043703032eef03bb020432880105020c2f0303202020030134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800103400818030101b5019d1731ba0e2a070307071107570a160f01018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807012c31ad01f0010e0908102030290b025a30be02b30d18092018181f0a0332bd6f110f0849031c0a090232bd6f110f08491f0901370a010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f110729200b00,468))) else (if page<28 then (0x1b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c030080703022407003f030106040301c03f03060107018f07016101c0013e09080202018b09010180010101f83197053d027b060101f82fdd01ba261c02017a080135c848020231ba2513070307071877090132b801037131b102032eef03902303032eef02f03f04086f06016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f04303032eef03902303031902b10f09080f190818370a022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a0403400315180307264008010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030331ba20180703070718080332b2060203328601042d31db045720210600,455) else (if page<29 then (0x180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c0102380802020404020140020225040003941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918240900,365) else (0x31c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002012020020101fe0118092017060140400202780103380810030104b40c270300,448)))) else (if page<33 then (if page<31 then (0x1f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130a402a301af0f211906022d34a30711101a070529024f080c0236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010201b430a302f5022c050230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff10020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663280700,439) else (if page<32 then (0x34b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020334d0010433f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f07015a32f106781f09012e08012d35b8020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080133d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721210e290800,441) else (0x1fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112022c0b00,404))) else (if page<34 then (0x35a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232f31b1040111621070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf060a20070201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050201b5019d31d930110f2848080334a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e022f0300,547) else (if page<35 then (0x2eac02f06a03034a01033392023b0303339801042eac03a33703032f8a02c93014330503019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b81018040332a9180a1504031030020231f201d429020c0c24070234a2093769040334ac3505051748060334a2404821171006012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100001f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f0918031d300800,487) else (0x4201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18040531da350a0e090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f08024040020201f72eac03da3010310600,402))))) else (if page<42 then (if page<39 then (if page<37 then (0x7132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb203957c0402712fb2019501f5030c0c105c04360b000180330200,611) else (if page<38 then (0x1b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a050334a547370721011607023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b020232850102019d3297040180360500,500) else (0x33a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070101b633c60906013069070235aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b811380c401b08022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a060202e832932807071a06032d33a901ff0819050334ba40291018170a370800,536))) else (if page<40 then (0x1f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070135aa20204811050301f807050c040301fb04080911050201f9020421040333d401f8071110050301b6339f0648070f090207011f0b0101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c120f060233d401f807111005042d35a3071809010e11080101ff03020c0720060201fb04111116050233cd7c07071811080908015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d40205654370600,530) else (if page<41 then (0x7c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060133ac01043381067a030232fb40710302019d309101c03f09010710055b0a0231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030102f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f48050333c901020c0907060b0f1130072120380f00,492) else (0x40400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c3b0a00,498)))) else (if page<45 then (if page<43 then (0x276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c0202cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c12780801172ed9018a01c03f05040831400a0102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266023f0600,592) else (if page<44 then (0x1ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b100716070132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f05042709081060400c00,536) else (0xc0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040201e333cf086f040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b410700,397))) else (if page<46 then (0x32f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c0408450400,386) else (if page<47 then (0x31e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a0502200103080202022c01e22f8a02b10f02072010081020011e09010e11013680361c0d040120010308040c03011b02d10189200402081802021b02d1019903031b03cc021c040310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393014051480600,376) else (0x2001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030131d101db0c090c06060301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330a0a023201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d20490700,503))))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then (0x33cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf1402070f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100103040c040301018060031c030609024d0900,429) else (if page<50 then (0x3970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03022ff102fe0f03060a030b081829260c02602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f801804e0300,343) else (0x5a30be02b20e020e090304211838090d01180102319f01fe01090520135d08031e020803010401011e0102180802020602020101f80106030401f902041110050232bd6f110f0849031c0901570b00349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b180402540500,389))) else (if page<52 then (0x1c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0406015b019d32a9280718070258090030fe03f40201018001015a32f70741184106015a32f10d113005045a32fe172a18182907012eef02b33d43081722070106022003011c01d201f906051d06011c010135aa2020480e140601080103021010030130e37601f305070918070433cb06070907060b204f090235ad7e06010b0d0a570800,421) else (if page<53 then (0x1f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0a09021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f0400172ed9018a427e0304110c2c3001110d0201fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a5b0600,470) else (0x2060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101020b01090706030820500b0101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d020831600a00,518)))) else (if page<57 then (if page<55 then (0x2d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b0818610600,347) else (if page<56 then (0x40101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070001800101019d31d930203f050132fa2b4f10040108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f660500,386) else (0x2e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101086b0200,383))) else (if page<58 then (0x20202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af09400402319902b0180707042d31080133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc01010180730200,453) else (if page<59 then (0x5602eb0e010910080608027901c02e0208071f0703018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf01807b0300,475) else (0x328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a200406018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122108060101870800,551))))) else (if page<66 then (if page<63 then (if page<61 then (0x1d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010131e801e10f2116020f070301cf0107019f291108071f060202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b02080504328101e010030507060301e010080106050331a701e0100803050401e010090204410101870800,454) else (if page<62 then (0x1c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106080a01870a00,529) else (0x2d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e130f01870800,433))) else (if page<64 then (0x80802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208071906032001c018070514060331a402a50106050c3007042d32fb01df0305338701d0020501c31c1108040331c401b60a1f120504070402a507073a01070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e23060231a5072d01f001020c09310701090c022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060131f202b10e013003150919090102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f110717011807010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c14281201870700,497) else (if page<65 then (0x1b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d302011010020218084001870400,554) else (0x1030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f3029071101880e00,471)))) else (if page<69 then (if page<67 then (0x2bb30070927050131ac2d01f0030c091816080301a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c01890400,477) else (if page<68 then (0x1c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e02023330018a0800,424) else (0x10100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c03018d0500,387))) else (if page<70 then (0x40010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e0202301002018f0400,410) else (if page<71 then (0x2bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907140503030309090c0f1d07020402bc0907090f08110802020b010907200a071f090140010310021e030101f00f03060734060201f0030c091f1c060240010310041c0301400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a0203202002022001031010100301028009100f19100f01910800,394) else (0x2aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c040301ed1804031904060604140a0102b93704141001940600,450)))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then (0x1f807051d200502021e02010201f80104180b150b1d090110010232812001c0071107190710090101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af180601113001960700,391) else (if page<74 then (0x2d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e231e01990800,384) else (0x40838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02019b0400,422))) else (if page<76 then (0x1e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014e0201fc0104110c0202280a024f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200838019d0400,468) else (if page<77 then (0x2ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a10400,356) else (0x199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040531a402b807030502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb0101500101080102044001a50300,404)))) else (if page<81 then (if page<79 then (0x1f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010333e0010310010302ba010402ab09020308200202021e0202041c020201f8070315040301ff0302131805025a30a402cb070817020f20090102a809030903211b070102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a0502020e01a90300,435) else (if page<80 then (0x31d901f0010e0918060303030903120504030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010503050410080f110801030c0903090c140c080133ca06081908031508080133ca0204081009030410090301f40408090c0c0f0a0701b00a000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc0309073101ac0600,425) else (0x1fe0105012a1107070101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f082001b00800,414))) else (if page<82 then (0x1fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b80900060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c07190701b70800,502) else (if page<83 then (0x1fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb0300,444) else (0x2001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f010705035a31a70201c6010608021502020607050e0101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc030908101b01c10700,329))))) else (if page<90 then (if page<87 then (if page<85 then (0x20010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022001c70300,339) else (if page<86 then (0x201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e03012001030408080301041c020210100202100103040c04030101f00f050401180201cd0800,324) else (0x1f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040401d50300,359))) else (if page<88 then (0x404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c020208081001df0400,312) else (if page<89 then (0x1f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c030102080801ef0400,297) else (0x1d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa029b0200,278)))) else (if page<93 then (if page<91 then (0x1a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c70200,278) else (if page<92 then (0x1a8010101a4010101a00101019c01010197010101930389020001930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a802e90200,278) else (0x1830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d0200,268))) else (if page<94 then (0x4701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b10200018803a90200,220) else (if page<95 then (0x2401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c03d90200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012703fd0200,270)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6141 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6141, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1266,0xd64e9bc4620fe07883641a00b004c02000c2057,52,0x24f4187c8db86ac0a2c478499d03e11fa23da00a804f20284005c5390ea20d9c1a9034d869f0c46101c375068f05980bfcba017282e5c5c44b7a97fc15ae57d071b8e452c1851d0a5b8cce199432f074897f52fda33c06c20d8b170a54706660ccb⟩,
⟨1679,0xd64e9bc1e20ef07683200c2051,10,0xaad95d5187e55305c60c732fda5830bf28b85⟩,
⟨6141,0x1ac90fc04001fa0f907883bc1da0b8,10,0xaf595d528e25784b0a15f41c6e3914b0617ed⟩,
⟨6142,0x66e81b609b04c0078038018,5,0x127a09de1878beb8518⟩,
⟨718,0x3593a6f11803c41de0ed06f03701900b0050026010007f03081600ae020,77,0x143b145041109da89410f285ff824d84df0b2829d415d12742c8228303e10289147c3a00b4902ce0598368452b8bc517a20be45871342293e39485a80b5228e230fcaf5955b27e037449e895d517f419ec3030c0d0d0c593cb4616a02d7832ecbf295f41c6e3914b060cca19782e1470c896f1c3c5bd4bfe068f14b83a30bfe97b728e85318a5b8ccc2fea5fb456b8cce⟩,
⟨718,0x6b274de0fe07883641a00b004c02000c2057,42,0x6d40dbb198837f45820a7514e41b5835202ce1d185ff470c8e1e280a5018bdb97ab09e454706c58d8c1b0833c0b7716f52ff82b5cafa0e371c8a5830a631474199852dc6670ccb19783a44bfa97ed⟩,
⟨1266,0x1bd7cdd09284620fd07c83c41d00e106e03601920b004c02000fe06e02f01600ae020,17,0x28e07c207f82a311960a305f50bdb0d1e297a58ecb7a8ad7298c52dcbab82ff⟩,
⟨6143,0x35921f808003e41e20ef07083601920b8,9,0x15eb2baa547ca3315f41c6e3914b0617ed⟩,
⟨6144,0x6f5f4df9ba12508c43e010007883a01c20b8058026012007f03081600a203f,16,0xbc44ad81610a890a2c5f501f0844b18ce5f94bab82ff2fae283056b94b7⟩,
⟨511,0x3593a6fcdd08c41fc0f107783401920b004c02000fa06102c015c07e020,46,0x95b0a8909de14600ff82ba20c85404aea954c17f41818606868630002830b1d96bc2ff82b5cbf28cbc1d225fd4bab82ff2ecc4658bdb14052f525ed4bff82ce199651d0a6314b7199c57d06660e371c8a5830bf697d7⟩,
⟨6144,0x8c01600ae0410100064014008,2,0xff0546⟩,
⟨1266,0x1ac9d37e6e84620fe07883bc1b80d006482c013008003081600ae020,77,0x10ee256c4aa01c504ef2ffc600024d85942c825a485e2837b16a00ae888e060618ce2fe861f906429982c10573155b2a0236ec6e18da8147c33105b084df1bfa29d853a8a7203fe3a30279163b2c9e5a80b7716f52ff832ec56b97e5199432f074897f52e500bfc70f1766232c5ed870c94052f525ed4bff82ce199651d0a6314b7199c57d06660e371c8a5830bf697d7⟩,
⟨1266,0xd64e9bf37423107f03c41de0dc068032416009804001840ae020,30,0x97f92e716421878544863a0a3029a42b104f22dea5ff065d8ad719943a44bfa97ed2eae3878bc997b62ffe0b386659474298c52dc6670ccc⟩,
⟨511,0x6b274df9ba11883f81e20ef068032416009804001840ae020,58,0x30f112e0a30453c75c856229983fe40ff863a151653ac53a8dad198837f46d08d0b1d182c006c295a92b50551c94c8d1c09e45bd4bfe0cbb199a2b5cbf28cca19783a44bfa972e1c3c5d78bd91766280a5ea4bda97ff059c332ca3a14c6296e3338afa0ccc1c6e3914b0617ed⟩,
⟨511,0x3593a6f11883f81e20ef068032416009804001840ae020,42,0x48c10b81e024f44a2a94df29d63fe8751094121c407fca0297a92ecc5d64bda97b32f645ffc4b78e1e2dea5ff056b95f41c6e3914b0614c628e83330a5b8cce2b06332874897f52fda332c167174c⟩,
⟨1266,0xf006702000e106e036c1b00d006082f013a094,4,0x25344bfc8db92af⟩,
⟨2697,0x6b240c20570100064014008,10,0xff05460ac458ecbfe17f52fda32ec56b8cce⟩,
⟨511,0x1ac9d3788c41fc0f1068032416009804001840ae020,64,0x114228b432c096312a42504beb80dd151213c800b95471d320ae8a6f8a5c20c8533074615021ca847a0a4f94bd2a3e5148acc13722bba4658bc997b42eca5d68a2e97aa2f5050180ff96482cf65bd4bfe0ad72be838dc722960c298c51d066614b7199c560c6650ccb19783a44bfa97ed059c5ca0b7f82ff⟩,
⟨2697,0x337419007083241600980438184082021,9,0xf2e1e540f8428b06ae2fae1bcc2038530⟩,
⟨6143,0x1ac9d4ee6ec3800f907883bc1c20d8068032416008003f81840ae021,35,0x2c0085d90be1b42370ca1d86f52f5233104a097b52f6429d44b797ff1c3c57d0a6314740dd41b586fe8a720d4852dc56b8cce19785bd4bfe17f52fda38dc722960c⟩,
⟨511,0xd64e9bc4620fe07883401920b004c02000c2057,42,0x27912c20d5847a0a4f83e12b305e4cbda118028ba5ea8bd414062ffe2a2475104070dd41bcc0ff8ccd15ae5f94afa0e371c8a5830a631474199852dc6670cca1d225fd4bf68ccb059c5c44b941757⟩,
⟨2697,0xd6487e02000f907783a01b00b8,6,0xaf595d52b325198bf6960c⟩,
⟨3358,0x6b274df9ba11883f81e20ef06e034016009804001840ae020,65,0x12e707144bfc7a712af1d440dec61f84ef17c42fe8aad8606181a57545b0867b05da29707460d1e2d405bd456b97e52b06332866597112e985d00bab851805980bfcbeb8e1e2f665e4cbdb06860d1e5014bd497b515120b38a3a14c6296e3338afa0ccc1c6e3914b060cbc1d222e645c281ff2d785ff0bfa97ed⟩,
⟨3358,0x3593a6fcdd08c41fc0f1077834016009804001840ae020,27,0x347068f06860d1e5014bd497b515125af0bfe15f41c6e3914b0614c628e83330a5b8cce19783a44bfa97ed059c2e645c281ff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨221,0x1ac9d37e6e84620fe078834016009804001840ae020,63,0x3ca08c1836001ba0c50069860600303a882778be209e4551c5fd0ae614b836846e88e8c161c47a0a4f8e522baa52f4a3494662f265ed0bd517a72f50501868f17d30a2c5f5cb2416ee2ff85fd456b97e52be838dc722960c2fda5318a3a0ccc296e3338ac18cca19960b38b88972805982e140ff82ff⟩,
⟨1266,0x1ac910e87f03e00fd07c83c41b80db068030416008a,9,0x1485217c5304afa0e371c8a5830bf694c6⟩,
⟨749,0x1ac9d3788c41fc0f1077834016009804001840ae020,53,0x289052036b41d58b610cf618181768a5c1d1813c8343068f280a5ea4bdf97b52f665ec86c28a8917305a30b5e17fc15ae5f94afa0e371c8a5830a631474199852dc6670cca199632f074897f52fda0b38ba6174017320b305c281ff05fe4388bed80dd⟩,
⟨221,0xd64e9bc4620fe078834016009804001840ae020,45,0xbfa2a8e2b9833809631d1839486d68941297a51a4a3314522f7e5ed0bd397a8280c0bb475117db21c40374b7717fc15ae5f94afa0e371c8a5830a631474199852dc6670cca1d225fd4bf68ccb059c5d005c281ff⟩,
⟨749,0xd64e6e833c19008003c41c20db06c0340130087030815c042018,24,0x216c5e4c7a812d625b64bfc1f092c21f8e4b9c28b06ad2ffc1ab8beb8ccd296e1bcc37504070be6188c56b8cce⟩,
⟨221,0x6b274de23107f03c41a00b004c02000c2057,39,0x57549991372214250180a80b9805da005c751069b0d3e1ba837980dd05982e645c281ff05fe5cb8b888ad72fca57d071b8e452c185318a3a0ccc296e33386650e912fea5fb466582ce⟩,
⟨221,0x3593a6f07f03c41a00b004c02000c2057,16,0x15125018bdb97ab01ba0b38afa0e371c8a5830bf694c628e83330a5b8cce⟩,
⟨511,0x353b9bacd188c42fc0e106082dc10007f037015c07c037,13,0xea21f924b6486c92d40c3c19046920c3f14ea25784cd972e⟩,
⟨718,0x1bd7d4ee6e839c0ee07083641a00c105082600fe05701f00dc040018,17,0xc3916cc0e8c25f83660996190461f861e09e04c3c96a11832c9e266c6780518⟩,
⟨749,0xdebea773759a3070837c1b607602c015c092037,8,0x97e2d482658c3f0c3c55609738d24⟩,
⟨1266,0x334811c04e02600b804d01e008003a005,3,0xc5004180d6⟩,
⟨511,0x1ac9d37e6e84620fe07883641a00b004c02000ae020,59,0x190430f04bf21b207940fa8018000013c82fc84ef17f44b0caa38d1c1ac40bb416717932ee85ea8bd314061c3c07fcbe985160a300b1cb2416f52ff85f94afa0e371c8a5830a6314b7199450d44cd8963129035cc06e8ad7199c3a44bfa97ed2e5c0bfc6780b852a38333066597d7⟩,
⟨511,0xd64e9bf37423107f03c41b20d00580260100057,21,0x6b7216e4f9496c943b1d441bd437501ff15ae5318a3a0ccc296e332ca1a8d7301ba3338b889757⟩,
⟨718,0x1a6fcdd88c41f20e807282c0092037,7,0x4cc80af89911b7a005c75110e2⟩,
⟨749,0x353a17e07883bc1ce08003f815c07c037,4,0x187e2578aad8e1e⟩,
⟨511,0x6b274de23107f03c41b20d00580260100057,50,0x51688a1189205407460c3f209e51508000f1b2f684d38bd417a6280c0bb47ef14562baa0b3800b8ea221c407fc5c2951c2dea5ff0bf295f41c6e3914b0614c6199852dc665943512a4266c4b189481ae6037456b8cce1d225fd4bf69740⟩,
⟨511,0x3593a6f11883f81e20d00580260100057,72,0xf221cc498b84a614502724a138900147c46fc31013ee1d184d049ea95e409bc190461f948e23b0370caea8a7c14ea257859092af25a80bb470f0d5e280a5018bc997a92f6c5ed4bd9945203fe5d00b3796f52ff83334bf295f4298c51d066614b72b063328665943512a4266c4b18e911bfa25c44a40d7301ba2b5c66717f52fda38dc722960c⟩,
⟨1648,0x6b242000f907a03a016e0b005201600ae04901b8080032016,13,0x2f413900aa817e0239058e58ecbfe17f52fda254856b8cce⟩,
⟨1266,0x1ac9cdd07802000f907a03a01c20de06d83401900be058029013008003e81d80d806703001600ae04d02480f803c016,33,0x1f10000129827908ff09de2c109618d1c1ac40c0096a17d30c3c145828c06700dde5f5cb24166f2ddc5ff0bfa97ed296e50d44a909481ae6297056b8cce⟩,
⟨1648,0x8c02000fa07c83d01e40e8073036c1b20bc05d82e016e0b00548290130037,12,0x243c4a00b9e126b13904c589a409d113962738a3897b7⟩,
⟨221,0x1ac9d3783f81e20d00580260100057,69,0x2d811421e50338148014504ed418084f213a22fe8a3893ee147c4d049ea93fb2bc83a0026f06411a4830fc5c28e8c1b86575453e0a7512bc547067817fd1c320bb470f1452280a5018bdb97ab2f2807fc6fe8963133625c4a1a89481ae60374b7a97fc15ae5f94afa0e371c8a5830a631474199852dc6670cca1d225fd4bf68ccb⟩,
⟨511,0x1babcd209283380e104c024010006102f01600a004d024811803000a,20,0x21ac527000c04ef1d1805d82fe8c0d05001a18148040707c25f4c28b168c2d785ff056b94b7⟩,
⟨511,0x1ac9d3788c41d00e106402e016009804802000c205e02b814009a046,24,0x1de01e5015d07eb050005fc0bb00171d44438870717d703fe0b3017f97402e505a30bfe17f52fda33385cc8b85⟩,
⟨511,0x1ac9d3784001f20e807083441900b004c024010006102f015c09a046,23,0x36845730dd11d182c3872915d5297a51a4a3317b703fe361cb0616ee2ff85fd4bf68ad728e852dc6670c7b⟩,
⟨749,0x4621e008003841b60d806082dc13e060,8,0x1f8e3a886a890d925b24b50973972e⟩,
⟨1264,0x66e823c09e04c02400ae04f02080f806e018,5,0x6240c3c13c0beb8518⟩,
⟨88,0x6b274de23107883b81ce0e106d834416009803b01a80ca06002f015c07c02e,48,0xb00a543f587941de03c7000b8ea221c413c017697932f6c5ed4a29055419e00ba417f97402c9e5a30bfe17f519762b5cafa0e371c8a5830bf694c628e852dc63d91b116a430fcaaa17e5170a543c4a41456286a35cc6670ccc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨221,0xd64e9bc1fc0f10580260100057,71,0x17f8bff04c509960c045821274097e0ba47460e522ac0557c6780e1928b051c4a29140c2a5e5edcbd5976d00b051586d08dc31d0021306278e1e14ee37f44af0963133625c4a1a89481ae607fc5a90c49187e2e145fd15542a1e46c4aa18c7b01ba332c74896ee2dea5ff0bfa8ad72fca57d071b8e452c185fb4a631474199852dc6670cca⟩,
⟨745,0xd6489283e20ff07c83c41b60b7,24,0x2872575493415e4293e50b4a2c147125245ed0be217b82f505e98afa0e371c8a5830bf694c628e85164a2214b7⟩,
⟨749,0x6b2753a0ff07c83c41c00db06802c0100057,22,0xbda14712ea8579037a95dc0d205018174944428b250d4ae395f41c6e3914b0617ed298c51d0a5b8cce⟩,
⟨1266,0xdd5e6901820bd04c01840ba018,5,0x60609de3a3095b149c⟩,
⟨1364,0x3593a6fcdd08c41e20ef06c834016009804001840ae020,52,0x21cc44142778bfa0714181860692dc1d184bc49fb04f207460dec3430b52189030fcaae95dc1c3c5a80b5e15f41c6e3914b0614c628e852dcb88975719e0362c2788d842fae0b305c2951c05fe0bb406e8cca19985f9456b8cce2c905ff0bfa97ed⟩,
⟨1648,0x1babd4ee6904621f108003c41d00e506e03501a00c805e02e81600ae04c01840ba018,15,0x43d888984ef214442dcaa6060617c42fe87460c0e27ec5e98bdf97a7⟩,
⟨1648,0xd64ea773482310f883fc1f20f106f03701b60d006403041600a004c01840ba018,31,0x13bc8db860623d03a30a3895ae253a57b4ade15d50ce04faca4092f109e45fd4afa0e371c8a5830bf694c628e8560cb9417572f885e98bda17a8⟩,
⟨1265,0x1ac9d37e6e84620f106c834016009804001840ae020,47,0x4a747e394a41d444b70618061e187e190062406860ce05f10bba17a6280c155027896482d785ff0bfa8ad72be838dc722960c2fda5318a5b8cce2b565cb8beb8cf01b08362c28c02cc170a547017680dd19943330bf282ff⟩,
⟨1265,0xd64e9bf37423107883641a00b004c02000c2057,24,0x24ce4b70bff06ad0d5c188c2f984f105982e14a8e0ad7298c51d0a5b8cce2b560bb466617e51994037417f97d7⟩,
⟨1364,0x1ac9d3787001fe0f907883841b00d005802000c2057,44,0x1d7253307fd0b8517321a185ff0c480de830fc60694eb27aa55749f90e8c280a5018a0417a92ecc5d785fd15d52f6a5eccbd913f5280051acb5e17fc2fea3334bf295f41c6e3914b0617ed298c51d0a5b8cce⟩,
⟨1648,0x66ec3801b607f83e41c20c1058028010e036,7,0x50a849492ee288851644a09474⟩,
⟨1265,0x3593a6f11883c41a00b004c02000c2057,43,0x4d088508fe80f285ea00a38c71280c36b4aee02ce0ce0005c75117db21c42e14278951c1b0833c02aa17572e985a30bfe17f52f9c57d071b8e452c185fb4a631474296e3338ad582ed19985f9466500dd⟩,
⟨761,0x1ac9d3783c41a00b004c02000c2057,78,0x3a3071f02fe250400017fe03ac0be435206230be614c025f92741b420dec5a8068628b2395074008ff142a342c5a90c4828e22e145ff0d0d14a6303452e152f187e57906de951c1b1633c05fd0e191d185574aee0e1e28d64ffca029407280c5edcbd5976d09e259bcb4616a02d785bb8bfe17f515ae57d071b8e452c185fb4a631474296e3338ad582ed19985f9466500dd⟩,
⟨761,0xd64e9bc1e20d00580260100057,60,0x9de0b2cbeb8cf0255e460c8710f230bfc35a86b110b71a1a5e4c17f95aa290c3a00bdb17b7286c51c4af20bfa27aa386474613f22bb84ffca029407280c0ba4a22145912a450d44a40d7305f256ac176963b2ff85fd456b97e52be838dc722960c2fda5318a3a0ccc296e333866500dd⟩,
⟨1265,0xd4e85802000ff07b03c41c00d906a034417c09804001840ae020,9,0x17c42efc32f4911068a0d1a33c06668c7b⟩,
⟨1364,0xd64e9bc1fe0f907883801b60d104c02000ae020,36,0x298256b8746068e170a2e643450cbd2f7e5f10bd997b228d613c468e06852d785ff0bfa97e52be838dc722960c2fda5318a3a158318f635bca2c9444286a571ca5b8cce⟩,
⟨1364,0xd64e9bc1e20e00580260100057,33,0xcb51d184888678145828d65edcbc186e30aa85164a1a95c71ade5af0bfe17f5199a5f94afa0e371c8a5830bf694c628e83330a5b8cce2b06332806e82f9⟩,
⟨511,0xd64e9bc2000f907403841a20c80580260120080030815c09e04d,4,0x189007fc5a90b85⟩,
⟨1648,0x359210007f83e41ec0f106f03501a20cc06402f817a0b8,18,0x99195dc2ad6534ca5197592f885ed4bd997b228e24ce8a4f95f41c6e3914b0617ed⟩,
⟨1659,0xd64e9bc4620f10580260100057,52,0xc6413c030f02ce2bb8528cbe217b228d64c2896a12ee0a300b1c37a82ff2eae593cbfe17f515ae2e144a4067028885164a1a8d7303fe30fcaaa0bfa2fca46c4afa0e371c8a5830bf6950f2a8656ac2aa02f901ba560c6651474298c52dc6670ccc⟩,
⟨221,0x6b274de0f10580260100057,34,0xaee15e4294651c4be497b70cf65110a2c94351ae607fc61f8bfa2aa8543c8d895432b56155017c80dd19945f94afa0e371c8a5830bf694c628e83330a5b8cce⟩,
⟨511,0xd6489281f20f10700340160081,25,0x17b528e25164a0416141d2250d432e8b092b8e35bcbfa95f41c6e3914b0617ed298c51d04608a7f0d6a2838a5b8ad7⟩,
⟨761,0x1ac9d4e83f41f20f106e034016e0b003f81d80ae03e,28,0x1d0029cca608c492f7e30fcbd9955b2ffa3878aea9405280c4fd89f996f52ff85fd4afa0e371c8a5830bf694c628e85270a5b8cce⟩,
⟨761,0x1ac9d4e83e41e20d005802040fe057,19,0x55d8ac215a905f2266ca1a89481d1835cc58c0b092fea5fb46668a7f15ae52dc0ff8cce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1364,0x1ac907f83f41f20f10708340160057,21,0x148e2bda560ca3894702f4e5ed4a0394082938585066695f41c6e3914b0617ed298c51d0a5b8cce⟩,
⟨1659,0xcdd04781c20c105082600ae04f02080f806e018,3,0x13c096a1183⟩,
⟨1677,0xd64e9bc1e20da06802c0130057,66,0x86490b709e0520097512ee1ac219ec16702c7170a30fca66955d27e45d98baf140629d64f54aea97b52f6451c017f97572e224fdca0014602b102740a30959b2aec593cbfe0ccd2be838dc722960c298c51d04a41459288850d46b9865d0aa807fc35a88c1141c29fc56b94b7199c3a4417c80dd19985f94bfa97ed⟩,
⟨761,0x6b274de0f106802c0130057,60,0x59619ec67812af230643887918d6a1ac442dcbc982ff2b545218bdb17b7286c194061f95e427aa55749f915dc280a5018ad582e90d1a5110a1a89481ae619742aa0e9105f207fcb1d964f2ff85fd4bf295f41c6e3914b0617ed298c51d066608c114fe297435a8a0e01ba52dc56b8cce⟩,
⟨1364,0x669033811006e03041780a104c025009a0490180080038018,5,0x669219645ec2778516⟩,
⟨1364,0x1ac9d3783c41c00da06c82c0130057,72,0x1e383bc03ca0ea205b0438870717d70aa85770aea82c70bfa524c5c286872b004798a8d8cf02c5c5af0bfe0c7b2f6a5ca0ba002ff25e45d5cbdb949c28e832f4be217b22888516417c8e9117f452e4abb0ccd2f7e5ecc3281614161257d071b8e452c1850d44a415c714ba19746b786b52fea5fb44608a0e14fe037456b94c6199852dc66717e5⟩,
⟨1677,0x6b2445221d0fe06802000ff07e83d01e20ef07403801aa0d10648304142098,16,0x21ae42888ac132329104b00a6d949a29804fc8aee156b2fda5830a4e11a7⟩,
⟨1677,0x1ac9d3783c41c00da06482c0130057,53,0xff81d44575486b95e1259c5030a20868d2a180be4a2217342f145ec8bdf97b32f525ed497917572f6e1940b0a15f41c6e3914b0614351290571c52e94c61d222c24a4e065d1ade1ad4bfa97ed1182283853f80dd15ae51d066614b7199c55d86668554⟩,
⟨1364,0xd64e9bc1e20e006d02c0130057,67,0x540850801821c45f4cbeb84ee09de47808f091c629a830382fe8d1c0d0e2e641638b850d1a15505fd14b92aec5af0bfe0ccd18f6527017f97b72eb25efcbd98cbd2f885ec832816140cba29fcafa0e371c8a583035a8948141c230452e944428b250d4ae382f91d222c246b780dd15ae5fd4bf694c6199852dc66717e5⟩,
⟨1364,0x6b274de0f107002c0130057,35,0x5304a2115ae0aa85efcbe217b32f641940a2216141d2250d44a4065d1612571c6b797f52be838dc722960c2fda531866608c114fe297435a8a0e01ba52dc56b8cce⟩,
⟨1677,0xd64e9bc1fc0f106d02c0130057,67,0x3c7077807941d4419ec86e92fb1ce45154bdc156b1d00575416c02c72f6a5ec8a6014c129260bfc72f94502b0851bca30959b2aec593cbfe0ccd1cda57d071b8e452c185318a3a08c10d6a2e14a8794352c283330a4e0e8c163029c04cd89481ae62c246248e91187e55502aa02f92fca29fc06e8ad7296e3338bfa97ed⟩,
⟨1678,0x1bd70e004001c20d906883041780b805b82c013009003b01780ae04f026812408203e01b80c0040018,14,0x33490e20a2c13c030f92d909964bc425f930a19e058b8b278b52⟩,
⟨88,0xd64e9bc4620fe07882c0130057,63,0x213053980582ad63a006d6948e29805304a4997b31cbe514834702c705fe5bd4bfe0ccd1cda51d046086b523622fe8aa18b852a1e58506fe8a70133625206248c3f2aa80be4bf28a7f2b0650f8ad4868d0aa850d46b98b0929383a3058c0e9115ae0374bfa94c6296e3338afa0e371c8a5830bf68ccc⟩,
⟨88,0x6b274de0fe07882c0130057,32,0x26142718a2917b700b050f8ad4868d29385850a1a89481d1835cc58c0b091d225fd456b95f41c6e3914b0617ed298c51d066614b7199c037417c8554⟩,
⟨1677,0x35939d112506a03100ff07c83c41c20d806a83441600980408184092046,49,0x2b8051241288f08da11d3447186e88e041e465350aea90b92bc24faca4e14c025f219746738d881b065a30bfe17f5118229fc35a8a0e15ae31ecaa191b12a1e397c73695882f645d64bd9946b28e857d071b8e452c185fb4a6314b7⟩,
⟨1677,0x6b274de0f106d02c0130057,51,0x520073892f81d004c30a5314a327e85110a2c9435197e35cc34697d60a305f10bdc02c72f640bfcb7f946b2b1051bca30959b2aec3334afa0e371c8a5830bf694c628e8333035a80dd15ae52dc6670b52187e5550bf28b852a1e155017c8058⟩,
⟨1678,0x1b2312503fc1f20f1070836c1a206101f00e0060020,13,0x14c11cbe56b8b0a065d1b10361cbfa8ad71cda5318a3a14b7⟩,
⟨1679,0x35921c108003fc1f20f6078837817c0b8,13,0x15e42bb851c4a5197b42f885d50ba915f41c6e3914b0617ed⟩,
⟨88,0x3593a6f07882c0130057,55,0xb3833d95d5058e50e4be217b805fe56b8a4317b22f6e5284a35930a25dc1a3c338144428b250d44a40d730d1c56acac1868d00b030fc5c295542a1e550c2aa02f9141c1ad453f88c101ba51d0a6315f419985f9471b8e452c18593cbfe17f52fda2b5ca5b8cce⟩,
⟨221,0xd6483c41c00d005802600f2057,45,0x13461ba23f686df0ea2199e383c87197d60a30116837a97a82f565d54a0394082c1858ec65d8058286e25cc66a8de4133051104b814b7286a124c4ff8cb913345b84bfe17f52fda25484a415c7160e2b5c6670d6f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨761,0xd6488c41e20e005802600f2057,43,0x4cc86d693161fb437f47510ccf1c1e438cbeb051808b41b8cba00e371c8a5830b1d8cbb00b050dca1a94b719aa37904cc04931b7427fc65c899a2dc25ff0bfa97ed12a42520ae38b0715ae33386b780dd⟩,
⟨1364,0x3593a6e0fe03c41c009803c815c0a0020,34,0x6fe8dad1c1e524cbeb0d1c0a301a1422d0e371c8a5830b1d96bc19aa52704b994b7092636e84ff8cb913345b84bfe17f52fda25484a415c7160e2b5c6670d6f⟩,
⟨221,0x6b241e20e005802600f2057,30,0x8540ccf0d861bd437386ea0aa85f0c17c8c7b01ba511066a8970160e32e4b0617f52fda32ec56b97da00b035bc4a41437286a571ca5b8cce⟩,
⟨761,0x1ac9d37038015009802b80e8062020,15,0x19c84de97d611402288b06163b2ff85fd4bf68ad71ade2520ae38cce⟩,
⟨1364,0x44a0f907b83c81d00b805b82c0152037,3,0x4d18a2b09cb⟩,
⟨1364,0x1ac90f883e41e20c105b82c0152037,18,0x9ad15d5262e57909a114710aa850dcafa0e371c8a5830bf694c62e805eacbda17a8⟩,
⟨1364,0x1ac907883801a00b004c01fc0ae020,40,0x5f228b432e8e8c27e6347034896bc00b0254865e099b12c633c0a2917b42f501550a030e1e12de35bc0ff8ad72dea5ff0bfa95f41c6e3914b0614c61ccc0374bf694351290571ca5b8cce⟩,
⟨1364,0xd6483c41c00d005802600fe057,31,0x4b7435706f50aa85d5cbd594061c3c25bcb7a97fc2fea2b5cbed00581ade2520a1b94352b8e57d071b8e452c185318a5b81ff1ccc0374bf68cce⟩,
⟨1648,0xd64ea701c00c802b808003200a,13,0x1a170803b8163963b2ff85fd4bf68ad71ade2520ae38cce⟩,
⟨321,0xd64ea734dc23107c83a01c00c805802b81580a404c01900ae020,25,0x791028236848508b840030383c87197dd2fa65f5828b05180ce05988bfe17f52fda5f8818117d72fb42520ae38cce⟩,
⟨1677,0x359223107883801b40d005802600ae020,43,0x3ae4a660ff92a360504a758dbd26824f54aae93f22bb81a40a0294062f525d98baf17b52f6451c4ac41576199a0160a1b95f41c6e3914b0614c6296e07fca2c8e910aa85fd4a1a95c7199c399806e97ed⟩,
⟨1678,0x69b845211806481840b005701c00dc040019,7,0x3a801e70017051c03b80ff0302⟩,
⟨1680,0x8741fe0db06082ec16e09a,4,0x284e49a0a401444⟩,
⟨511,0x1ac911883c41c00d005802600ae020,50,0x34705620a305f589d8069025245f10bda97b228e20504af20dbd26824f549f915dc280a501817482ed0d1a58ecbfe0cbb00b035bc4a9094815ae50dcafa0e371c8a5830a6301ff28b2399806e94441d221550bfa97ed296e50d4ae38cce⟩,
⟨745,0x359223008003fc1f20f607883401700b0,11,0x5790aee1471280c5edcbd595f41c6e3914b0617ed⟩,
⟨511,0x6b241e20e006802c0130057,18,0x37a81ff2eae0ba4a2214591d221550bfa9437286a571ca630e6601ba5fb4a5b8cce⟩,
⟨745,0xd6483c41c00b004c01fc0ae020,65,0xfef17080be45fd0c0d145a551032e8e8c2818530475190e32fba5ea4bdf97402fa65f58bda97b32f6e145828c14521d0015885cc8cf01a38387853b868a0d0a25bc4b1899b19782c24b5e16f52ff85fd465d97d72fb401606b7943512a42520ae38ad72be838dc722960c298c399806e97ed296e333863d81ff⟩,
⟨749,0xd6487001e20ef07003681b20b004c02000ae020,57,0x12a90c3c13bc28c12f20ce04ce865e864026461a28a73951b19e00c08beb97da00b05110bda97c42f64181874614c02f7e5ecca3895f41c6e3914a2c9437286a571cab595e42bb83a44174960c1a38531873300dd296e33383428c7b03fe5af0bfe17f52fda35bcabb0ccd⟩,
⟨321,0x6b244620f107783801b40b004c02000ae020,60,0x21e6441027784f2028219c08b00bfa29c6536c991933f05da55d866683022fae5f6802c17572aaa4fc86de97b42ef65ed460686061d185300bdf97b328e257d071b8e4528b250dca1a95c72ad65790aee0e9105d2583068e14c61ccc0374a5b8cce0d0a31ec0ff96bc2ff85fd4bf68d6f⟩,
⟨749,0x3757a6e114876038010007f83801b20d406082e016009804001840ae05001c00dc04001c,18,0x95492f20c3c190027784f20a301a28347122219e058ec66697d72fb41a14b5e17fc⟩,
⟨761,0xd64e9b84520e0064815c040019,13,0x68e0ac458ecbfe17f52fda32ec6b789521290571c56b8cce⟩,
⟨761,0x35920f407883801b00ce06482c013005d02b813004001c,44,0x9e02f4c31917e30c3c5f7495492f82fac13bc279051805f254288d3964f2ff82b5cbeb97da00b035bc4a401ff28885ed4a3895f41c6e3914b0614591d220ba4bfa9437286a571ca630e6601ba5fb4a5b8cce⟩,
⟨1264,0x35921fe08003fc1ec0f1070034419008002b808003200a,16,0x197a1a2833805622d785ff0bfa97ed197635bc63d9444296e50d4ae38cce⟩,
⟨321,0x359223107883bc1c00b004c02000ae020,70,0x88990f422c042888bd93b021c64be0beb04ef09e4146027802f905da1a409491583028218186068e8c29805e08bbd97bf2f885ed8bda97b32f6451c4af213f22bb85554ab583022fae5f6802c095212902b5ca1b95f41c6e3914b0614c628b2399806e94441d220ba4a5b94352b8e333868e068518f607fc6b796bc2ff85fd4bf69757⟩,
⟨749,0xd64e9b84620e0064815c040019,19,0x3a881e70017051c03b80ff05622c765ff0bfa97ed19760c086b789521290571c56b8cce⟩,
⟨761,0x6b274dc23107883801a20c904c02000ae020,37,0x7c04261ff820d8418051e0ffc3cb0fef00303a8c87183e12fa65f5828b051805da469cb1716622cf65ff0bfa97ed15ae52dc18117d72fb435bc4a414352b8e333863d9740⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1051,0x3593a6e0d403fc1f20f107003441900b0040015c040019,33,0x133820945ed03bc17c6002e0ae827800ee03fc0b142b1163b2ff85fd465d83021ade25484a40ad7286e57d071b8e452c185fb4a6314b728b250d4ae38cce⟩,
⟨327,0x35922310fc03c41c00b004c02000ae020,51,0x2e100a384f11b5a1e58ac415e4214233c0a38933828d65a30b5e17fc1ade50dcafa14c618f65164a2214b7286a571c66717dd0030438cbe985162fae5f686fe8e0f2fac146020d82f92e803a4417497f503fe399806e97ed00b038dc722960c⟩,
⟨321,0x1ac911883c41c00b004c02000ae020,66,0x8dc91e01d1813bc606810f17f42e10ac40b9919e055d834515442b583490a0614a3294c5ea4bdf97c42f6a5eccbd901470030438cbee97d32fac145828c041b05f20504ba01648199a2b5cbeb97da00b057d071b8e452c185318a2c8e6601ba511074882e9296e50d4ae38cce0d0a31ec0ff8d6f2d785ff0bfa97ed⟩,
⟨321,0xd6483c41c00b004c02000ae020,34,0xa518d242bb81a28af20cf028e251acbe497b702825af0bfe0d6f286e57d071b8e452c18531863d81ff28b2399806e94441d220ba4bfa97ed296e50d4ae38cce⟩,
⟨327,0x3593a6e11888741fe0f907883801a20c904c015c060020,33,0xff82bd4370c05607961fde37f400c0ea31c1e438c1f097d32fac145828c02ed234e38dc722960c2cc45ff0bfa97ed296e5f5cbed0948286a571c6671740⟩,
⟨749,0x3593a6e0ff04001fe0f607883801a20c8050815c040019,29,0x36703900edc65e8000051c19c024c04c501dc07f82b1163b2c9e5ff0bfa97ed19765f681810d6f12a4252056b9444296e50d4ae38cce⟩,
⟨761,0x35920ff07e83e41e20ef06882dc114057,29,0x132129d04288abb148828845268a6013f22bb855ac66694442c285270be217b22f7e5ecca2c14c6296e3338a2c95f41c6e3914b0617ed⟩,
⟨321,0x6b241e20e005802600ae020,60,0x1fae3f7885c95d52b705784a53140c05f23a8c87197d32fac145828c02ed028e4bc8bd497bf2f885d5cbda17b52f665ec8bdb94582938585032e8a7f11820504a2214591d220ba4bfa97d72fb401606b7895212902b5ca1b94352b8e57d071b8e452c18531873300dd2fda52dc66701ff⟩,
⟨221,0x35920f107002c0130057,26,0x8d383e10d3a4b7428b06ae0dce14c0203814103fe531873300dd286a2520ae38d6f2fda583056b94b7199c5f5cbed0058⟩,
⟨321,0x1ac907f03e01e20e106802c00c2057,40,0x1bfe37f46600dad1d00524ca4b17bf2b085e9cabb0cc2293833047460dba1ca437904f30cc7196e3a4471b96e12ff85fd466694c2296e28346c90cb9160e2b5c6670e332fe85fb4b060e45⟩,
⟨327,0x1bd704001e40b005701c00dc040019,6,0x24989ff08b42668b1d96e1⟩,
⟨511,0xd6483fc1e20e807283841a00b004001e40b0057,15,0x5610abb13f6140052705768dbd2fda391466694c2296e283456b8cce⟩,
⟨745,0x1ac9d3708c41d00e106802d8160079030815c040019,28,0x200e0f8475117d41de04e281f297d60eb6250814702ba028e07f8162963b2ff85fd4bf694b70604283465c8b0715ae3338b889740⟩,
⟨745,0x3593a6e11883a01c20d005b02c013007903301840ae020,17,0x9ff133436f84a10e0f2fac146017496e12ff85fd4bf68a0d19722c1c56b8cce⟩,
⟨745,0xd6488c41fe0f1074034016009803c81840ae020,28,0x28725200a4e12ee1b0c528ca2b944405d25d5c02c0dd12baa5ee0be217a6280c57700ff8b0715ae32e4bf6960c29840374a5b8cce⟩,
⟨745,0x6b241fe0f1074034016009803c81840ae020,14,0xbd582e9280c57700ff97ed2c18530806e94b719722c1c56b8cce⟩,
⟨321,0x1ac907c03c41a00b004c01840ae020,27,0x45400b97d60eea380c6678a03275237901748141160e32e4b1d97fc2fea32ec02c00dd141a38ccbfa17ed2c18391456b8cce⟩,
⟨745,0xd64e9bb3a397612508c445a0f107403841b00c905801e40d4060,24,0x1641fa81f08796232c3f9cb3117fc2fea5fb456b94b71aca25206b997401bfa38dc722960c1d460060be990e3⟩,
⟨749,0x1ac90fe04001f40f1072830410007903b01bc0d4038,8,0x293252705040dc71b4236f4bfa97ed⟩,
⟨749,0x1ac913388c41fc0f107403401700b004c02000f2057,64,0x9de01ec95780251fa0125015d10b807c23f44778136c1ed02d283cb09e8025405146dd0dad2baa0bb4bdf97a700303a8c87194062fa65f587400e1e0a2c146053b8a690abe32e06fe896312dc25c47488e371c8a5830b7096f52ff85fd4bf697d72fb40160a6100dd296e283456b8cce286a26684a41740⟩,
⟨511,0x1ac907f83c41d00d0058026010007902c015c06e020,22,0x7078dfd2fac36b428c0dba03fe051c4ff8e371c8a5830b7097fc2fea5fb402c00dd141a2b5c667099a⟩,
⟨745,0x3593a6ece8e5d849423107f83c41d00e106c03401920b004001e40ec060,23,0x2820a0387ea2f541e581748fe72fea5fb4a6114b7141a2b5c6b297401d465f4c8718dfd1c1e38dc722960c⟩,
⟨761,0x6a01d00e505c02c0152087,2,0x7e89332⟩,
⟨1051,0x1ac9d3767472ec24a07f83e01e20e8070832016e0b005402000ec037,21,0x3e1232a02c850407961bb05988bfe17f5296e283471997f42fda58307228ad71c1e0060be990e3⟩,
⟨745,0x6b244620f807883a01a00b004c02000ae020,39,0x3e0caea93371e2a0be47e88ef008360ba475190e32fa65f5828b05180abe33c00ff944405da5d00ba614b72fae5f6802c00dd1aca50d44cd09481ae605046670e332fe85fb4b060e45⟩,
⟨749,0xd91899c1fc08003c81b80ae041,9,0xa6912c625b874896f52ff85fd44a41435⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨511,0x35920f807883a01a00b004c02000ae020,72,0xbe013bc30f126b2e3e4abc97515ab284e52009a38fda1ac035a87400ea32760438c3cb0d1c14ae5f4cbeb07ea14a6297072705160a304f545040b0d1d18157c67813f22bd45770a0381ff28880bb470c8e1e280a5018bd5979405d25bb8bfe17f52fae5f6802c14c201ba52dc5068ad71aca50d44cd09481ae605046670e332fe85fb4b060e45⟩,
⟨745,0xcd204601c20c105081600ae03801b808003200a,5,0x3b909300a3826281fe⟩,
⟨745,0x3593a6e13388943f80ff07e83c41d00e1050826012007902c015c07c020,46,0x5b59351175e27c07ef14571b5a5770aea9493011e37f400c0ea31c1e438cbee83e12fa65f5833d85160a300ba471b8e452c1858ecb24164f2dc25ff0bfa97ed06045f5cbed14c2141a2b5ca1a899a12905270a5b8cce⟩,
⟨511,0x1ac907c03c41d00d005802600ae020,60,0x22603f70aee03a32172524c751836621c65624ac217d30c3c5f58abb05160a3035902af84dd197033c017492d425dc5ea0bd317552f82501ca221195281052707488e8c14fe2c5c58b01ff2c9e5ff0bfa8ccd15ae5f5cbed005829840374a5b8e332fe85fb4b060e45286a35cc0a08cce⟩,
⟨745,0x6b274dc0f807482dc15009804001c00ae037,29,0x8ad0e40214c3988dbe1bcc1e5870797d60a3023fc2af89e8132c59bcb7097fc2fea32eca5b8a0d1c665fd0bf6960c1c8a2b5c6670de4⟩,
⟨1051,0x3647a6e05402600f207502b80dc060020,13,0x6fa1b7c1e5870797d60a30116838d84932c765988bfe17f5⟩,
⟨321,0xd6483e01e20d005802600ae020,41,0x5e08d0097809200180f2c438cbe997d60a2c14602af89f90836230417493a91bc807fc4cd1435129035cc0a096622dc25ff0bfa94b71c605f5cbed0058141a38ccbfa17ed2c18391456b8cce⟩,
⟨511,0x19a208c026012005802b80e004000a,5,0x28e03fc0f8428c17d4⟩,
⟨244,0xda86c8f4dd9d108003f41e20e806e02f01600a904802000f205802b80e0040019,20,0x292636b4bdf8dba2e7803d016300181d460f8014701fe2c765ff0bfa83022faa5f5cbed10e3⟩,
⟨710,0x4001fa0f107403941b80bc05c02c0152087,4,0x2f7e5cf0a4982f9⟩,
⟨244,0x1ac907c03c41d00b004c01840ae020,66,0x4a112ee133442a8aee0e541d2227fc6638dba1b5a57541630ea32fa6145807a16e12fae5f68a610d921b063620871938a199e32eca4e0e8c181a2fe85c209da1bfa38dcaa1868613c8383ca8797dd2fac07fc8d8830200b058ecaaa00dd141a32e463d8141160e2b5c71997f42c183914b5e17fc2fea5fb4a5b8cce⟩,
⟨244,0xd6483e01e20b004c01840ae020,24,0x275203d066797d603fe2c1c65c963b2ff85fd465d830200b0283471997f42fda58307228ad7199c46c40a080dd⟩,
⟨327,0x1ac907c03c416009804001600ae020,51,0xb186d6808f00303a8c6fe83e12fa6527070790e31bc637906dd05161d185f584cb09ff028e265c0ff8e372c765920b7097fc2fea0c08beb97da00b05308a5b8a0d15ae46c4a87814101ba35944cd09481ae603d06670e332fe85fb4b060e45⟩,
⟨745,0x34dd9d109403e01900a802080dc022005,4,0x1641e586ec0e0f⟩,
⟨749,0x6b274dd9d113383f819808003c815c0a004f0268080022005,28,0x8e40178214020701160e6c19a0db013d005ec0950dbe1b42313c1768e912c5c5a64b7097fc2fea5fb45068ad7199c2520707807d⟩,
⟨1051,0xcd209282380fd07883a01ca0e105c02c01520980438060022005,6,0x163008f29382b5ca6114b7⟩,
⟨1051,0x1ac9cd209281fe0f107403941c20b0054826010e0600268060022005,21,0x12ee256c4abc277809e1d18106cbaa13462bba5830b2417fc2fea5fb456b94b71aca3f68a1a8d73⟩,
⟨1264,0x66e823c0e10608284130057027810406e018,5,0x6320c3c19ec96a0518⟩,
⟨1051,0xd64e6904940ff07883a01c20b0054828013008a0300134030011,24,0x28725200a4e12ee2154515caee15d50836359400c17bd2f923f40a61160c288850d46b997ed296e3a8cbe98516⟩,
⟨327,0xd6483e01e20b004c02000ae020,45,0x13a9083613c017682e9187e2fe85c2001821c65f741f097d32fac145828c055f174a051cb2796622ff85fd465d8ad7296e5f5cbed00581c665fd0bf6960c1c8a31ecaa191b12a1e55500a080dd129035cc07a0cce⟩,
⟨511,0xd6483e01e20b004c01600ae020,68,0xcf630fc9788b8421542ebc4f814572bb836b4aea82c627520ba404783e10a2c03bc00c0ea31bfa0b3c70790e32fba5f580ff8e372c765920b2796622dc25ff018117d72fb40160a610a0d2362543caaa014101ba35944cd094814fe52707460b1628883a4458b814715ae38ccbfa160c1c8a5fd4bf694b7286a35cc07a0cce⟩,
⟨244,0x6b241f00f105802600ae020,46,0x278041b187e2fe89d48b8405d2006087197dd07c25f4cbeb05160a30157c5d281ff1d222c5c0a389481ae603d0aaa150f2362550c0a08e332c183914bfa164f2cc45ff0bfa97ed19762b5ca5b8cce2fae5f6802c00dd⟩,
⟨321,0x69b44cc24b0a403200f406802c015c022005,11,0x11006208bdc00a203081480b842fd03338179858b⟩,
⟨327,0x3640011,4,0x8a85f8cbf397ea⟩,
⟨511,0x23003700f8064022005,6,0x10f04c107d8016c0690542⟩,
⟨710,0x23803b00f8074022005,6,0x18805e515ae17c403d80d3⟩,
⟨719,0x50018008002200b,10,0x182162e2ff85fd4bf697e82fca0c0817782ee⟩,
⟨745,0x69b02300c002c0124032005,9,0x22c0a8c2b3ca450538296e5f7403000d2⟩,
⟨145,0x668823009801b807c022005,2,0x488518⟩,
⟨749,0xcd1046013a09501b807c022005,2,0x4891da⟩,
⟨1051,0x34d814809402a00ce0580248110070005,6,0x14102dd00c41f2c3cc0071⟩,
⟨1108,0x99849617a0a7052819c07e03701b40bc05a028013c08c02d,8,0x144239d04120bc9178a2d40aa8881d⟩,
⟨1264,0x6b23536266125853819c07a03701780ba00e,7,0xdf061f0bc818d02f7073a1551⟩,
⟨1265,0xd3608701b00b7058026410e028,9,0x77a23c240acb9d97171e2c1e607c4123e⟩,
⟨1266,0xd64e9b81e20e106082c01300790308168082021,21,0x173d2e1c3da07a9079623623a8c3f50de407c25f4c57e85161c1e14c035706e7080e5f5cbed06ea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1364,0x35920b704001e40e005701f00dc03200a,29,0x165b2d8406a83b4884f039e0a4c1588da104401d186d90493094c27fc4cb08f7098a157cb1d966f2dc25ff0bfa97ed141a2b5c667099a⟩,
⟨1648,0xd6483e01e20e805802600b0057,61,0x1584292a5238be0173c268c0be4af08fda1ba236b4a4e07961b7c36c87290e8c0f7627fc4cb8996199a5b84bfe17f5298428346b2899a1d465f4c28b17d72fb41ba86fe8e0f2fac14602aa1435129035cc27900dd19761a9035a80f4296e2b5c6670e332fe85fb41810e3000b038dcb060cc6⟩,
⟨1659,0xd6482dc10007903500dc060029,8,0x1b421e903d296622dc25ff0bfa97ed⟩,
⟨1677,0x7c42000f107403041700b705802a414c021,8,0x21701bd49a297572e805e9cbd586ea⟩,
⟨1678,0x1ac908003c41de0e805c02dc1600a905301640ae021,18,0xbaa13460dea57a8a220e9114d23878b0616f52ff85fd4bf686b50d482b5ca5b8cce⟩,
⟨1648,0x6b241f00f107402c0130057,61,0x11e121d644009a28fd12e485c04b9e97532ea81bd496c861e25844ad831206b82a8646c4a03068e0d1a19c066694c20de635947ed07960cf6383c34d97d60a303a8cbe985160aa8252035206b5060438c0beb97da0dd450d46b984f201e838ccbfa17ed198c583006e8058296e2b5c65d8cce⟩,
⟨244,0x35920f807882c0130057,29,0x13a90ce01e5833d8e0f2fac14602aa1435129035cc27906a40d6a1a6c07a0e33198c32ecb0617f42fda2b5ca5b8cce1c6003741810058⟩,
⟨1266,0x35939d007882c0150098030815c06c020,41,0x170f2eaa407c9788f2e25b20c7031000d202220a6800b875b0f061de0a61147401e852dc16282ba07ca46c41f0828e03fc158865d963b2ff85fd4bf6854615ae333818100580a305f50beb00dd⟩,
⟨1364,0x35939d007403841a00b805802a413009104502200c2057,17,0x17101ea45cfc3100ef002223a8c00c0ad7199c58ecbfe17f52fda5f4cbea17d6⟩,
⟨1266,0x1ac9ce803c4160098030815c06c020,39,0x4150b9e97112e1c24f486410db21ba43702aa04f228e852dcafa00f41c6e583066302ba07ca46c41f0828e03fc158865d963b2ff85fd4bf6854615ae333818100580a305f50beb00dd⟩,
⟨1266,0xd64e7401e20b004c01840ae020,21,0x672137a13c81f0828e03fc15882a305182fa85f5865d960c15ae3338b1d97fc2fea5fb41810058⟩,
⟨1648,0x6b240c2057014808003200a,7,0xb142b10cbb2c765ff0bfa97ed⟩,
⟨1677,0xda86c8c2000f907403841920b7058028012208a,3,0x514c847151c⟩,
⟨1678,0xd64e9bb3a20f1077832015008003f81780ae03e016008003e005,34,0x5c207ca187e04b41c7039111441ff8aad85b51b86368424d83661988137c53a8e1e2c9e5988b7a97fc2fea5fb4bee8dfd1c1e38dcb060cc60f841e5856b8cce⟩,
⟨1693,0xd64e7441e20d005f82dc1600a804c024410007f02f015c040018,50,0x32c08a20bf20c401b004ef01ac3ca07a817112f565018347082b0c3c4ec09f292d928762a2cb24167b2ff85fd43e1079615ae146000c0ea32fa61458beb97da0d1a460c6fe8e0f21c60160afa0e372c18331807a14c2296e333806e97ed⟩,
⟨1677,0x35920f106802f016e0b0054026012208003f81840ae020,52,0xf3c1974347063a0c3c5ff47aa140628c25ea4bda17292eae5d54baa175225e2468c66697f528e81f0856b851800303a8cbe985162fae5f6834691831bfa383c87195f41c6e583066300f4298452dc66700dd2fda1a7465e06700f2c0c0802c04f2⟩,
⟨1677,0x1ac9078834016e0b0054026012208003f81840ae020,43,0x38782da8f2608bc20381b00fdc0c0c020818c13b009de03587461480279a4ad8a4e0a640d1a1a7465e16482dea5ff0bfa97ed00303a8cbe985160ce01e5818117d72fb4438c2790058230652dc66700dd⟩,
⟨1678,0x6c8f4dd9d107f83e41e40f107783a01c20d006082dc1600a0,13,0x12ee2eae5200bdb93b028e24f0caf215dc27e45308a3a1459⟩,
⟨1677,0xd6483c41a00b00540260122080030815c06c020,38,0xa16947112525ed0ba617a82f565018347145928883a4434691832fea530806e9474296e3338afa00f42fda38dcb060cc612843a8cbe985160ce01e5818117d72fb4438c2790058⟩,
⟨1719,0x37af9a404e026008802400c0044010005,4,0xf6009427780d6⟩,
⟨1731,0x8003e41ec0e806082f81780b7058028010e036,9,0x142d28e224a4bda17472ea85d489789474⟩,
⟨1763,0x6d43593a6ece883e41e20e807083581820b004c01840820360148080030011,41,0x17bf2f664f50b0a1458276019749f2943b15161b0c96112af256c1adca2b0b4a1b8636843a3028f057e02b820c16622ff85fd4bf683022984383c4a107c21d46049000c17d30a2c5f5cbed10e3⟩,
⟨1677,0x35920f105802a0130080030815c06c020,25,0x68d23620f8437185160ce01e586668ad7296e333806e83022fae5f68afa00f42fda37f470784f200b038dcb060cc6⟩,
⟨1763,0x6b242000f907883a01a00c105b82c01520a00488228110087,14,0x88c14051e505ea0b8810b8208a5cf4b9f973c1eaa3bc07ed1474⟩,
⟨1763,0x359210007c83c41d00d006082dc1600a90500244114088,6,0x82a173f1d443a84371960c⟩,
⟨1775,0x35920f105b82c015209804881840ae020,29,0x1fe0ac4151828702ba0dc646c48c18cbb15ae58ecbfe17f50604530806e94b7199c5f5cbed15f401e85fb471b960c198c438c2790058⟩,
⟨1780,0x35920f105802a413006102b80d8040019,50,0xa150933208a4b64988861e27025d1c26104e22e805cec22a8ef01fb40348751801807c00a3815d0afa03fc15882a30cbb15ae58ecbfe17f506045f54beb97da28e852dc66715f401e85fb471b960c198c364806e90e30dde25082790058⟩,
⟨1957,0x1b50d64899849410007c83a016e0b0054828410e036,16,0x28aa0be448c09162e805d30bd9138528a64c4459117ed2c182b5ca3a14b7⟩,
⟨2131,0x8003e41e20c105f02f016e0b0054828010e036,6,0x4988f1525e24114a3a0fda⟩,
⟨2414,0x37579a406082f41300610100060022005,7,0x2702778e8c256c5270b2417fc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2449,0x36a1ac9d4d87e03e00f106803301600ad04c02000fe06102b80f803e011,33,0xbd307d0556c5730dbb09be36b4aec8e8c14ea4f54bfe8e1e280a501856b964f2ddc5bd4bfe17f529840374a3a14b7199c57d007a17ed1c6e58306630640⟩,
⟨1677,0x1ac907882c0130080030815c06c020,54,0x6c3899127025ea0bda90bd2e805cf4b9f13451d224ec030f144427ca4b64a1d8a8b10a625b83d28fda1d4600601f097d30a2c146037a06ef0d1a2508bfa94c22fae5f68a3a14b7199c57d007a17ed1b24037487197e32fba37f470784f200b038dcb060cc6⟩,
⟨1775,0x1ac9ce883c417c0bc058026012208704001840ae037,53,0x128024e044449d8152f2bfe55309f9155d0d1e57707488d8b1b1825bc5448e1e2230501879414612f525c40b8097b42ed25d5cbaa97562ea65d50ba912f12346333456b96f52ff85fd402c14c228e857d007a17ed1c6e58306631183296e33388d880dd⟩,
⟨612,0x1ac9d3767441820bd05b02600c204101b80a4040018,33,0xda104c836ec2d8046008bc202c407005a0c0c020818584ef01ac3a3095b149c14c85920b31166f2ff85fd4bf68e0f12a4049000c17d30a2c5f5cbed10e3⟩,
⟨1780,0x66eb34611e048823c10e05e02b80f806e020,5,0x3660996187879703a3⟩,
⟨2131,0x34dd9d106082fc15809f,3,0x4ec096b12db⟩,
⟨2449,0x1ac9d37674416c0a804001fc0c205701f00dc04001f,20,0xcb023f445104b00b70132c2bd164f2cde59ec4a90ad7199c29dc4cd8cbc2dea5ff0bfa97ed⟩,
⟨2449,0x6b241fc0f105802a013009104001840ae020,69,0xe8c147c51f851391181070214c96b12db0c3c264412a02ba203e1bd079417bf2f705c44bd397a62f56501853b8e1e1978266c4af8e912c9e5988b7a94c22be803d071b960c198c5f70339163b2ff85fd4bf681240030460c8d88a8b0dde09904e90d9201ba52dc56b8cce1d465f4c28b06700f2c0c08beb97da21c6016034684f2⟩,
⟨2522,0x69bb3a21900a004701e20e105802b41500a004c024410004101b808003e018,16,0x1144179c18804ef01ac0d807a80f2800303a8cbe985162fae5f6887191b1⟩,
⟨612,0x35920f105802a013009104001840ae020,48,0x27aa5770a0294062f545c404ed13b00c3c520496e13eb13221bbc8d891832c9059eca6115f401e838dcb060cc60ce458ecbfe17f52fda3a8cbe985162fae5f6887182640ce00c083cb09d21b24037434684f200b052dc56b8cce⟩,
⟨612,0x1ac907882c015009804001840ae020,26,0x328806708300f8413200182fa61458338079615ae3338b3d97fc2fea5fb418117d72fb4438c279005813a41a346c900dd⟩,
⟨2449,0x1ac9cd2040017c0b8058028011406102b80dc040019,21,0x12f1256c5d582f117d31d42126000c0017098a03b82b10cbb296e58ecbfe17f52fda254856b8cce⟩,
⟨2522,0x35920f105f02c013009104001840ae020,38,0x85e0ebd2e205c04a4013cd256c5d00b9f973c2e761bbc7b40ea32fa6143828b099129845f5cbed14742be803d0bf68e372c18331887184f200b01a341321183296e33388d880dd⟩,
⟨2532,0x1ac905b01840ae03e01b808003200a,18,0x253848d039e115400001fe098a03b82b10cbb2c7659bcbfe17f52fda254856b8cce⟩,
⟨2522,0x1ac907882c013009104001840ae020,41,0x6400de8187880f8f522e205cfc7b40ea32fa6143828b09e4151627688d89183296e3338b2783022fae5f68afa00f41c6e583066309d21b240374339068d21c613c802c163b2ff85fd4bf68264⟩,
⟨2534,0x1ac9d37024011406102b80dc040019,18,0x1f0028e003007f80770562197658ecbfe17f52fda0c08bea97d72fb4254856b8cce⟩,
⟨2560,0x37afa6ece8e68c1c20c1050826010004101b8080030011,11,0x10a02f382bd09de187895792d42cf60c08beb97da⟩,
⟨2968,0xda86c8c3820f907883a01c20c105802a410e061,14,0xa030d8726ea4cecaec8fd105f25ea4bda173d2eaa5d50a611474⟩,
⟨3017,0x1ac9ce883c41a00bf05802a413e09804001840ae037,25,0x14062f563878850895f26603a4442992dc2dea5ff0bfa94c201ba52dc66715f401e85fb471b960c198c438c02c0a8b⟩,
⟨3185,0x3593a6ece882d810007f02f015c07c037010006c02c011,16,0xcb010a047e85b8096029dc4cd966f2cf65bd4bfe17f52fda254856b8cce⟩,
⟨3017,0x1ac9078834016009804001840ae020,58,0x8601405280c5cf4bd58fd121424cc09d8148127d63a4463884cb0af4190030f0bc92c9e27486c90a8b25e22e6075182641bfa383cafa0e372c1833184b700182fa6530850003e10a2c5f5cbed09e613b419c8871963b0d1a13c806e80582ff85fd4bf68ad728e803d0a5b8cce⟩,
⟨3185,0xd64e9bb3a210007c83a01c20de06e036019c0cc05f82c015209f04c02000c205701b8080030011,39,0x270bff0e8c24e052f4a978e802e785184bdb976d14ee3f448508cbc13364cc0748885325b81920666960c2c905bd4bfe17f52fda51d0a5b8cce00303a8cbe985162fae5f688718a8b⟩,
⟨612,0xd6483c416009804001840ae020,69,0x94908500a003348b99052005d85c20bd3187e0fa0265861e18e2543c6c38d881b12550caaa0c7b17922a2c9788b98140025b8751801807c25f4c28b09e613b40990339095213a41a3456b962e2c76593cb37968c2ff85fd418114c22fae5f68a3a14b7199c57d007a17ed1b24037487197e32fba37f470784f200b038dcb060cc6⟩,
⟨1677,0x3fc1fa0f907903c41d00e106082dc160061,12,0x1b064bb8a0417572f6a5edca389459298451d0a4e1614⟩,
⟨2522,0x36fdb2308003fc1fa0f907903c41c20d606802f01700b0,11,0x5238af6958328e251c0bd397b528125020afa1614⟩,
⟨612,0x6b241e20b004c01840ae020,36,0x27604f50a4093eb1cbe4be46c18d871b102768b0a149c1d2219745848a7f141c230413204f2199a5fd456b8058298403747369474296e3338afa00f42fda38dcb060cc6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1266,0xd64e6881e20b004c02440ae020,48,0x223042e0a0292f11d9c3ca0bd497572e0a5c44bda97b32f645edca2902ba19e001180768ea3003026f48d891832c765ff0bfa805829840374a3a14b72be803d0bf68e372c183318a1a8952129035cc1320ad7199c1460be997d4⟩,
⟨1266,0x6b273440f105802600ae020,43,0x46dc96112af256c5ca02f2138519e0121424b078321a407f8115800600300a3803803e109e45f4c28c17d4199a5830b1d96622ff85fd4bf6830200b0530806e94b701e850d44a909481ae6099056b8cce⟩,
⟨2968,0x6b2438210007c83a016e08a02b80dc040019,13,0xcf001da514800b97b41d3a5d50ba9160c2c765ff0bfa97ed⟩,
⟨3017,0xd64e9bb3a20bd05b82c0140091043815c040019,12,0x5801e580690f55002e52dc667163b2ff85fd4bf68302⟩,
⟨3017,0xd64e9bb3a210007c83a017a0b7058028012205701c0080032016,20,0x19e01260a2905e22f6c5f4c7508ea317924ad8b0614b7199c58ecbfe17f52fda5f5cbed10e3⟩,
⟨3017,0x6b274dd9a308003e41d00e105b82c012208002b80dc040019,36,0xffc0e542dc0a7514ee20ac2bc83670c824ec030f099b27ca4b64a1d8a8b1d224bc49770bc917301314b2796f52ff85fd4bf697da28e8254856b90e32fac460ca5b8cce⟩,
⟨3185,0x1ac90e083c416009804882000ae020,48,0x14ea266c32086321d2218783470e1e1ea85018a3097a92e525d5cbaa9752199a2b5cb7a97fc2fea51d08c191b11d465f4c28b0bc9286a25206b982642be85fb471b960c198c03d0a6114b7199c0374beb97da21c65f582790058⟩,
⟨3253,0x6f5f4dd9d106082dc0fa04101f80f006e0240100074028005,10,0x68a831408e00ca004108f6101622b4b240952⟩,
⟨3253,0x1ac907882f416009804882000ae020,63,0x501834717a61d223d2c516861e09bc132c25307311332368406788f41144196065a81240f2c03582778e8c1eaa520095b149c14c859bcb3d96f52ff85fd44a90ad71c1e460c8d880181d465f4c28b0bc9286a25206b982642be85fb471b960c198c03d0a6114b7199c0374beb97da21c65f582790058⟩,
⟨1693,0xd6483c416009804882000ae020,36,0xdc6143834e86410c3c3a4496c92ee25e232d46388bc92362460cbfa94c201ba5f5cbed1474296e57d007a17ed1c6e58306630948286a35cc1320cce21c65f582790058⟩,
⟨491,0x37ae05701f00e006e029010007c03200a,11,0x7ac000048d007832e81600291058a58ecb3784cb⟩,
⟨1763,0x1ac908003e41d00b705802a410e05701b8080032016,18,0xba00ef0270a0ae8678003c01da005cb06163b2ff85fd4bf69474296e254856b8cce⟩,
⟨491,0xd6483c41600a104c015c040019,41,0x49819e017889c097d31d443a8c371879603d658ecbfe17f506045308beb95f401e85fb471b960c198c50d44a910e32fac4abc3190ad70996187896a14b701ba13c8bed0058129035cc1320cce⟩,
⟨3017,0xd6483c41600a104c02000ae020,20,0x7c2280028b01eb15ae52dcbfe17f52fda0374beb97da00b025206b98264199c5f58279069d⟩,
⟨3185,0xd64e9bb3461c008003841780b805b82c014008002b80dc040019,29,0x7fe0b700e542bc8367105629dc53a864113364ec030f0e9127ca4b64a1d8a8b25dc4bc456b94b7199c593cb7a97fc2fea5fb4bed17d6⟩,
⟨3253,0x1ac904e02400ae037014808003200a,16,0x770001800b848500780b00148963b2cc45ff0bfa97ed12a42b5c66704c5⟩,
⟨3185,0xd64e9bb34610007c83a01c20b7058028012008002b80dc040019,17,0xe9d13901b8c3cb0cb5256c4ce8a4f8c71173013141811474296e333887197d6⟩,
⟨3253,0x3593a6ece8e5d810004101b80a4040011,20,0x15636843ff025d0ca2049020c03ff051e5988b3d97fc2fea5fb418109521c1e0060be990e3⟩,
⟨3261,0x1c108003e41e40b805b82c0152087,4,0x1fc65d5cbaa9754⟩,
⟨3263,0x6b274dd9a30e004001c20bc05c02dc1600a0040015c06e020,30,0x3ff05b8072a20ac1b30579099629dc53a864113364ec030f0e9127ca4b64a1d8a8b25dc4bc456b94b7199c593cb7a97fc2fea5fb4bed17d6⟩,
⟨1693,0x6b241e20b004c02000ae020,61,0xf342116187816304280cb0258c74889c427044ebc9d804ef139042845951480279a4ad899d149f14c832fc65e8796196a3a8c00c03e12fa614586388bc90d3a5920b3d97fc2fea530806e97d72fb451d0a5b95f401e85fb471b960c198c50d44a909481ae6099056b8cce21c65f582790058⟩,
⟨3017,0x1ac9cd2027013006a02080dc06002900c0044014005,11,0x2d286d086b70158049014780b22cc45ff0bfa97ed⟩,
⟨3185,0x6b274dd9d108003e41d00e106e02f016e0b0054821c10207f02b80e804001f00e8058022005,27,0x515017c97b42e805f00bdf17c32924386403c07fe07000d9874606411630593cbfe17f52fda51d04608a7f296e2b5c667007b⟩,
⟨3265,0x1b50d9188c41f20f607402f81700b705802a4114087,7,0x3dfc78a93371de24284ba0174c⟩,
⟨491,0x6b241e20b005082600ae020,64,0x2bb8528c58d95ab275e5184be48cc128b23a4463887961792347018a00d600f60af4751801807c25f4c265851609de18780f59183255e2c8496a0b22199a5920bfe17f50604530806e97d72fb451d0afa00f42fda2520a1a8d7304c8438c6fe8e0f2fac13c802c0e372c1833184608a5d0d3a2b5ca5b8cce⟩,
⟨2843,0x6f5c4ce030014808003200a,6,0x1e701ce58ecb310948⟩,
⟨3185,0x6b241e20b004c015c040019,38,0xff02ba19e041509c0973f1d443a84371879616361314b1d97fc2fea0c08a6100dd2be803d0bf68e372c183318a1a8952129035cc13210e32fac13c802c08c10d3a52dc56b8cce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1678,0x1ac907882f81780b004c02440ae020,52,0x1cee3a3074886302ffa1a3870f061e280c3d50a3097a92f685ca4bab97552ea85d488d192f1199a5fd4a6114742be803d0bf68e372c1833184a414351ae6099053f869d296e2b5c66701eb1d465f4c28b0c712fae5f6887197d609e401608d880dd⟩,
⟨3266,0x6eaf4dd9d108003e41e20e8068030417e0b70580204082037,13,0x17a9280a5ed49ec94581d182c6074893b028884f944e8943b⟩,
⟨1678,0x6b241e20b004c02440ae020,44,0x2f6a3db43280e9116304ec07461480279a5270a4f868e198446c4bfa94c201ba57d007a17ed1c6e5830663143512a425206b982641182297434e8ad7296e333875197d30a2c31c4beb97da21c65f582790058⟩,
⟨3017,0x6d43593a6ece8899c4940f907883a01c20d6058028013009004080a4040018,53,0xe91163050e474617c42f7050f8ba912f1198431ec1098a4701021ff823800ab25844ad86d90dc31b420a3c5e480b20e5c1d00398812e024858b8b3117fc2fea5fb418114c228e850d44a909481c1e230452e8ad7296e0060be990e307c21458beb97da⟩,
⟨3266,0x6eaf4dd9d10e003e41e20e807083041780b705802a41400980408104030011,26,0xbdf93d4011e5850b9e0e8c268a2c609d80e9127ca50ec97712f12c905ff0a61147400303f6875197d30a2c5f5cbed10e3⟩,
⟨491,0x35920f105802600ae020,49,0x65016305edc74610a129384ce8a4f8cc2197a1e585e483e10d1c3a8cbe9851618e207ac52e88c10d3a37f470790e32fac13c84a91435129035cc1320ccd2fea2b5ca6100dd2fae5f6802c1474296e3338afa00f42fda38dcb060cc6⟩,
⟨612,0x6b273a024a07c83c41d00e106b02c0130021,27,0x518497397571a7e1bd435b0f8a25b23a8ca1a92c22fa635cc8d886c12fa81b0837386ee2fac583056b94c228e852dc37986ea⟩,
⟨1266,0x1a6ece889282000f907903a01c20d6058026006c021,23,0x3d50a3097291d465d5cba903e12fa61bd428b12d90a601ab82038d731284252056b97d72fb451d0a5b86ea⟩,
⟨1678,0x35920f105802600c2057,43,0x4648bd50e1e2e20257c7a80e9110a64b703778ea307c25f4c28b12b60a601ab835684072dea5ff0bfa97d72fb41ba835a86a415ae13c813201eb2be85fb471b8cc601e85308a5b80dd00b03338b060ccd⟩,
⟨1693,0x6b274dd9d10e084001f20e805c02dc16008701b80c0032005,11,0x33c007d94520f2c5ed065e97542c185ff0bfa97ed⟩,
⟨1775,0x6b274dd9a212503e41e20e8070835816e0b004c0244042019,35,0x474087597b42e485d1cb87170d2e183d4088213b027ca27284e889c328761bd434e8ea300304b0895b17d30d825f50a3a06f30dd41a6c56b84f204c85308a5b960c⟩,
⟨3017,0x8003e41e40e807083581820b7058027c122021,10,0x7aa14611d3a5ca4bab97520dea4b64a3a06ea⟩,
⟨1775,0x3593a6e12503e41e20e8070835816e0b004c0244042019,9,0x61e0dde149456b97da17925308a5b960c⟩,
⟨3185,0x6b243820f10580260122057,45,0x99b14ea3a4470f15ab1a4850186b114612f525e4cbab97552eac5bd4bfe17f528e81bcc35a86a409e409908d892c20d7e2f24a1a8d730d1c57d0bf68e37198c03d0a6114b72c185f6802c0ad7199c07ac06e8ccd⟩,
⟨1775,0x35920f10580260122057,53,0x11922f543878b880a751ea019044cd93b01d224f94a1d92ee0dea31c475197d30c3c145828c06ef256c1afc5e496f52ff85fd4beb97da28e81bcc37506b50d482b5c279026403d657d0bf68e37198c03d0a6114b701ba0160b060ccd286a35cc3470cce⟩,
⟨88,0x1ac907882c0130057,44,0x1f8e4b9cbff14612e521a74bab97520dea4b6430f0ea30030182431206ed0d701ae837794351ae61a3827902640d361ba837981eb2be851d007a17d729845f6806e8058199a5fb471b960c198c2b5ca5b8cce⟩,
⟨221,0x6b2753a0f1074038016009103c81840ae020,29,0xc48187e1a288d70c7b28105d548ba96bc2ff85fd49210058160e2534b060952288825c0a1a949c12e62520ae38ad72fda32e4a5b8cce⟩,
⟨244,0x6b273a00e0050826410006102c015c040011,20,0x70c1a281b60640115a1880433122f296e593cb3d96bc2ff85fd4bf689521290571c56b8cce⟩,
⟨491,0x8743f80ff07e83d01e20de06e02f81780b7050027c132087,5,0xf7d21723e207919729⟩,
⟨612,0x3593a6fce803c41d00e005801e40ae020,47,0x3ac00f586200c80349068e068a0d0a112cbd497bf2eaa5d4cba912f201e80f8406e8e52293827fca22094d12e626684b80cb9160e5830b5e16e12ff85fd4bf6924200b052dcbf28d6d286a25484a415c715ae3338bea17d6⟩,
⟨1266,0x35939d0080038017c0bd058026412208704001840ae020,21,0x6910c8033c03100f451e7c5af0bfe14352b8e520030305e4256c5f58746149c296e3338bfa97ed⟩,
⟨1266,0x6b273a010007c83a01c00be05e82c013209104001840ae020,33,0x6910c8033c0310145221a05ed0b94970e2e18432075184f218f61a1430305e41d184ad8a4e160c2d785ff0bfa97ed286a571cbe997d42fac45bca5b8cce⟩,
⟨1678,0xd37e7402c014007c83c41d00e006d83201820be05e02dc160099048821c10005a02c010406e020,26,0x9fd945518e630fc46105ed0c44179c2f206191e7e5f946b697d622de5d5cb9497522e325d50bd4975522ea4908a630b85⟩,
⟨1266,0xd64e9bf3a00f1074038017c0b004882000ae020,46,0x63d85ed0c4043202760eb01d461a385c2925419e0514892017102e485ed0bab97562ea65d508ba84f21976583056b967b2d785ff0bfa8577248435b44a414352b8e5f4cbea17d6298c399813217ed22de52dc6670058⟩,
⟨1266,0x6b274df9d007883a01c00be05802440ae020,31,0x1a3cad4126228b250f897c91751d2219744300b0914fe230427917f5248435b4a1a89521290571c56b97d6298c399813217ed22de52dc6670058⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1678,0x1ac9cd104001f20e807002fc160099048823810e06102f015c036016,31,0x6d45b30c7b097e167c67805e42062006c79d0f10002e5830b5e17fc22de2ca84e189ca16122b5c4cd8e91288850d4a5b97f52fda2520ae38cce⟩,
⟨1693,0xdd5ea7734410007d03c41d00e006082f01600a0048822c10006102f0160040018,13,0x6061d180ea48cb8d1c18f62fe8348868a0d045af0bfe0453⟩,
⟨1266,0x3593a6fce803c41d00e005802440ae020,49,0x1073170a40c45cf0cf00d3a3a8c3470e8014ee266c58483a3099615e83200e9106d81880a2209c325ba2ca854584f222de32ecb060ad72c9e5bd4bfe17f50aee0160bf28d6d129050d4ae397d32fa85f58a630e6604c85fb4a5b8cce⟩,
⟨1678,0x6b274df9d007883a01c00b005082000ae020,57,0x15d627ec3a309fc8d1c01385ea434280002a185ed41c301d3187e2e14a29036c07d013745cf0cf0115a179031000f410cc48a8590922f19765830b24164f2cf65af0bfe17f500b05f946b6943512a42520ae38ad706005f4ca630e6604c85fb4a5b8cce07c213c8bea17d6⟩,
⟨1678,0xd64e9bf3a00f1074038017c0bc05802000ae020,39,0x3f2c7580c3f0c4031203200d240d1433c022594522f525ed0b9497552ea85d48978960c2d785ff0bfa924200b05f946b694352b8e531873302642fda52dc66703e109e45f50beb068e⟩,
⟨1693,0xd64e9bc2000f907883a016e0b004c81840a2011,10,0xa2917b424a85ea05c2844b08825fb4b0617e5⟩,
⟨1678,0x6b274df9d007883a01c00be05802000ae020,25,0x6060bc83a3095b149c0d0a1a38b5e17fc2fea1a741f084f22fa85f58a6314b71ccc0990bf694352b8e33386b68058⟩,
⟨1678,0x3593a6fce803c41d00e005f02c00ae020,53,0xb85017254300000c3f03a60fa0265836c0c4048a891792f128105d5cbda97b70ca05850748865d10c02c2453f8a5d11821a38b06162e2c9e5ff0bfa924200b05f946b6943512a42520ae38ad706005f4ca630e6604c85fb4a5b8cce07c213c8bea17d6⟩,
⟨612,0x1ac9d37e7401e20e807002c00ae020,47,0x5018bd4950c2f6a2e14a290b9e19e0387861f868a12be2c241f404cb0c803a44310144425ba2a2c347069d07c213c8a630e6604c85f50beb0cbb2c182b5ca5b964f2d785bd4bfe17f52fda0160bf28d6d129050d4ae38cce⟩,
⟨1266,0x359210107881840ae037,12,0x1c6632e4a63094d198c5830bfa17ed296e254856b8cce⟩,
⟨1678,0xd64e9bf3440f107403801600a103c815c040005,43,0x312061f868a2a7e112ca0417a92f825300aa70bfa1a38043c0b7160c2c905af0279097012e639484ff899a197225484a415c7160e2b5cb7097fc2fea5fb41f097d401ba35b4bf285e4245452dc6670058⟩,
⟨1678,0x6b274df9a207883a01c00b005081e40ae020,53,0x1d2068c11184568bfa094c4dcc0f887821b5a36f83dd89a11bfa38100f2801800001a382f2122a1c6e583066314b72c5c59bc02c04f204c823dca1a8dba13fe266865c89521290571c5838ad7199c5b84bfe17f52fda0f8406e8d6d2fca0c00be997d4⟩,
⟨1678,0x3593a6fcd103c41d00e005801e40ae020,45,0x14a328ae5770aed14931a483470345068508965ea4bdf97c42eaa5d4cba912f10d1c0f84bea0e372c183318b5e17fc2fea490802c04f2160e0374bf2944412e050d4a4e09731290571c56b97ed197235b4a5b8cce⟩,
⟨1775,0xd91e9bf3761a807402c013208704001e40c205a,3,0x3efc67a17db⟩,
⟨1775,0x1ac9d37e5dc1e20e807003401600a104381e40ae020,47,0x5300aa70d1c17f41a4408786400bc41878beb86ef002e32ecb2416bc2fca13c872909ff1334254858396e12ff85fd4347122f245452dc02c17c128105d00bd5940912e038dcb060cc612e62520ae38ad7199c5fb465c8d6d⟩,
⟨1775,0xd64e9bf2ee0f107403801a00b005081e40ae020,43,0x12983a304cb115a36f830f08571c08438875086ef2cde59ec132099811ee50d44ff899a12a42c1cb7097fc2fea1a38917922a296e0160bd5140912e038dcb060cc612e62520ae38ad7199c5fb465c8d6d⟩,
⟨221,0x6b274de0f107403801600a103c815c0a2020,36,0x2b5c55d8a4d14b92a9c2fe822303e10dde5f04a040c7b199a5830279097001ba5f94a4e0973296e39484ff899a197225484a415c7160e35b456b8cce2dc25ff0bfa97ed⟩,
⟨221,0x3593a6f07883a01c00b005081e40ae020,39,0x4fd8a860dad1bac5f6c7070c3f0c3c31203200d1c0d141a1406e922f2d780160bf284f2133052704b994b71b7427fc4cd0cb912a42520ae38b071ada2b5c66716e12ff85fd4bf6868e⟩,
⟨221,0x1ac9d3783c41d00e005801e40ae020,41,0x14a328ae5770aed14931a483470345068518f65020bdf97c42eaa5d4cba912f101ba5270a22097312e032e45838e372c18331856b96bc2ff85fd4bf6924200b052dca1a84f21290571c6670d6d⟩,
⟨1678,0x6b274df9a207883a01c00b005082000ae020,42,0x7488cbc28b21a28a388cf02f68397cbe014952a9c58505fd0e8c0bfa181868e06850d3a0f842f217d42d785ff0bfa92422fca50d427909482b8e35b473300dd2fda2c8456b922a22de52dc6670058⟩,
⟨1775,0x1ac908003f41f20f1074034019a0c105e02dc160099,13,0x149328a85520bdf97b424c45e9cbd417a627ee5014aa71614⟩,
⟨1775,0x1ac9d3783f41e20e807002f016008002c015c0a2020,27,0x502074897b519785148341125417f431cc377960c296e5af0bfe17f500b05f94a1a84f21290571c6670d6d1ccc0374bf68c7b⟩,
⟨3185,0x6b2410007f03e81840bc05702880f806e01c00d804001e006,14,0xb12963f033c16501cf0a2d1336257c65d8cce2dea5ff0bfa97ed⟩,
⟨3266,0x3593a6f08003fc1f20f107403801b20d006682c013208e040016004001f,15,0x30d0aac95322aba30fc3110b8524a84988b5e17fc2fea5fb4bf28d6d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1775,0x1ac9d3783c41d00e0058028410005e02c015c0a2020,59,0x228425b0cc11b865edca001452198451647488c7107460d9831484cb0af418c8bed801b0c3e5f5c00b8f230bc40ee05fd06060d041a44b06164f2d785ff092117e512a42c88917922a18f60f8434e84f21290399806e94352b8e35b48b780581d181bbc5908ad7296e3338bfa97ed⟩,
⟨3185,0x1babd4e84001f20f1074034017c0b705801840be057,11,0x5f10bd314a3280c5574a2c8c3f1d22312065e0d24⟩,
⟨1775,0x6b274de0f107403801600a1040015c0a2020,35,0x2fe85ff154c187e5770aae8e9112de3878a0314052f525ed4a290cf00dde31c463d960c2dea5ff0bfa97e5286a13c84a415c71ada399806e97ed164452dc56b8cce⟩,
⟨3266,0x1babd4e84001f20f107402f816e0b0030817c0ba057,16,0x28b03a30bda0c0d2f8c2fe8a51953f2aaa516461f8e9118e2312065e0d24⟩,
⟨3274,0x3593a9d0fe07c01e20e806802f016008003081740ae037,17,0xbfa181c5530aee0e9112de3878a0314052c182b5c66716f52ff85fd4bf684f2⟩,
⟨1678,0x3593a6f07883a01c00b005082000ae020,63,0xfa0319061e21c40ee07508ff82ad65300b0a15da1d1830382fe8c0d17f430fca85150c19945ea4bdf97b62f6a5eccbd90b8528a413745cf0cf00d14330868e06850dde1a388b7922a164248bc5910cbb1c6e58306630ad7296e593cb5e17fc2fea0160bf2943509e42520ae38cce1ada399806e97ed⟩,
⟨1775,0x21d0fc070033010007c83c81dc0e806082f016e0b0050026410e037,10,0x78d8ed3269c57908f409ca13a227189789242⟩,
⟨3275,0x6b241f20f1074034019a0b7058028010007f03081780ba05702600dc040010,46,0x1f085e21e864ad837797d711423e8c7510be224a8495c516860628a4197474617b42eae5c14b88971c27fc5e9cbd417a62f563a00a030a771c3c258c4cd896f2c1852dcb7a97fc2fea5fb402c095215ae33382790d1c⟩,
⟨3276,0x3593a9d07883a01a00be05e02c014008003081740ae037,11,0x3328bd497bf2eaa5d4c978924200b052dc66704f2⟩,
⟨1693,0xd64e9bc1e20e807002c010005e02c015c0a2020,40,0x2a985758a0294392f525f10bdc17b52f6451c4a40149c293e3330a2c94441d22332c5fd06820d225af0bfe17f5248452dcbf2868e18f61a7427909481ccc0374bf694352b8e33386b68058⟩,
⟨3185,0xd64ea742000f907883a01a00b705801840be057,8,0x28883a446388cbc2fea5fb4a5b8cce⟩,
⟨1693,0x3593a6f07883a01c00b0040015c0a2020,45,0x14cc29d63ae0aae95dc28003a444b78e1e280c50147d617a92ecc5d78b8e17b52f645edc5c29452173c33c034e8c7118f632ec666960c15ae5bd4bfe17f500b05f94a1a84f21290571c6670d6d1ccc0374bf6868e⟩,
⟨3185,0x3593a6f07883a01c00d005802000ae020,48,0x2bb82fdc5fd0e91181a25bc7460e1e2938501866510e02f525efcbb7909b2f6a5eccbdb8b8528a42e78678068a18e232ecb060ad7296e5bd402c17e5286a13c84a415c7199c399806e868e1a381a1434e8d6d2d785ff0bfa97ed⟩,
⟨3266,0xd64ea742000f907883a016e0b0030817c0ba057,8,0x28883a446610cbc2fea5fb4a5b8cce⟩,
⟨1678,0x1ac9d3783c41d00e005802000ae020,54,0x1f40a8b0c3c4be41dc05e41d1843b42fe8c0d21a043888608fac17f430fc84d97282e5c5c70a85150c234e5edc5c2945209ba2e78678068a198431c468e06850d3a1a3865d960c296e593cb5e17fc2fea0160bf2943509e42520ae38cce1ada399806e97ed⟩,
⟨1693,0xd6488b43fc1fc0ef07102000ff07e83e41ec0f107003701ac0d106082f813c099,16,0x29a854308e491dc259c4988abb14a32b5c55acaa2149329825300a4e1614⟩,
⟨3185,0x6a743fc10007f83d81e20d105f01840be057,5,0x1555187e528c6240d24⟩,
⟨221,0xd64e9bc1e20e807002c00ae020,85,0x10660574314412e8f230f04368085113320e382f3c9918dbd16a057709f90e1e291056e0a519447259c30fca860b8516be2e783438c7129d055d8a210d1c0d3a48bc63d92f228105d98bdf97592f885e28baf17572f6c5ed4bd997b22f6e51c4a2c94442c285270748865d161229fc460868e1ccc03741320cbb199a5830b3116a02d785ff0bfa97ed24840160a5b97e5286a254856b84f21290571c6670d6d⟩,
⟨221,0x6b274de0f107002c00ae020,19,0x26605838e332be8379006e89481ada571cbfa0e372c18331856b8cce2dc25ff0bfa97ed⟩,
⟨612,0x36fdb230f804001fa0f1074034016008003f81d80c805e,11,0x38046fe8d1d1b5a3878af09406280a5bd4bfe17f5⟩,
⟨612,0x1ac913303e01e20e8070834016008003f81780b0057,30,0x6e00a6c14ee2a2c97897572f560990a4e0aed1b7433206638e3715ae5b84b7a97fc2fea4908a61123400b052dc6670e332fe85fb4663160c⟩,
⟨1678,0x8003fc1fa0f207883a01a00c105f02e01600a0,4,0x2eaa4bc4a04149c⟩,
⟨3185,0x6b241f808003c81700b0057,14,0x6d80b0213b02bb47460cc62dc25bb8bfe17f52fda283456b8cce⟩,
⟨3266,0x1ac90fe04001fe0fd07883bc17e0bc,5,0x14992bb852b4bf6960c⟩,
⟨3274,0x4421fc08003f41e40f107283841ac0bc,4,0x2b085238a4995dd⟩,
⟨3275,0x35921fc08003fc1fa0f106e035819a0c1,4,0x2b5c55d8aa494b9⟩,
⟨3276,0x3593a6f0fe07801fe0fd07883841b80d606082640c2051,12,0x2ab430fc97f8bfe24a62fe86398ccb2fca530891a0c7b⟩,
⟨3276,0x1ac9d3787f03c00ff07e83c41c20d606082640c2051,4,0x2aec56a4ac20ccc⟩,
⟨3279,0x6b274de0f807883a01c20b004001840ae051,22,0x66617c12f2450206388e9104c8319c6350c7b199a5fd4a5b8cce00b0364865c8e332fe85fb4663160c⟩,
⟨3358,0x6b274de0f807883a01c20b004001fc0c2057,20,0x1a3a38046ff8dd62a1e099065e0cc8196e5b84b7a97fc2fea364865c8e332fe85fb4663160c⟩,
⟨3428,0x4421fc08003fc1fa0f2070837c17e0bc,3,0x5244abe14aa⟩,
⟨3428,0x1b7ed9183fc1fa0f207883a01c20dc068030416009904001e40b0038,26,0x4ff8e521ca85258ade95ae24b44bfc6b215dc2f4e5e98be397c12f244fd8347140928105270b7097fc2fea4908a611234⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨4048,0x1ac9d3783fc1f80f107403841a00b004001e40b0057,47,0x3abc8f50fb12af856aca2212de2b7a5298be217162e385e9cbd317ab280c3a00aee125314ae39506d80dbd170a393852e09d815ee2bb45700e8c198c32ec666960c2dc25ff0bfa97ed2484530891a0058296e283456b8cce⟩,
⟨4048,0xd64e9bc1fe0f107403841a00b004001e40b0057,15,0x55d8ad495841ac83f4066697ed1c6e583066314b700b0283456b8cce⟩,
⟨3279,0x3593a6f07c03c41d00e105802000c2057,27,0x2d405e78dff15be31205a90b85187e543caaa0fd01d2234786678cb91c66331865d960c2fe82b5c66716a02ff85fd4bf697e5⟩,
⟨3358,0x36fdb23d3784001fa0f907883a01b00d006082c00c2051,14,0x61f8bfe27f22fe863995da2f525538af097b527ee52f4b0a17e5⟩,
⟨4055,0x1b50d64ea7445010007e03e41d00e106b03401820b004c81840b8041,26,0x97f954724223abc5801576236a4bc46d6958823d0527ca33146928a43ed8baa97152f6a5e48b8d17ed2c18490891a1263⟩,
⟨3358,0xd64e9bc1e20e8070834016008003f81840ae051,56,0x4ba0f1015d123b1d5622b47fc906118e629d4a75954c198836b46d08dbb0e362854bdb8b041512387870c844b280c5014bd497662e7c3f5c6fe8d0b1d1834786338ccd1c6e58306630ad72cc45bb8b7a97fc2fea5fb492117e5298448d0a5b8cce24c6333c02c0cbc⟩,
⟨4286,0xd9189282000fd07c83c41d00dc06c03401700b005002000fe05e,17,0xe1e14ec501874017a929822a2cbda8e5f25f252f4b0a14b72dea5ff0bfa8e6d⟩,
⟨4480,0x1b2311404001f20f207403841b80d60680304160099,18,0x9088eaf236a4bc48f4149f28d2514897f8fb62eaa5c54bda97922e34490891a1263⟩,
⟨4501,0x1ac907c83d81e20e807083701ac0d0066830417c0b00530264098036,39,0x535cabb0e9b17c84b9c86510e021823abc84b102c1ee846d449e134923c850a8978970f2dfa5dc4b8e174c2e2c5d5cbdb92ff2f265ed854494062f524600b0617ed248453089319234⟩,
⟨4502,0xd64e6e84421c80ce03e41da0e8070837c1b80d606803341920c6060826403c01c,10,0x30f05e425ce43b4abb111c2492533091a1263⟩,
⟨4502,0x3593a6fcdd03e41e20e807083701ac0d006683181820b004c82380ca058028011803c01c,35,0x17888ed03e12058407c14802ba05122e148cb17d72d185ff0bfa970f2ecc0bf4a0297b32e385ca0bdb92ff2f265ed854494062f524600b0617ed248453089319234⟩,
⟨3358,0xd64e9bc1e20e806802c010007f03081600ae020,70,0x85c094121c4465824d85942c825a485e283a316a00dec51f04df16c2368053b0a7514e42a2c8ca8c3f2a024d8caad95eb1ba25ecc4b795da151238789e8954c280c5014bd4918017f430343030e8c217c34703430cbb199a38dcb060cc615ae593cb5016bc2dea5ff0bfa97ed24845f94a611234296e33389318ccf00b032f068f00dd⟩,
⟨4286,0xd6489281fa0f907883a01c20d806b03401700b005002000fe05e,7,0x55d8ad49584217c5fb4a6114b7⟩,
⟨3358,0x6b274de0f1074034016008003f81840ae020,81,0x620225c1e54a7e025d1072430886e0eb81d620ae8514109629983fe4830948023c853ac6e892f11b5a3684bab972e108c18e84568a8b1b761c6c50a8a3e2f645edc5348b041a1a2a2470f0e19280c501491d97a92ecc5d84b9f0fd71bfa342c74610be170a337c5cf0d1e1976333471b960c198c2b5cb3116ee2dea5ff0bfa97ed24845f94a611234296e33386c91263199e037402c0cbc⟩,
⟨3358,0x3593a6f07883a016008003f81840ae020,62,0xbeb85e20f280f8481c829505200ae81448dad1bfa29c817f97402e38332854597b32f6e397c97c94bd245c5850a4e0e8c0bfa30343430b5217322e145fd0c3f2a1e550caaa11b118f6347865e0ccd1c6e5830663168c2d785bd4bfe17f52fda4908bf294c2246852dc6670e6d24c6333c06e8058⟩,
⟨4055,0x3593a6f07883a01a00b004001840ae020,44,0x1d7253307fc8b85173c1a186068bfe18902fe861f94eb2a98557474615d6280c5014a04140019763334b0616bc2ff85f94baf17b22ecc5ea4bda946b1d223478bfa97ed2984498c9210058296e333866780dd⟩,
⟨3358,0x1ac9d3783c41d00b004001840ae020,45,0x11c923b855d8a6a15ae19945304b0a149c1d1830343430b9918902e145fd0c3f2a1e3620aa1955418f63f5cbdf97592f6c5ecca358e911a3c498c6678ccd2c185af0bfe17f52fda490802c17e529840374a5b8cce⟩,
⟨2522,0xd64e9bc1e20e805801840ae020,45,0x11eb2aec3abcad70f23298242e4b8b0d8827d64b70bd917b71cbe276897c94bd0d1a5850a4e12631d2219747330b0914fe28384608e6c1a3c3334bfa97ed1c6e58306630ad72484530891a0058296e33386c900dd⟩,
⟨2522,0x6b274de0f105801840ae020,49,0x17a928145f04aae8ccb187e5538aa50b8c18e631ec1708b611d220be84278828147a275c6698cb7140432e45838a0d170a38cc9d495272be837904ed0cbb199a5fd071b960c198c2b5cb4616e12ff85fd4bf697e529840374a5b8cce⟩,
⟨3358,0x6b244ce0fe04001e40b0057,21,0x4de094c29b03a3097411ee2658b3796e12dea5ff0a1a89521334258c74897f52fda252056b8cce⟩,
⟨4055,0xd64e9bc1fc0f107403841a00b004001e40c0057,51,0x370c6e394f2136644e46ad12cf219e55d86b08d5e21c04308bc9978a2ee8426cb9717aa2f4c5eaca030e1e14d234789298b8515be37f44b189881d2232ec6668e372c183318be70ad72dea5ff0bfa97ed298448d002c14b7129050d46b98cce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨4501,0x6c8c4941e107f83c81e20e807083601ac0d006482dc160099,27,0x5330a758eb82aba5770a1c9406280a43747d717a92eca5f10bdc175e21365c70bc917912f1e5e5034714442468530892114b7⟩,
⟨4048,0x6b274de0f807883a01c20d005802000c0057,52,0x25dc4ce8bab93222f505eac6d694051b60386458214e82b0a34706ae8d60232a37f47270b8514102c347460ba519e01a387e814441fae32ec6668e372ddc5ff0bfa9242298448d002c14b7286a254856b899a1c665fd0bf68cc62c1825206b98cce⟩,
⟨4048,0x3593a6f07c03c41d00e105802000c0057,47,0x5f501f0861503aa5d480ec037725dc000000b8bcf1bfe0be8a4e0d1e03002b7c4eb8ba516a42e1461f950f2a8655508d88c7b1fa038cc6630cbb2c185fd0b5017fc2fea5fb4bf2923400b052dca1a8952129035cc56b8cce⟩,
⟨4055,0xd64899c1f20f107403841ac0d006082c0132060,50,0xa7e0eb829983a6caee9349277a4be086510db138848544e1902c1d4453a08f58d5a23b85514ac28fb52aec35846b00d5e280c5014921123412905c70b8896ff2f6e5d78bd9179c2f665d98bd497b52f265ed8a2912632c1850d4a6117ed⟩,
⟨4501,0x35920fd07c83c41d00e106402dc160090040015c09e037,42,0x98b0e9b1e38478470f1031236a2578aed0e91139427444e18a8b19944bb897c949c199a38dc66316f52ff85fd492112342f6a5c70ba016ff2eae5edcbdf97b328a4498c02c160c298452dc66717ed⟩,
⟨4502,0x359210007f03f01f20f107403601980c805b82c0140090040015c09e037,39,0x40cc7c410711d444db086d93bd28ac36f46e18da12818313c70f0a751bfa31244b1899b12e23a4471b8cc615ae3338b7a97fc2fea0160b8e17402f6e5e70bd997a92f6a5148b0617ed⟩,
⟨4048,0x1ac9d3783c41d00e105802000c0057,36,0x26923a6c90a902c236a3dd08f212ee232c465461f950f2a8655508d88fd72eae5bfcb8e17b728a4498c7e80ccd2fda583092117e5298448d002c14b7129050d46b98cce⟩,
⟨384,0x6b274de0f807883a01c20b705802040ae037,50,0x25f8d2403ca528ca2b80002bb857680c00ba516a433285c28c3f2f7e0bf0be2150f2a86555063d97532ea41a38977144429383a447460b17162c26687198cbb199a5fd071b960c198c2b5cbfe17f52fda4908bf294c224680160a5b8cce⟩,
⟨4501,0x6dfb64624a07e83e41e40f107403841ac0d105b82c0132037,35,0x4c5874d8f1c23c255ac81891b528fc57684e509d1138650ec66512ee25f2527092112342362543cbda971c2e805bfcbab97b72f705ec8bdf97b328a4498ca6114b7⟩,
⟨384,0xd64e9bc1e20e807082c00c0057,39,0x4d2474d9215205846d47ba11e425dc3a4458c0e8c232a5d5cb7f971c2f6e543c8d894521fae498c0c00fd0199a5fd4bf68e372c18331856b9242298448d002c14b7129050d46b98cce⟩,
⟨221,0x3593a6f07882c00ae020,61,0x109523b849743b8157c2b5637f4a5195e91b5a5770aed0cca05a45efc17e17c42ea65d4897714441d222c5c460949c132c27c056d8ba513342e1471993a92a4e57d06f2018012a450d44a40d7313b448d0a6100dd19763334bfa0e372c18331856b96622dc25ff0bfa97ed24840160a5b8cce⟩,
⟨2522,0x359222808003fc1fa0f4078836c17c0bc,10,0xa5215dc2b505264a4b15ae2fda5830be097c7⟩,
⟨4048,0x1b7ed91e9b82000ff07e83d01e40f107403801b80da06b034017c0bc05b82c013c064,21,0xff42000381c70192ce1bfa528ca2b94881b5a5770aed149627a84fd8be097c72f1a5020bd41409⟩,
⟨4048,0x6b241e20e8070034016008003c81840ae020,42,0xb7061e001e19003488d1c1fa02768917868e2810333471b960c198c5920b5e124200b05f6806e8cd528883478a1a949c12e652dc7290dba13fe26684a415c71972283456b8cce2dc25ff0bfa97ed⟩,
⟨4502,0x1b23d3704001fa0f207883a01b80bc05c02dc16009e04001e40ea07202c010406e01e,20,0x2f804d187ed14931ba21e586d68ea31b7c1eec6fe97d31c1e438cbea06200c3c38dcbed0dba⟩,
⟨4048,0x35920f1074038016008003c81840ae020,41,0x17bf03d65d4cba912f11d6048bc8cb06401a483470345068518f63f40729149c13fe51104b9899a1a3c50d44a415c7198c5830b5e16e12ff8490802c14b701ba283456b8cd519723338bfa97ed⟩,
⟨612,0x6b241f00f107403841a00b004001fc0c2057,9,0x264197832e471997f42fda3318b060d92⟩,
⟨4502,0x1ac907e83841ba0d6,3,0x55d8ac215a9⟩,
⟨612,0x6b241fa0f807883a01c20d005802000c2057,18,0x7488d6404c85fd471b94b700b0283456b8cce197238ccbfa17ed198c58308cb0ccd⟩,
⟨3428,0x359222107f03f41e20e104001e40c2057,27,0x37fc6600dfd1d0036b4a4b0cca2f7e38dcb060cc619aa32e4a4e14b7232c33347290dba198e3a446670d922dc25ff0bfa97ed⟩,
⟨4560,0x35920fe07e83e01e20e105802000c2057,29,0xdc014d829dc54592f12ea6359065e0cc8198e3a44b7096f52ff8490866a8cb91c665fd0663160c2fea5fb491a00581b245270a5b8cce⟩,
⟨4777,0xd6484001fe0fd07883a01c20de06c03581980c806082f8160099,25,0x11c723b855d8ad715fa29485030a6a15dc19945ea4bdf975a2f885d54ba997542ea44bc4bf6960c248448d0a4e1196⟩,
⟨4859,0x11883b01ca0d806602f01700b00568280132090,6,0x87f909921ec4cd086d9705⟩,
⟨4859,0x1ac9d3704001fa0f107283701b00cc05e02e81700b605802b814009904802000f206102d016008203e,16,0x1294368457e893d1c0e4becbe194932bc236f4b3796e12ff85fd4bf68a0d⟩,
⟨4935,0x4001fa0f107703a01b80d805802b4140099,8,0x27a85efc84f17a72f5650309ec90db⟩,
⟨4859,0x1ac9d3703fc1fa0f107403701b00cc05d02d81600ae050027812008003c81840ae03e,21,0x4cb0970188049e93b0268e577097d8cbb2c182b5cbfe124200b0335465c97f52fda5270a5b8cce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨612,0x6b274dc0fd07c03c41d00e105802000c2057,28,0x28884bec9f5948125b82a2c95491d02a1e361c6c49543236209908cb0ccd19aa32e471997f4198c5830bfa97ed24680160a5b8cce⟩,
⟨4777,0x1a6e0f884001fe0fa07b03c81dc0e106082640c2036,17,0x109621b6477049e957c1b184faca4094442b7a5298be217a72f4c5eac9211234⟩,
⟨4048,0x1ac907c03c41d00b004001840ae020,56,0x9e2251c75e17c4170856f45fd0d871b12550c9fd1406255257a87400e912bb4395052b0cc71b6036f460687ea15ee393852e09d815da31c45868ae012e63a301320d921fa032ec71b94b72dc25bb8bfe005801ba283456b8cd51972333871997f4198c5830bfa97ed⟩,
⟨2318,0xd3702d80d6036,10,0x40a93c2128620c0513890e2fc428f4414084f⟩,
⟨4048,0xd6483e01e20b004001840ae020,35,0x24909771444121c527091b95c71d2239505868e0f1c06252065b8cd3140626606f20fd0197228347198cc619765830bfa0ad7296e3338b7097fc2fea5fb402c00dd⟩,
⟨4777,0x1f108003f41f40f907883a01780b7,7,0x5264a2a17bf2f685e9cbd417a6⟩,
⟨4859,0x35920fd078838016008003f81840ae020,38,0x72f94c119e03470345068518f65018954961429385af092100581cda5318a5b95f41fa038dcb060cc6286a38784b78e8014ee32f04b18ad72dea5ff0bfa97ed13362520ae38cce⟩,
⟨5107,0x69b84940a104c80e806201c,11,0x10a0beb03e10bc417908b7922a15ae52dcbeb97da⟩,
⟨5108,0x1a6ed20099c46221d0fc03e41e40f107703a01820bc0580280132031,16,0xf6e1e0c98b8ea213944d0837792f1138c4908a630948286a5c70ba01757⟩,
⟨5108,0x6c8f4dc24a0f883e41e40f107703a01c00b004c82000fa06102f00e8062020,31,0x22889a317d628ac272c2f21471256c527c9fa13f30c0c1a4467814522f685ea0bd317ab2d785ff0bfa9242298c2520a1a95c7144e230c56b94b7⟩,
⟨5109,0x34802670cc03601820bf050026405c01c,11,0x5f582f217dc23b420e08da93e5138649084a41435⟩,
⟨4859,0x1ac9078838016008003f81840ae020,53,0x17d621c6179084b12b623c84bc49fa97572e385edca2913f319e01818345068518f650189fa0a271080230c516865d1d184bec70f0963133625bc65e16bc2dea5ff0bfa924200b00374a6314b72be83f40bf68e372c183318a1a89521290571c56b8cce⟩,
⟨5108,0x1ac907e83c41c00b004001840ae020,40,0x1a381a74342922f18f64bc8a0417bf2eb25f10bc517572f6c5ed4bd997b22f6e5160a4e0ccd2d785ff09210058298c57d071b960c198c51647e814441d224becbfa97ed286a571ca5b8cce⟩,
⟨244,0x35939d0070028413208003081600ae020,2,0x1f200f4⟩,
⟨5109,0xd64e9bb3a210007f83e41e20ef074036c1a00be05e02e016e0b0,15,0x510ca1017c4290c509cbd913b028e24f0caf215dc27e45fb4b061459⟩,
⟨5109,0x6b274dd9d108003fc1f20f1074036c1a00be05e02e016e0b0,8,0x2b58528ca5317c42f4c50189fa9459⟩,
⟨5118,0x6b241fe0fc07c83c41d00e006d03581a00c105b82c0138099,18,0x8e492a62f0a53acaa615d52f6c5ecc9fb940028a456208ee12622aec5fb4b0614c6⟩,
⟨244,0x6b273a00e0050826410007d030815c04000a,27,0x74c0000366115a32e026e81910c4021981f200f42fac5920b27967b2ff85fd4bf689521290571c56b922f245445bca5b8cce⟩,
⟨5109,0x1ac9d3767441fe0fc07c83c41d00e006b03401820bc05b82c0138099,5,0x13f527fc4908a631444⟩,
⟨244,0x1ac907883801600a104001840ae020,50,0x77393851e2c33c03cb068a196a3a8c32003e12fa618782f105e40c0c1a1463d93f521c603d08b7922a164248bc6668ad72d785ff002c03022fae5f6806e94c6296e57d07e80e372c1833184a414352b8e333874892fb1d184fd0bfa97ed⟩,
⟨5109,0x6b2438210007f83e41ec0f107403401700b0,10,0xaee15e4280c51c4bd497b42eaa5d50bf6960c⟩,
⟨5109,0xd6483fc1f20f107003401600a003e81840ae020,52,0x3a600001f083660996190031901912fa81880beb10d021904ec086013f2280a5018bd4972e2e225ed0bda97b728e252009e692b6293e4bc89fa8ad72c90593cbfe17f52484016018100dd298c52dcafa17ed1c6e5830663094828b250d4ae38cce⟩,
⟨5118,0x6b2438210007f83e41e20e807002f81700b704001840a0020,13,0xcf00d14514869217b40d1e5d50b0616bc2ff85fd4bf69459⟩,
⟨244,0xd6483c41c00b004001840ae020,49,0xfb91fb83a8c9d810e32e985f4cbeb17b70bc41790a389480279a4ad8a4f942a25e44ff8303068518f64fd407a0e8c27e85110a2c8e9125f650d4ae396bc2ff85fd492100582fae5f6806e94c6296e3338afa0fd02fda38dcb060cc6⟩,
⟨4859,0x35921c108003e41e20e806c03401700b0,6,0xa030a892f525ed0baa9754⟩,
⟨5108,0x6b273440f907883bc1b00d0058028010007f03e81840ae03e,35,0x426427605e40c0c2c1070c8dbb280a3684bd4972819885ed4bdb8a741512387856b96ee0aee490802c14c6296e3338afa0e372c1833185390cbc2dea5ff0bfa97ed⟩,
⟨4480,0x36461f107f03e41e40f107403841ac0d006082d8160099,36,0x1d3640b086514cc262e54089b2143123d03a88a70154728ca4ceca33159928d23ed88c017b42eca5d68bd616ff2e805c44b8e17a92f4e5ea0bd317ab2484531891a1263⟩,
⟨5109,0xd64e9b81fc0f907883841a00b605802000c2057,39,0x437049e909629004f348f212f115164fd0beb09422f6e25bc5448e1e280c460056b96f52ff84beca630e8c217c498c91a15f41c6e58306630cbc1d22490802c14b7199c3334bfa97ed⟩,
⟨4286,0xd64e9b81fc0f907883841a00b004001840ae03e,37,0xe9d124a438c72a17d614e84fd0b7a97fc1d1842f891a0cbc1d22490866697f513a43648bdb97b21c3c5018bd497b528a44fd49318058298c52dc66715f42fda38dcb060cc6⟩,
⟨4286,0x6b274dc0fe07c83c41c20d005802000c2057,29,0x620219e438c84b11e425e218e854590be2e5c5edca2913f51d225fd456b923425f6498cafa17ed1c6e583066314c624840160a5b8cce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5108,0x1ac9d3708903801a80d3067032010007f83f01e20ef07683a01cc0e105e02c00c2057,35,0x22802cb13170c5215e82f08eb30c405f5886510c11e46434849e93b02180520496e12f125dc2b5cb2797fc2fea490891a0058296e33389f913d526825754b0617ed⟩,
⟨504,0x3593a6e07c83c41c20d005802000c2057,75,0x18800e990da038a3acc3a5134903f00f8474d80002fa853300c897d61b423ae015d04e221944ec07038f74205846d484b1480256c47909fa14eb27aa55749f90e8c280a50046de94082f525d98baf173a2dfe5d00b94172e2e225c70aea97b42f6a5ec8bdb940028d642f897d8ccd2c905ff0bfa924206045318afa17ed1c6e58306631234296e33389318058⟩,
⟨4286,0x8003f81f20f207403841bc0dc06b03381980c105f02f0160099,20,0x24e043847588e9d1f6c54bca3097b42e325ee0bb497572ea65d50ba912f125f2490891a1263⟩,
⟨4859,0x6b274dc0fd07c83c41c20dc067033017e0b604c824010007f030815c0a0020,39,0x2f4c1f405fd07c218802f217d425ac5f58bf1893d1284251c34304df133632e853b94821d0053049ea0e5f245c5850b2796bc2dea5ff0bfa97ed248439b4a6314b7199c498c65e0a8b⟩,
⟨5108,0x2310fc03e41e20e806c03201820a60520280132090,11,0x3a6c98b902c1f6c5bfcba0171c23d051a4a631242⟩,
⟨5108,0x6dfb5939a212507e01f80f907883841bc0dc06b03381980c8058026412008003f81840bc03e,41,0x19121da006084a111821a44ef493a140c2a5e5eacbd0176d27e83a009b20a772aec576872a158823d04cec54494662b3251a4b2416f52ff84908a6315f4246852dc9318e8c2fea5fb4be997d4⟩,
⟨5109,0x66884620d805c028013201c,5,0x109909d817902bb9728⟩,
⟨5108,0x6b273440fc07882c010007f030815c07c020,47,0x36845338b00187e2e1065d0b9900341a1804e060627ea5edc9fa03e12fa8333471b960c198c2b5cb2416bc248448d0a5b8cce24c6016063d91b12aa8550c6c48d882a1e07e07e800dd01e829c865e16f52ff83a30bfa97ed⟩,
⟨4859,0x35920f105f82d816008003f81840ae020,55,0x50309de97ab2f402c787d08ea310560f803ff0428114021005168e1e0cba266c4b789521284438cbeb13f41d184bec6668ad72dea5ff0bfa97d52fae5f68a6315f42fda38dcb060cc6246852dc667126300b031ec8d895542a8636200fc0fd001ba03d065e0a8b⟩,
⟨5118,0xd64e9b84621fc07e83e41e20dc06c03381980ba057028013c09904802000fe06102b814007c020,31,0x2f4c1c105fd07c21a181b313f52fa8137c65d06202fac5f8c53b93b027623a009ea14c12c28593cb5e16f52ff85fd4bf69242298c52dc6670cbc⟩,
⟨4859,0x1ac907882fc16008003f81840ae020,56,0x24e23ed493b8ea22132438cbeb0e8d27e83a309ff152f2f7e5ee0bb497222e385ed0bd997b22f6e514c9f292d928764bec6fe8a7215163334b7a97fc2fea4908a6315f42fda38dcb060cc6246852dc667126300b031ec8d895542a8636246c401f81fa0037407a0cbc⟩,
⟨4286,0xd6483f81e20b004001840ae020,41,0x63a27e81880beb112e21c6430886910962e5c5edca3491e4293e42f897c92fb1d223334bfa8ad724845318afa17ed1c6e58306631234296e333893180582aa8550c6c48d8803f03f4006e80f4⟩,
⟨4859,0x359221d0fe06581fe0fd07c83c41d00dc06b03041780b6057028013c099,9,0x11eb1d5e55d879195ae21725304b0a14c6⟩,
⟨5108,0x1bd7ce808c41b00b8050027813209004001f40c205702800f804000a,16,0x6cc074c26e80000d0c027030303e10c804fd4bea06202fac5920b2796bc⟩,
⟨5118,0xd6483c41780b004001840ae020,66,0x678dad11e84f5445010f40cba3e8400b91e1092c43fc4a90dfd1d44425884c93b01284383c87193f414b83a3097d93eb29024b7054592f125dc333456b97fc2fea0c0891a0c7b2362550c6c401f801ba5ec8bda97052e2c5d5cbdb97bf2f6651ac85f14c624c603d0afa17ed1c6e5830663124200b052dc6670fd0⟩,
⟨244,0x6b241e20b004001840ae020,51,0x74c10a800007c222b40c917d427e81880beb112e0574438c86110d21d1840b084b0b2a293847909ff172e2e385edca3590be1b1246c463d81f824c648d007a15f4298c3f4071b960c198c2b5cb1717fc2fea5fb49210058296e333818100dd⟩,
⟨504,0x6b273a00a104c81840b805701f00dc04000a,16,0x74c0b7036c0c400f90beb0ad72c90593cbfe17f52fda48bca5b8cce⟩,
⟨504,0x6b241e20e005801840ae020,77,0xff72aaa370c8b0025d02483c6c78b82ba0f2c40ac6608f88002e37f47510e0f21c607e0a5c91dc24c455d8a210d1c0d3a48bc8ba92f228105decbdf97592f885e28bab971c2f6c5ed4bd997b22f6e1940a221459286a2520ae38ccd2cc45ff092100580604037474b8a5d1d222c24afa0e372c183318a4e16140cba283853f97f5118252dc7330b0701e82b5c66717ed⟩,
⟨244,0x35920f105801840ae020,38,0xb8b12fb2f645edc9f592dc1cbe52f497c91960d1a498c91a01f82c285270afa0e910cba39985848a7f141c2c1c4608e9701e83334bfa97ed1c6e58306630ad724840160a5b8cce⟩,
⟨504,0x99c1fa0fa07883b81d00e106e03601820be05e02c0132060,24,0x262c3a6c90a8f74205846d48d891e826843580a4b17932f7e5cf4b7e17192eac5d4cbaa12f025e24908a611234⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1677,0xd6483f41e20e806c02f016008003d81bc0d405e02b80f8040016,55,0x40cc754107211be1e5c1f0879e083e196040f02e610705b945138a22072a16e01b305792fa81880beb13b0138627449f292d9287607e09a391961d1e32ec666964f2cf65ff0bfa97ed06040374a6112341ade0160a5b943512a425206b980f415ae38787400cce⟩,
⟨1693,0x69b838210007e03c41dc0e807383901c20dc06c02dc1600a00300104074031,15,0x4db045013bd2a8646c4a060d602f525e4cbce173d2eaa5d58ba99754⟩,
⟨1677,0x35920fe07883a01780b004001e40ae020,69,0x41f07c21ff086517111d44238846f87972fb820e051397d413a24f94a1d8cbf25e21a7468e0b021b6036f44200dc31b4219606e387ea145a29704d98e8c0d1a59ecb77124201ba530891a0d6f00b052dca1a89521bfa262071b960c198c33c026e8a771970266870f0a691a3c258c4a40d7301e82b5c66716f52ff83a44bfa97ed⟩,
⟨1693,0xd37099c4620e806c02e01600a40500264128028,7,0x4c5890a8783236a4258ba0171c⟩,
⟨1677,0x1ac907f03c41d00b004001e40ae020,46,0x9de954328183580bd597a02f281a7468e0b021b6036f46d08dc70fd426cc74613cd2938479099d068d1c3c29a467809631a3c26207488ad72ddc5bd4bfe17f52fda490806e94c2246835bc02c14b7129035cc07a0cce⟩,
⟨2271,0x1b7ed6483fc1fa0f107403841ac0c105e02dc160099,33,0x11c923b857e8ab0157c294c528ca06145729a85770aed150f1996332834711962fda583092114c228885d58be217522eb45d50bdf97532f525d549771234⟩,
⟨4048,0xf807802f810007883a01c20d806802c014008003e81d00c0041,5,0xb041c323470a028d60⟩,
⟨4286,0x69b84ce24a0e083fc1f80f207883a01c20d806a82c0132028,17,0x134628721e0c86e9215212a47a88ee1242246852dca1a97b82f885d48b8c9754⟩,
⟨4286,0x1ac907883a01780b004001e40ae020,73,0x10f423c21e3c8da934627e427104e58e192948529458210ff287256a868e12270d20358c6a8957c2aec42f8aa191b11fa033c03f50e4e132e28205868e8c11be5ea4bc997242e025c64be217b82eaa5d58ba997542ea44bb86668e372c183318b7096ee2ff85fd4bf6924201ba530891a0d6f00b0254856b899a1290511034694351ae603d0a5b8cce⟩,
⟨4859,0xd64e9b84600ff07883a01ca0dc06c035819c0c806082f41600a004801800bc04802080dc040016,31,0xf841c103660c645f5061f86202fac2e109d813dd27e45030a7591ca2aec4ba8ad58d632c9e5ff0bfa97ed298435bca4f91e4279a5200bca17ab⟩,
⟨1677,0xd6483c41d00b004001e40ae020,61,0x14e829a64c9470c8b041a384becaea950f2a8655508d894391fa05f24bde97ab2f285d7434e8cb809ba33c03f50e4e132e28205868ae01d185200a4e11e42674527c85f068d198c32ec666960c2dc25bb8bfe17f52fda490806e94c2246835bc02c14b7286a254856b899a129035cc07a0cce⟩,
⟨4048,0x36460fe04001e40ec07502f010406e016,12,0x94c1d106df096313103a44b3796f52ff85fd44a908ff⟩,
⟨1677,0x6b241e20b004001e40ae020,38,0xab40d6029805e4cbdf97562ea64bb87e811962938394865c04dd19e028204f409961bc81a3466696e12ff85fd4bf694c2246835bc02c14b7286a254856b899a129035cc07a0cce⟩,
⟨1677,0x35920f105801e40ae020,48,0x239456248ee125d2af856b8a5194a62bd25350aee15da19963328bdf975a2a485f10bab97532ea85d4846f92ee28884658a4e0e911d182c5c58b068d199a5fd4bf68e372c18331856b94c2246835bc02c14b7286a35cc07a0cce⟩,
⟨4286,0x6b241e20bc05802000ae020,59,0xb1831000170e9a1e583bc1317083e106021111e107c246d432c13f52fa8270c4e512d9151632fc97896482cf65ff092100dd246825488d8971c2e805d5cbdb945224c6530852e0e8c232a3f5ca5b8948286a35ccafa0e660d1a35bc07a00581c6e3318b060ccd2fea5fb456b8cce⟩,
⟨4859,0xd37099c4620e806c032017a0b80580280132090,9,0x7f51d361a747ba102c23c84ce8b8e16ff⟩,
⟨221,0x1ac907882c00ae020,36,0x16303a4485f12ee25f65d5c74617b7232a543c8d894521fae498cafa0e660d1a50d44a41234298435cc6b780f401ba3334bfa97ed1c6e58306630ad724840160a5b8cce⟩,
⟨244,0x36fdb2308003f41f40f907883b81d00e006082f016e0b004001840bc058,16,0x2f685f00a2c14c128ac3470aed0c5d2bc231eca06140625525af0bfe17f5⟩,
⟨1677,0x3e210007c83c81dc0e806082f016e0b00500264114037,8,0xdde5ed075117572e385ea0bd317ab⟩,
⟨1775,0x66e849423108003801600990108078038010,18,0x8b583e10bc85f5085b861e27ca50ec96e86f52eae5ca0b911242296e1ba8a1a95c7⟩,
⟨4286,0x66e84940e005f82f01400990450078038010,13,0xf3a1d460f84be985e42fa818784e192dd296e2520a1a95c7⟩,
⟨4501,0x66e833c19806d830416e099048821c03c01c,4,0xbc8187879f8f54⟩,
⟨244,0x1ac907f03c41d00e006c82f0160057,66,0x88c110021da1aa48ca97242e025c6474e97292ea65d50ba906f5217c5f5cbed17e517f4303468e0c5d2a8831eca0614060d1a3a3007a0e8024c4387853b8e66133625bc65e09701d2238dcb060cc62d785bd4bfe17f52fda490802c06f30dd41ad435214b7286a101c2f9862315ae037427909482b8e33386b78cf0⟩,
⟨1677,0x22910e87f03b00ff07e83e01e80f107003641ac0d105e02dc12208a,6,0xac015052172469c7b68e9d⟩,
⟨4286,0x6f5f4df9d1133832015008003c81a40c2005,4,0xee6052c5c28dd6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1677,0x1ac907c03c41d00e006c82f0160057,55,0x378c85f17d62fa83e441f086a90d1a5f5c729068e130427fc4cc0973133438cc6630ccd2c185fd0b7097fc2fea5fb435a869f080e2b5c67814442eaa5c64bc00fa32ea850d4bdf9753002e3a74ba912f201e813c84a415c71ade490802c14b7199c1bcc37500dd⟩,
⟨244,0xd6483c41d00e006c82f0160057,25,0x14711f54516434697b42e323a74ba397542ea44bc8a2200f424840160a5b86f30dd40374a1a84f21290571c6670d6f⟩,
⟨1677,0x6b242000e807003601780b0050026411408003c815c03c01c,22,0x30f09821f2417907d18e9d21305d50ba912f212e032e466317ed15ae4908a5b8d6f129050d4ae38cce⟩,
⟨244,0x6b241e20e807002f0160057,31,0x5407cf00170dde3a8884d97b728a4399834680f42fda583002c06f30dd41a6c35a869f296e50d420385f30c462b5c06e84f21290571c6670d6f⟩,
⟨1677,0x49410005e82dc160021,4,0x16541bd856b94b7⟩,
⟨244,0x1ac90788380160057,24,0x1c662660afa0de401e81a342791435129035bcae397f41c6e583066316e12ff85fd4bf686b501ba52dc56b8cce⟩,
⟨612,0x6b241f00f107402c00c2057,16,0x4c831c46678e33198c5830bfa17ed0d6a52dc56b8cce0dac1b4806e80f4⟩,
⟨1266,0x35920fe07c83c41d00e106b030416c0b0050026412208a,11,0x2a24a0317b7230042348d897ed2c184908a611263⟩,
⟨1775,0x1ac9cdd04001d00e106c02f013209003c01840ae021,24,0x24f4489c30f10941c645f508ed109907c21aa46630ccd2c185fd0bf69242296e1bcc37504070c462b5c66717d7⟩,
⟨1266,0x1ac907c83c41d00e106b030416c0b0050026412208a,8,0x2f6e51ac84684f223624908a611263⟩,
⟨3279,0x36460fe07c83c81e20ee07403841ac0d006082d8160099,3,0x50188c014c2⟩,
⟨3279,0xd64e6ec1fc0f107402d8160057,44,0x1cbe5304b0a0b001b40299c61f8d882a8655506678e8014ee38784cd896f1d223334b0616f52ff85fd4bf692420d6a1a9056b94c2296e1b5836b80dd1cda498c1320d73286a333807a00581c1c2504bf297da⟩,
⟨1266,0x6b241e20e805e02d8160057,26,0x96e06a825e24264bab97b728d6333c3778ad724845308736926309e409906b9943501e81ba837980dd00b052dc6670ccd⟩,
⟨1266,0x35920f107402d8160057,19,0x5edc84b146923c8527c279126304c8490802c06f30dd40374a6100f4296e35cca1a8cce⟩,
⟨1266,0x1ac907882d8160057,39,0x2e141708dc116c2243817d084f105028f44f50cd31406266071993a92be8379027906d20d9c35cca1a8cbb2fe838dcb060cc62d185b84bfe17f52fda1ad434f80dd15ae52dc66700f4⟩,
⟨612,0x35920f107402c00c2057,31,0x18780a812d91f3c005c37a93f51d44426cbab97b728a4498c13217ed2c18490802c06f30dd41a6c34f94c201e852dc27905f30c462b5c66700dd⟩,
⟨612,0x1ac907882c00c2057,37,0xe9d12485d4897714441ca847406698c711c6657d06f2026413a4364836906d62fe838dcb060cc62dc25ff0bfa97ed00b01bcc37506b515ae1a3427914c201e852dc06e8cce⟩,
⟨2271,0x6b241e20e805801e40b0057,25,0xe8c11be265c68f0ccd1c6e583066316e12ff85fd4bf680580d6a2b5c34684f2298403d0a5b80dd129035cc1320cce⟩,
⟨504,0xd64e9b84ce0fd07d03c41dc0e807083601ac0c105e02dc1600a004c82280c0028,10,0x7d18e9f0f1e42d09f2943b268e07e08cb14c2⟩,
⟨2538,0x8003c41c20dc06c02e01600a004c8244114060,4,0x2f2842346b011b1⟩,
⟨3279,0x337424a11884001b00b70580264120021,10,0x96c86bb0dea4264bab8ad7248452dc37986ea⟩,
⟨4480,0xd64e6e83820e106f83601ac0b804c8240082021,8,0x25ce55d835d91dc2130425437986ea⟩,
⟨504,0xdbf6b274dc24a07f03e01e20e807083601ac0b705802640f20760300178042016,64,0x1f203ad86f193540d761af44e509d125b21bd48c01335277a543caa19552281835806b197ab2f405e50bb10ccf13d434705820e8c03f036c0aee8da81b86371c70f0e80140e19ec6fe8a7514ee3f404c40e912dc25bb8b7a97fc2fea5fb492106f30dd41a6c35a869f0d482b5c34694c2296e25206b997da⟩,
⟨504,0x35920f807883a0160057,41,0xf100d7640cc7c90f882e323a7484c17542ea44bb80fc0cb809ba33c046f899a1c663334bfa17ed1c6e58306630ad72484016037986ea0d1a13c8a6114b701ba25206b98cce2fb4060007a0264⟩,
⟨384,0x1ac907883a0160057,21,0xccf2f6e46c4a290fd724c607e0bed0180199a5fb4b06005801ba530807a14b709e435cc1320cce⟩,
⟨88,0xd6483c4160057,50,0xaed0f851f10478866517bf1d3a5d1c84a97532ea44bb87e80cb809ba33c050409e8132c266871995f41bc806004a40d7304c81a3427914c201e81a7c35a86ea0de603749210058199a5fd071b960c198c2b5ca5b8cce2dc25ff0bfa97ed⟩,
⟨221,0xd6483c41c009803c81600ae020,72,0x187e3f2cb970c481a485f0c25f949916c636b4a440ea32fca36f86fe878e0f041e583af82bf060018781f097d32fac18c826b87420a2c146032c045a1b741c6c53084932fae27fc32b898212e626684b80998160e38dcb060cc62c765988b3d96e12ff85fd4bf688e4163e504c592919e27c64f1c9bd0058296e35bca1a89521290571c56b8cce⟩,
⟨244,0xd64838010007f02c015c060020,29,0x16b02dcc176c5110a5c0bf23a0032c06820d2229dc4b1899b197832ec64d96bc2dea35bc32b89521290571c56b8cce2cf65ff0bfa97ed⟩,
⟨384,0x1ac911884001fe0fd07c83a01b20d605f02f01760b7,10,0x94692972f7e49b8bd9948828b05850a2c9427⟩,
⟨504,0x19bacd186782380be05d82dc140098048023810e07d030808003c018,10,0x89212791f1413bc30f009c07c21458beb8017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨612,0x6b244620ff07883a01c00d904c02280ae020,52,0x1f944ba030f951b025c05403ca01f80e8418a432e8e8c03003ce00769427002e42dc751174c2e5c3334b24166211c82c9058f9413164c2c948cf13e3278e4de802c14b712a42b5c33909481ade58ecbfe17f528b250d4ae38cce1ccc037467817ed⟩,
⟨612,0x35920ff07883a01c00d904c02280ae020,32,0x290c5298a1c95762bb85768ac415e428b051c4be497bd2f6e0990a2c8ccd1c6e58306630b2428262c9802c14b715ae50d4ae38cce1ccc037467817ed⟩,
⟨244,0x6b241c007f02c015c060020,5,0xf416122b5c6670d6f⟩,
⟨1266,0x3593a9d0fe04001fe0fd07883801ac0c104001780b0020,10,0x6658bfa1a381a0834896bc2ff85fd4bf68d6f⟩,
⟨2271,0xd64ea743fc1fc07e83d81e20e004001600ae020,19,0x557461f94a3189034902790ccd28262c98a5b8ad7199c35bc74880f411c80160bfa97ed⟩,
⟨2538,0xd64e9b815009804581840ae020,6,0x28c06702fac1e0c87182fb⟩,
⟨2271,0x6b2753a0fd07c83c41d00e004001600ae020,18,0x46f97bf2f885eccbd91458282652dca2c8e9101e8239002c17f52fda50d4ae38cce⟩,
⟨4055,0xd6488c41fe0f907a83c413008b02c015c06e01e,31,0x4ba0897061e0a300b2cabb10e82b1047a0666963b2ff85fd4bf68b1f164c2c948cf0058296e254856b8cce21a43c8c17d90c121844388b971728⟩,
⟨4480,0xd64ea7444219e07f83801b20ca05f028013e09a0470230100020,18,0x5f20bfa18f6539cac006820d144b90692112e2c185af0bfe17f52fda35bc678176f⟩,
⟨4501,0x1ac9054027813008b030815c04001e,7,0x19c028c07820c3c188017d90e2⟩,
⟨4055,0x359223107883a01c00d904c02000ae020,37,0x17b30ca046007eb972e163e2c98a1a895221a4430486110e014b83a308ca862911be5f944f50e6601ba2520ae38ad704c83a4407a0cf011c85fd4bf68d6f26f40160a5b8cce⟩,
⟨4055,0x1ac907883a01c00d904c02000ae020,32,0x2bac5790a1c94712f925ef4bdb8fd711be2c9056b941328b250d4ae38e6601ba4374bf289ea04c83a4407a0cf011c85fd4bf68d6f26f40160a5b8cce⟩,
⟨4560,0x99c44221d0cf04001fe0fd07a03c81e20d905f02f01700ae05602a014009f04d024011c086,12,0x2652524c8dd958023cc4b904e1112e1d4c2520a1a97bf⟩,
⟨4935,0x1ac90fe06701fa0f107003701b209804581780ae020,44,0xd0e17f463984ef2a362fe816595ae199643b8a608ccd2c765af0bfe0b1f28262c948cf09521290571c56b8e6601ba3a4407a0cf011c85fd4bf690d21e460bec86097d721c45f944f50d6f26f40160a5b8cce⟩,
⟨612,0xd6483c41d00e006c82600ae020,52,0x2aec5600a2113470c8046548e817bf2f885ca0b9717b32f645edca2c16140cba29fc7eb90c21e46434813214591d2203d073300dd19e03334b0617f52fda23905920b1f28262c98592919e27c64f1c9bd0058296e35bca1a89521290571c56b8cce⟩,
⟨4055,0xff07f02000ff07e83e41ec0f105f02f01760b1,5,0x141c294c5268a441614⟩,
⟨4560,0x1ac907883a01c009804501600ae020,64,0x2a143c045fd07a8029c5f940a8079410145f6cbed01f80c5219747460fd71e7003b4a138017216e3a88339163b2c905ff05920b1f164c2c948cf13e3278e4de86b7895212902b5ca2c8e9101e82390bfa972e2e985edcbe217b22f7e5eccbb317b528a4399806e960c286a571ca098058296e3338bf68264⟩,
⟨221,0x1ac907883a01c009804001600ae020,51,0xee087704480c0c347061f86910d144b8c692112e232a18a474608df2fca27a886110c11e4643488e817282e5c5edca290e911ccc03d006e960c2d785ff0bfa97ed11c82c7ca098b26164a2b5c8cf137a00b052dc6b78948286a571c6670264⟩,
⟨2271,0x6b241fc0e004001d80bc057018008002c00a,29,0x2e82dce1ce851104a614b8207847e8e800cb029dc4b1896f12e23a4465d966f2dea35bc32b89521290571c56b8cce2cf65ff0bfa97ed⟩,
⟨4560,0xd9188c43fc1fc0e404001fe0f907883a01b00be05e02e016e0b105702b01500a004c024011406102080dc040018,30,0xa850f0117f41ea00a717e502a01e5040517db2fb407e0314865d1d183ce07eb9427002e42dc75116482ff85fd447209520a305cb8ba61459⟩,
⟨221,0xd6483c41d00e004c02000ae020,62,0x3a102bf0cb01c3840f080607fe0f8428b17d714501e0887110dd23a0237cbb317bf2f880bfcbda97b32f645edca2917d61ccc146065d0cb809ba32e42b100dd0cae32ecb0616622cf65ff0bfa97ed11c82c9058f9413164c2c948cf13e3278e4de802c14b71ade50d44a909482b8e2b5c6670264⟩,
⟨4560,0xd64e6903f819c07f83f41e20e006e026011605e02c015c04000a,34,0x34384460bfa0f84277851617f40b2c66590ee199a58ecb5e17fc2fea5fb458f9413164a46784a909482b8e2b5c8690f2321825f944f50d6f26f40160a5b8cce⟩,
⟨4560,0x1ac907883a01c009802f01600ae020,62,0x8308c7329d052e463d95760d0e510868e11d0199a5af0bfe172805fe5d98bda97d7281c27a874c8f2321663f5cbe217b21cbe585059214590cba29fc472095212903a4458497f5164a2c989f197b3278e5bfcbdb94521ccc2c1c06e8d6f15ae5830a1a95c728265fb4132137a233c0160a5b8cce⟩,
⟨4935,0x1ac90cf03c413008b030817c0ae020,13,0x1195225c19006920b1f164c2b5c9bd0058296e333886910c2⟩,
⟨5118,0x1a9dcd208b444219e07f83f41e40d806482f814009f04d026011c018008803c01a00a,7,0x7540000c3f00f44b8c972112e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨221,0x6b241e20e807002600ae020,86,0x6e194f2015844e8a860000187e074c1c5119527fc085410982a40f1c37f41f097d6170a142428b051818c62e642b111d0268e5f944f510e021843c8c86917d7216650387eb97c42ee80bfcb970e5f2f6c5eccbd917b728b25850a290e910cba39985848a7f160e03741320cbb1c6e583066317ce2c5c5988bfe17f52fda23905920b1f28262c98592919e27c64f1c9bd0058296e35bca1a89521290571c56b8cce⟩,
⟨612,0x36a1ac9d4e83e41c00bb058827c13408704001fc0ae03e,32,0x1b86299ca2b0c3f1e703cd489217492e5a49ac9368e8014ee266c65e16f52ff85fd4bf68b24163e2c985928ad7296e35bc4a40f8a284e50d4ae38cce⟩,
⟨221,0x35920f10740380130057,59,0x4554bda11e028a0546cabb11f11d220990a138df819e85f9493c8f8a02a05038bed8e0e2fb40060751861f2fae0f8027705160a2e0f8437706230a6017cc20386a40d6a1ba806e8cbb199a5fd0bfa97ed11c82c7ca098b26164a46789bd0058296e35bca1a89521290571c56b8cce⟩,
⟨244,0x6b241fc0e8070015c060020,24,0x5fa5ed446f94bd09ba33c032e8e6601e8258c4cd8cbc161225c074897f52fda52dc6b789521290571c56b8cce⟩,
⟨2271,0x69bc3980f107283701b20d004d8264098048,5,0xbf8252c2e145c097e5⟩,
⟨2271,0x1ac90e603c41ca0e006c826c13207902f015c04000a,48,0x7c25f5015f97d60e9a202c46f88281b7c2d545b18c7b097e1a0834516622d7846789bd14b71330195c38d88420e84135c32c0a6113fe2668b708cb912a42c1c6b788e400b059ecbfe17f52fda2b5c4a414352b8e333894b8ccd⟩,
⟨3064,0x359219e0cc03fc1bc0d605f02f01760b7050027c132087,7,0x477076995761e3047c47c41427⟩,
⟨2271,0x6b244620ff07883801b209904501e40ae020,62,0x33d87961c1e18805fc17e5187e5574a520c481a48237cbb897c42f825ef8a4c95d524dc3e0ca4414271f1042dc75102ff2e985cb8b8e0ccd2c182c9058f9413164c2c949f193c726f452dca1a89730c64196053089ff13345b8465c8952160e35bc47200582cf65ff0bfa97ed1290571c56b8cce⟩,
⟨1266,0x1ac90fe03fc1e20e003c81780ae020,41,0xe07291036f8a4b0b632fca347025f84f20d223334b5e1413164a4f8c9e394b7133025cc72904d70cb029844ff899a2dc232e44a90b071ade239002c167b2ff85fd4bf68ad7129050d4ae38cce⟩,
⟨3064,0x6dfb5921fc07f83f41e80f107403641ac0c105f02f01740b7058828013208a,22,0x9a814572bb8576878d8f1929263b4cac011dc2aec2768750971b216a42cc85f97ed2c18504c9f193c7⟩,
⟨2271,0x1ac907883a01c00d904501e40ae020,39,0x5294a1d148817f0349027917c92f86237c6668e372c18331858f9413164c2c94a5b943501ba03d0472005812e639484ff899a12a42520ae38b0715ae3338b7097fc2fea5fb465c8d6f⟩,
⟨4560,0x34df9d1054022c0f2069,3,0x1fa47020782⟩,
⟨2271,0xd6483c41d00e006c81e40ae020,71,0x181c18a0d24068a25fc27904ec0ee01d58bdf1723057e5cb875303e121a04818bea06202fac474041c8a280dfe438017d90dd1e46434846f8cc62c90598858f8b26233c4f8c9e3937a296e15dc06e80f41330195c249871b1b7421083a114350c64196053089ff13345b8465c8952160e35bc47200582cf65ff0bfa97ed1290571c56b8cce⟩,
⟨4935,0x1ac913388c41fe0fd06c035817c0bc05c02b81580a8050026411408003c81a40c2038018009804801e,24,0x217c1e583100250250c0ae8abb126e20664770a4414271f10005c84b109b216e3a88b8e16622ff85fd4bf69435⟩,
⟨5118,0xd6483fc1fa0f407883601ac0c105f02f01740b8058828013208a,11,0x4770abb0f7413b43a84b8d90b5217e504c9f193c7⟩,
⟨1266,0x35920ff07883801b009904501e40ae020,46,0xa52943a29104ff869204f22f925f0c9a38ccd2c182c9058f9413164c2c949f193c726f452dc4cc09730e3639483a114350c64196053089ff13345b8465c8952160e35bc47200582cf65ff0bfa97ed1290571c56b8cce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<96 then (if page<48 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7c00f401e003b007400e401c0037006c00d401a003300641adc0188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805700ac015402a005300a40144028004f009c0134026004b009401240240047008c0114022004300840104020003f else 0x17602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029804882ed014a029005180a20142028004f809e013a0270163009b0134026404c0097012c025404a0093012407fc048008f12dc0238046808c011602280448088010e02180428084010602080408080)) else (if page<4 then 0x1f803ec07d00f901f003dc07b00f501e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c050406280c40186030806080c0017e02f805e80bc else (if page<5 then 0x27604e809c8138026e04d809a8134026604c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a8114022604480888110021e0438086810c0216042808482e90210041c08301050208040c0810101020003fc07f00fd else 0x2f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c20d816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a301450288050c0a10140027e04f809e813c))) else (if page<9 then (if page<7 then 0x37806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c90191032042f80c7818e031a06300c5818a031206200c38186030a06100c18182030205fc0bf017d else (if page<8 then 0x3fc07f40fe01fb03f407e40fb81f603ea07d00f981f203e207c00f781ee03da07b00f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bd else 0x47e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e08181028204040608081008200)) else (if page<10 then 0x50009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c049609281248248048e09181228244048609081208240 else (if page<11 then 0x5800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281 else 0x6020c0017f82fe05fa0bf017d82fa05f00bdc17b02f505e80bcc17902f105e00b3c17782ee05d80bac17502e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d027e80b3416602cb05940b2416402c713c819c01628b1b05880b0c16102c1)))) else (if page<18 then (if page<15 then (if page<13 then 0x6820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c101818302 else (if page<14 then 0x7000dfc278037e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a18342 else 0x7800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c10381)) else (if page<16 then 0x7fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f48a0007d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c1 else (if page<17 then 0x87e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0834106420c0417082c105420a041308241044208040f081c1034206040b081410242040407080c101420204030804100465a8400 else 0x8fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a814708a611482288450089e1138226844c089611282248448088e11182228444088611082208440))) else (if page<21 then (if page<19 then 0x97a12f025d84ba09723f4025c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b093412643718498092e125824a8494092612482488490091e1238246848c091612282448488090e12182428484090612082408480 else (if page<20 then 0x9fc13f427e04fb09f413e427c04f709ec13d427a04f303f013bc27704ed09d813ac27517fe09d213a027384e609ca139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be else 0xa7614e829c85380a6e14d829a85340a6614c829885300a5e14b85cc099113cc14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff)) else (if page<22 then 0xaf815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c else (if page<23 then 0xb7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d else 0xbf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc44fd42f085e00bbe17782ee85dc0bb617682ec85d827e6175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xc7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a232a182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb else (if page<26 then 0xcee19d833a86740ce632fc33906710de819bc337066d0cd819ac33500f40cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a else 0xd741ae435c06b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d381a6c34d06990d301a5c34b069523001a5034986920d22237c27909ea0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819e833c8678)) else (if page<28 then 0xdf41be437c06f70d1a1bd837a86f30de41bc43780bc9199e1bb837686ec0dd61ba837486e80dce1b9837286e40dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0dde1b3836686cc0d961b2836486c80d8e1b1836286c40d841b0436006bf0d7c1af435e06bb else (if page<29 then 0xe741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6438c07170e2c1c5438a07130e241c44388070f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb else 0xef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b))) else (if page<33 then (if page<31 then 0xf701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f5019ec3d387a60f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0d3a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df0278877b else (if page<32 then 0xff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b9 else 0x106e20d841a8834106620c84188830105e20b8416882c105620a84148828104e209841288241046208822a08211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f9)) else (if page<34 then 0x10f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a821484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838 else (if page<35 then 0x117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d0879 else 0x11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9)))) else (if page<42 then (if page<39 then (if page<37 then 0x126e24d849a8934126624c84988930125e24b8496892c125624a849487a50d8624a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487090f121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa else (if page<38 then 0x12f025dc4bb097512e825cc4b9097112e025bc4b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938 else 0x137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c902ce1320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd0979)) else (if page<40 then 0x13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f489e813ce27944f189e213c227804ef89de13ba27704ed89d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9 else (if page<41 then 0x147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a28105018a02140227fc4ff09fd else 0x14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac1320a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e))) else (if page<45 then (if page<43 then 0x157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15102a1c5430a8515082a0c5410a81150029fc53f0a7d else (if page<44 then 0x15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe else 0x167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe)) else (if page<46 then 0x16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f else (if page<47 then 0x177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f else 0x180230005ff8bfe17fa2ff05fd8bfa17f22fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc8178e2f185e28bc417862f085e08bc0)))))) else (if page<72 then (if page<60 then (if page<54 then (if page<51 then (if page<49 then 0x1882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02 else (if page<50 then 0x1902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398ccc18e431c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c42 else 0xaa835906600cbe197832ec65d0cb91970347865b8cb618e232d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c82)) else (if page<52 then 0x1a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a03338666805801ba33246640cc7198c33146620cc3 else (if page<53 then 0x1a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d05 else 0x1b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d46))) else (if page<57 then (if page<55 then 0x1b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d87 else (if page<56 then 0x1c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de223a037846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc7 else 0x1c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e06)) else (if page<58 then 0x1d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e46 else (if page<59 then 0x1d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e86 else 0x1e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec6)))) else (if page<66 then (if page<63 then (if page<61 then 0x1e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e40330478f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f06 else (if page<62 then 0x1f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f45 else 0x1f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f2607ac7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f85)) else (if page<64 then 0x2006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe805f23f9c7f30fe51fc83f8c65e8fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb0fd51fa83f4c7e90fd11f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc4 else (if page<65 then 0x208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e40188029004 else 0x21064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044))) else (if page<69 then (if page<67 then 0x2184430486010bf217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d93fe17f0426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e42188429084 else (if page<68 then 0x2204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c3 else 0x228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c44148821103)) else (if page<70 then 0x230446048bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a25f645648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143 else (if page<71 then 0x2388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183 else 0x240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a2473c8e711cd2398472c8e511c92390471c8e311c5))))) else (if page<84 then (if page<78 then (if page<75 then (if page<73 then 0x248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206 else (if page<74 then 0x25084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc348126e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246 else 0x258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c9431285)) else (if page<76 then 0x26084c0c981130126004bfc97f12fd25f84be897c92f825ee4bd897a92f40d1c4bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d510a64b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6 else (if page<77 then 0x26884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c9831305 else 0x270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a31345))) else (if page<81 then (if page<79 then 0x278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386 else (if page<80 then 0x28165028a049408280c5014a02140328045004a0013fd27f84fec9fd13f927f04fdc9fb13f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6 else 0x2890511ca2314452888510ca211441288050fc954943e287a50f0a1d943a030050e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a080fd7281e5038a06940c)) else (if page<82 then 0x290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146715125198a32946428c65188a30946028be5178a2e945c28b65168347945928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca251449 else (if page<83 then 0x29845304a6014bf297c52f4a5e14bb2974332ca5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a94942926524866514912920523ca47148d19842768a46148b29145224a441487 else 0x2a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6614cb29945324a6414c7298c5314a6214c3)))) else (if page<90 then (if page<87 then (if page<85 then 0x2a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a829504 else (if page<86 then 0x2b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa29544 else 0x2b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b232c5628ac495882b0e5618ac29584)) else (if page<88 then 0x2c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c3 else (if page<89 then 0x2c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b021603 else 0x2d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b221643))) else (if page<93 then (if page<91 then 0x2d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b421683 else (if page<92 then 0x2e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c3 else 0x2e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b821703)) else (if page<94 then 0x2f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba21743 else (if page<95 then 0x2f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc29784 else 0x17fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c4))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 57, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank41080]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6137) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6141, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank40541) j)) : ∀ i<6137, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
