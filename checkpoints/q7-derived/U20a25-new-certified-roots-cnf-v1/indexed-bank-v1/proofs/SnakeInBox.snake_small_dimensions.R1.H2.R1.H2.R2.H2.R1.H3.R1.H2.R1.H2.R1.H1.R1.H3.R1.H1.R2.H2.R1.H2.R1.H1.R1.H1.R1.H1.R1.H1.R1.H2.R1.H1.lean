import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x3c520020518031d0704041802951c0341531d040309042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060330a23f030289010e090707020c0b21193017060908151404028f5b32ed0f090709031b0a0703061603273c1105378a042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b0508040d0204863291181030111f181602030b010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10050462401f160a0e09070807060b0101c02010080705060137a4010232c20102018501025b200183051305020402040300,548) else (if page<2 then (0x10570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c046007095007022d01b432a55710105821014f0a0201bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301d709110a044106022d30b51b02837c4d02151f090401d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f06035d02fd2f8602d21809031b1a232617170d0301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081104042d5b02fd2f8602cf03051c1e1a1f0b050901100e09100721150201c0300f031e050230a102bb01801f10410603318a018040200404318a01800206018802ff31a4020460411f180903019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e0903050a00,593) else (0x32dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603378a09200304180d04081d0b060334901901a137040436e609110e29050401c11621030401c11f1803044601dd184434081722270709070c0301e118060303338d03d8380319010408080231881f1c04455729070302bd019d2f8602cf645709011708070b0201872d02a52d32a8045c35080303c0042510040331863b040801991c0c070301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c0502380102202002021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090230a102a30180372830060301b7180828040333fb42025a1930180704019d31a93001873711100f05050a00,549))) else (if page<4 then (0x2eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070335b207120305018732ff01d70910010e070301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040301e333c620205009112e080331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060236ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11110e0c050b00,591) else (if page<5 then (0x30a102a3303020360158080201b730a102a30180371a3e070231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f040336de050c10010e06033001cf12120c30060201e0130c032d05022008781f04033384502047091728070202ea019d2f8502cb1f09030d0719173a0c0403da2f8602cb0817090314191714260c0402ea33a10460111f0603048631d1081007090314070208080d0a310917081f130201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f050336d7071110012e06032d33fb01b73018050302d232e01a1d040433ac097603020211070302bc01cb2f8502cb081007090314302106130e0601c0011f010e050301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022f8602a328081709170613173a36080d022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040401c02117030436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb0181460212050a00,636) else (0x2eef02b35d03062f8602db3523083906032f8601d35010018008130411112e0b0232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e776060417060401ef010801bd2001b608120807120e090202a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f020535b9130e0811050302850804032d050403860d0102071206071108070b0231a93001873a0701062408015b2d34a3023c400f09110a04081108230f012d33f901df120e050301c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f07012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a9018814050700,589)))) else (if page<9 then (if page<7 then (0x2d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f050303da2f8602cf64081001280e083c0b01432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080132a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e24050800,619) else (if page<8 then (0x387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306010291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a301850802200248050a00,562) else (0x1e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b402010080601070800,373))) else (if page<10 then (0x19d5a30df58683f060232d301a70a0e0a073007022ee91d02b277622606025b03ab2f86018301d71009031b1a191f100117080f110334a6019d1a3a0404019f111001200e10070201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060332cf602008730d06131f0f100b0310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a0a02048631f00c250708061430172708090d010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b027f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204080700,642) else (if page<11 then (0x31c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e090333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c060102bf019c2eea1b02bb0f2020311f510b02318a0180370c1421060234ae021c20100102090315130554050a0a17201202318a7b083d201806022eea1b02bb166a1f410703019c2f8502bb101f05020217111010500a0610100202bc019d2f8602db30182b450807090b02019e2f8502bb681840200808090235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080900,597) else (0x379c041701020c060231f00903143a301d1109070a0336fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f080c00,415))))) else (if page<18 then (if page<15 then (if page<13 then (0x36c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f070a0900,450) else (if page<14 then (0x2d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0102e9019d2fb0042501fb04050c01210c11030f03230903150f0716170203d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309180601348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331861f1c04019c050431863b0408019421060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c0700,547) else (0x30ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e0c0800,411))) else (if page<16 then (0x1c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0e0b00,408) else (if page<17 then (0x33ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af01034001032008020204865a2eac6b01e01f090335491f08100d0304865a2eac01af01bb0c1421492e09070c0201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400905025d02d02d2f8601a301a8040b0907381111301609180807130101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908090232f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183020418100700,578) else (0x3392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f3003061b0c110800,454)))) else (if page<21 then (if page<19 then (0x36e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c7071148060360019b042216210603328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f4020110500,487) else (if page<20 then (0x2d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424140800,471) else (0x30a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01019d2f8603b3085f0811070130a303a3170861100601019d2f86028b01a8183f090810080a013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040621160800,436))) else (if page<23 then (if page<22 then (0x338c03f301160404318a018d330f080a17070202be2e32cb437a16060235ad3c40290e081110080236ef111f0807090707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df020230a3038a02022505022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b28060102f0435d230401019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f301019180700,521) else (0x33a567070140050132e002cb04031809031419173a0b0201fb04080911050220010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f131628060132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f04025c2d5a018932be1f0b012507224e0c0203b252410302400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f1031050201b602a3329008332f060301b602a3329008511106032d01e232c906774047010b0d0a2e0c025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101cc2f853a02c920181f0948090201e302a331f90305200722070722160c0301c1010501b534a501831111050501c0010e08210502348859104e212007190800,507)) else (if page<24 then (0x3e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8070140190500,402) else (0x2d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c041b0400,464)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x32b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c030638070234885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01801c0300,501) else (if page<27 then (0x34b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701308501f601f1182711070504200a000180010132e102cc01850e4c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f0900,508) else (0x180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070101cb2f8501eb01800f0206491f0901370c010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c47380403400304080911161108020180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060435aa0808317f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f30090810200800,582))) else (if page<29 then (0x30a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f03032020200301019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a10210300,385) else (if page<30 then (0x35af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c001300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c8487703012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28082f40210600,417) else (0x32cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150250200,378)))) else (if page<34 then (if page<32 then (0x7132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a08280c00,512) else (if page<33 then (0x33d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da3010090180280700,452) else (0x1b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd018202030808020233a75e020334d0010433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09060140060110010308023e030110010308043c030130a1028b01804718380601028e01cb2fa13802061001e01f09020125101a1d093712012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f0701039a4812030235aa2020481111060235a3070f12012e06012d35b8020310010308010301e334dd020434850104358c0186012020290600,442))) else (if page<35 then (0x40010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70022c0600,403) else (if page<36 then (0x35ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e433cb04780f050535a3010d01071d060301f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818082f0800,552) else (0x2fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac3505051748171008012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f0907121f300800,482))))) else (if page<43 then (if page<40 then (if page<38 then (0x32c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a10310500,406) else (if page<39 then (0x1c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a360c00,635) else (0x34a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276360600,493))) else (if page<41 then (0x41c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b433950140191612170a370a00,533) else (if page<42 then (0x34c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080101e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f050233d401f8071110010e11080101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b01400103082060370400,526) else (0x30a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490406019d309101c03f09010710055b0a0231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711070722380a00,485)))) else (if page<46 then (if page<44 then (0x41c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f050101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc03111304190601019e2f854601c518186810084f050b0136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d02713b0400,502) else (if page<45 then (0x19d2fa002b12620020810055b0a0133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09081f0702019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e480901019d2fe10401ec040b09131b0a0709190d02180b01140a07070806140a022f30a25d3004018c3f090817080a0c02019d31d12b0c0f0a070916030a02019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c1020060102d20810030702cb0711070903142108032f8602d21809031b060502cb07180c1407110949090204872f8502cb1f04082f8502cb071809032d1008390a022f8602cb040b1c1b11091930170b01039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808303f0400,654) else (0x1e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f030432cf018006027010061008032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0203d930d901800801990e060201f708061b07050204862f8603b308390a0408080133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff0302040404019d309101c00145050502a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f06030815060202d0010801c8071909080f065b400900,546))) else (if page<48 then (if page<47 then (0x41c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c1707012d03d92f8602cb1f09031b12070908091e120f0201ff05030911050201a00f02070a050235ad0184010b1007060234b3770f120116410700,527) else (0x80102021002016020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e60410400,323)) else (if page<49 then (0x20010308040c0301028f30e11b02db6f0503072109021b02cc02018c04031b02d10189030332c51b02ca20205006031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b32030331c402d60202022e2e0702338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906010f070161081906023393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a01802012010470300,448) else (0x33fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b040001800101019d31d9503f04025b01b333c6221d050235d301032d35a8020331e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020335aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d490500,359))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x35af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183024c0600,522) else (if page<52 then (0x1bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c042003011001030408184d0400,409) else (0x3910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240404f0400,360))) else (if page<54 then (0x34f2010101800101039a5a020101892e3483100641060230fc02db1006063b4207015b30fc02f101103106021807311041050102cf1b09033d0839070107010441010310311f03022eef02b33d43081722070106022003011c010133d70f0701610819070135aa2020480e140601411f0f130401080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411100502019c2f85038b2827100901570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b010312060103980105039404031110540600,387) else (if page<55 then (0x18001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d04580700,386) else (0x33ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010f0907090308130a10162a0b011f0302043807030e28090101021104070504030c1010220c021801c80f090709030c290903071107090305071118190a021f0908010e0a1818080201e333c7070809070902010c11080f06140f021a02b10612070302040f20100b035b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0803030d0f0702030c0d0209110502080a0f021f050c010e0a170111070a025b319702c80e1138090127090134c20103135a26030135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb025d0400,555)))) else (if page<59 then (if page<57 then (0x808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b0804020206020204041803012801020712160302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b0708210702030319090305141c080206070a0705040818180902010e09070908011f080302cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f070209021308040193019a010b130903080c071a050c0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed014039600600,498) else (if page<58 then (0x808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c70610400,349) else (0x33e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070001800101019d31d930203f050132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030335aa070107016906006f2ee50202592ee301800301028f01f731d91709030c1108072207010205070968120001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e02670300,403))) else (if page<60 then (0x2f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d70180030132eb0e122049080601018934b17e030233d70a0272040233ce09074037050233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c6206b0300,401) else (if page<61 then (0x18119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c40080134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0802019d31d10f090709030c0f0a071f030f780f00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e0261730400,464) else (0x1f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e117b0a00,468))))) else (if page<68 then (if page<65 then (if page<63 then (0x19d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e014101860600,532) else (if page<64 then (0x1e120e01090606041c140c0309040f070302d901070289083007080505070104010131e801e10f2116020f070302bc019d31d10f090709030c0f0a0b04019f29110804042d31f202b8030e2a060107071f0b02090709030c1907031c090202c9100f11080710070333c907210f110117070f09027901e702080e18060307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f113008025b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807210101870900,514) else (0x1c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040501913f0a03060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a15070301b60d040f0a1006040e0a07050a0a0709050a0a02510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f070307110604100f3803051220060106050301d70a1a04040302d90804200c04060402ca460307110505019401c0042c010303070302b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af1819100f050501870800,502))) else (if page<66 then (0x1ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050302c80709030c050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f19100f0a01870a00,496) else (if page<67 then (0xe0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5070709071201870700,475) else (0x401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208070504110707020b041907032001c018070514060331a402a50106050c30070401c0032d03042d32fb01df0305338701d002052e2d32f901c01f050501c31c02052e2d34b9100305071108090331c401b60a1f120504070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e022001870400,494)))) else (if page<71 then (if page<69 then (0x1a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec01070291040c040b030601880800,575) else (if page<70 then (0x80403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b00080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072101880700,446) else (0x1e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927181807018a0700,484))) else (if page<73 then (if page<72 then (0x201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d018b0800,426) else (0x40010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2021040401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c0202202004018d0400,377)) else (if page<74 then (0x2020020220010310101003012f8502e30709030c19100f09012f8502cb1f0903080c1111090240010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f070232900104101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b0c018f0700,450) else (0x402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a201001910500,406)))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then (0x2ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a818040311300601030903190308040d28090102a10303152904061e01940900,428) else (if page<77 then (0x1a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e030809012f8502d208190f1811070801400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11090502070101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c02018060101970600,415) else (0x20200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010333ef010401b53393020402af1801100402020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c21220801400102082001990300,379))) else (if page<79 then (0x4023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d0316050307010202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03019b0600,428) else (if page<80 then (0x40100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220023e019d0400,460) else (0x34fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c01a10400,354)))) else (if page<84 then (if page<82 then (0x1ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a60700,421) else (if page<83 then (0x1fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a210e01a90800,433) else (0x30309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f09182001ac0600,411))) else (if page<86 then (if page<85 then (0x1c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b1d01b00700,428) else (0x21e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b00711030502b007070a0707041e080101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202a5071f04020b11070102b7180702020d08090801328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a030701b70900,515)) else (if page<87 then (0x1ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e3001b90400,454) else (0x100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff030204083001c00700,370))))) else (if page<94 then (if page<91 then (if page<89 then (0x101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050132d401f807031e0f060120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100201c70400,322) else (if page<90 then (0x2be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc0700200102040102021001cb0300,333) else (0x31a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed040201d40500,341))) else (if page<92 then (0x2b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec01db0300,341) else (if page<93 then (0x1f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020308080801e90400,310) else (0x1c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f902970200,278)))) else (if page<97 then (if page<95 then (0x1bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd02bf0200,278) else (if page<96 then (0x1910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df0200,278) else (0x18c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d8010101990101019502ff0200,276))) else (if page<99 then (if page<98 then (0x4e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a70200019003a10200,226) else (0x2c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015103cf0200,216)) else (if page<100 then (0x18701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f03f90200,265) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200,35)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6407 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6407, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨293,0xdebea6f4d99d012584001f00e807083601aa0c104881f40e005701c00a4032005,36,0x24124eec90810011c34541c956026b303860346fc186230be62d8c4f8b4a1692272409298f11afa5a387248bcb24fe5d24bf700f61ed66374c6f18e0238a4dcc7670071⟩,
⟨293,0xdd5892c2000f807403841b00d506082a012207d02b80e0032005,41,0x165c1eac4f787ac9223244260d49ea927b200e617833f8b4a0a5401184e489ca01f616c40978c2b024a04fc0388805026849f06b90d7d179649fcba49770320c3dacc6e98de31c004cc8e29373⟩,
⟨6407,0x33a024b08003841b00d50648304160091,25,0x182926e860609c293bb1bce386c70d0f9e1f2e2c4820f92a02d1c392424d8bcb24fe564c7b598dd31bc63808e29373⟩,
⟨6408,0x364212808c03e01e406a03401900ae03801b80a4032005,9,0xeb81dea397c2de02a7024835c80388157⟩,
⟨6409,0x34d810007c03c41b40d606803041740b0057829814009b048821c080036,15,0x5a604cb104f245061547ca986131782d2ca738b4a169254e04e49009⟩,
⟨6410,0xdebea6f4d99d012584001f00e106c035418209103e81c00d005701c00a4032005,44,0x305c4dd0c4f902c24f637e0b278ca603886420c8492ac04d663d0c788d7e1afe35f4b4716921c922f2c93f97492fdc03d87b598dd31bc63808e293731d9c22d803e03310bce2a8856295930f60014c0389770⟩,
⟨293,0x6eac49610007c03841b00d506082a012207d02b80e0032005,46,0xc8494651a4e62940db0b490a48272407d85b1025e30acc8507b0116c014c03e0071027e2a884028134320e3a780928f6b31ba6378ac98ac531c004cc19885e7238a4dcc6b90d7e1afa5a385e5927f2e925dc0bcd1906⟩,
⟨293,0x375624b08003e01c20d806a830415009103e815c032005,36,0x30c460cc9f791e127764b709d903a10c8200a402501ad194c37e0039189f185263b459b190731c02014401859215281de809280f631de63c86bf8d7d1c922f2c93f9906⟩,
⟨293,0xdd5892c2000fc07083601aa0c105402440ae019,41,0xd6604b413c826a8229044a271058318e016a46378c2f98dd2a702a5010f020a0fca3d9800d801c0000006809285be2efa5d247aa19060662179c8e2937331c863bcc790d7f1afa5a385e5927f⟩,
⟨307,0x1bd7ce884001f20e106a83201820b004881a00c005702000e0032005,14,0x5a4989f138837e409781322e9263bcb47127f1852639cc790d7f⟩,
⟨95,0x6f5b3a224b08c04001f80f907083601aa0c104881c40ae04901c0064010005,39,0x3430bef8cfd2f303308677005f194c3d5861c8df91ddc3d60c4f8b48169214904e209ca01f604bcc7798f21afe35f4b470e492d263a78587127f179616c47a98efa31e263b4c738d72⟩,
⟨95,0x6eab3a224b08003f01f20e106c035418209102b80a4032005,42,0x59f989f158437e440e8ca6056830c0bb680642e8c017c09985b118523b8474f1637161e2c38abe13731ace35f4b470e49179649fc75c0ecc31de63c86bf8ef81ae45a48038859231e863c4c7698e7⟩,
⟨285,0xdebedf33a224b08003e01c20d806a830415009102c015c032005,33,0x146504f83a747b298a530e604c4938985e169254e038489c4023a049003d97702e920cc42f391c526e635f4b470e49179649fc0388592100663bcc790d7f⟩,
⟨305,0x12584001b40c105c02c0140086,7,0x2d40c2f8f671ecc47149b98bcb⟩,
⟨307,0x674449611808003841b40d8064830412205802b80a4032005,22,0x3848f9527143f9858901312a702710092007b26e60cc42f398ef31e435fc6be8e49179649fc2c912a0⟩,
⟨636,0x1baada76b1c2320f803e81d00d40570148064014005,20,0xf3007a4029807c054c215c53417ec2eda5d90ba397462e860078038859202ae16f079518f4⟩,
⟨95,0x19d112584001f80e106c03541820a8048815c032005,50,0xd682c6194c5e5c6fc17eb313e29dc5a48c291d3a271029205270266049012d027c1e243d4c08e85bc1e54017c75b0efa31e863c42c900711d7063b44018ecc31ce0cc42f398ef31e435fc6be968e1c922f2c93f8ef8024a35c8b4900f6⟩,
⟨285,0xdebeeab3a024b08003e41c20d806a830415009102b80e0032005,29,0x2f195063c41cb0ee310f4248c03e007d00e2201409a17700662179c07b0ac5320e2c3c74f0b0e1bf2627c59b157c179635f4724927f⟩,
⟨307,0x37adbaad36e7404960fc078033019009803401800ae04001c0064020005,32,0xbec0df41fa839904dc0140bb197482f445e6cbcc97952f2833080300f53035a3b8c77d05b100e43298c788c2931da179c6b90d6731e435fc07b18e0⟩,
⟨1470,0xdd56d3b4d811807803981b40cc06402a00fa07603401900ae03a01c00dc032005,27,0xd8c44d809910f423243c4176c2ed41e581538cc212b4329873c8ee118562ff8271012f024814346b90d671afe01c40ab8805⟩,
⟨6410,0x69b04961fa0f004001f80f907083601aa0c105d02c0122036,22,0x9ba13bb27bc386c70d165c255a5918c14958530bc2d205a509c913944dccb470bcb2d2637e4724927f⟩,
⟨285,0x49610007e03e41c20d806a830415009802b80e0032005,47,0x5d1cbb705be054e3d4c73c98fc09c41434c85015700e23ae04028ece026604746b3968e09363be00928d72158a564cc838b0f1d3c63206fc989f1c923c5873a96e02dee5598c610b0e24fe5a4859b157c1796017c6bc0d7d⟩,
⟨285,0x24b08003f01f20e106c03541820a804c015c032005,51,0x2b3c66117f61ddc3d4c6e597952f34386803012ad1dc63be8ac28072194c63c45a40c2931da27283e188050b3c16485488a85023a37e4c64189f1d3c2cd85878b0e2af85a4c6b918ef31e435fcb470e49179649fc0929593320e017c6bc0d7d⟩,
⟨1250,0x6ea81f00da06401640ae019,4,0x1e5417082de0d67⟩,
⟨1470,0x37ae24b08003f01c20d806a830415009802b80e0032005,44,0x2cb859189ef1585200c4890c1a985e319049ec8038b4a169219fc4e489ca0a5409b8092007a00e2201409a17490662179c5e5927f01ec564c7b598dd31bc63808e2937309c40474c83805f1afa04946bc168e⟩,
⟨6410,0xf207402c012408c04401e00e80700360148050010005,5,0x1795058c12e44220157⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6410,0x1b7cd4de74049611808003841b00d506082a013009103c81d00b005702480e0032005,31,0x5e5cbf582c614ee31ac75c07e2321406b4653127b0bea19fc31585240a4e09b802800fb025e179cc7798f21afe35f407b18e0158a01c8c7a18f1⟩,
⟨6411,0x17809404980f207402c015c0920380148064014005,10,0xf48a191ada0a5403e0a771088055c00f0072⟩,
⟨1470,0x34da24b08003f01c20d806a830415009802b80e0032005,38,0x2e0eb80fc4642cbf617972eda5d90ba397462e8664287880f531e543be8c7a007231e230a4c7683310bce63bcc790d7f1df035c8b4904e2023a641c02f8d7d024a35e0b4705be⟩,
⟨4731,0x1a6cce8092c23010007e03841b00d506082600b005701c00a4032005,34,0xb2e164627bc56148031224306a6178c640b4a169249ec80389c9139419fc295012404dc09686be968e179649fc6bc00f62b263dacc6e98de31c047149b98071⟩,
⟨6411,0x1baa10483e019007203801a80d2029,6,0x795085731e863c4615883d⟩,
⟨6412,0x375411907c03200e406a034016007403801b80b805a02900a0028010005,23,0x3ca853b98f40f4663c42598c2b17d606bc015839611263934153823a2e865d10bf61747052a055cbb69746⟩,
⟨6413,0x1a6c08003e01e20e106d03581820ba05802bc14c09b048821c080036,3,0x6424956127f⟩,
⟨95,0x24b08003f01c20d806a830415009802b80e0032005,70,0xa1f941e29843b84a32990d1bf05b80c5598a5313e2d2c78a0bee169254e025c811f1d10272444981e900fa643045307b0116c21e814a807c321604fcbb697642e8c5d10ba1927b02ae01c455108051d9c16f819885e71ae435f8b490e49179649fc00f00f6158a564c7b598dd31bc63808e2937309c40474c83805f1afa04946bc168e⟩,
⟨95,0x12584001f80e106c03541820a804c015c032005,11,0x63c4c7a18ed1e5420142d2059200be04740928d78⟩,
⟨95,0x92c2000fc07083601aa0c105402600ae019,22,0xc6f18e031ba16643f2801b0038006802f8da831fe04948e293731ace6390c7798f21afe35f4b470d78⟩,
⟨285,0x6eaf3a210107e0384182057014806c032005,33,0x6121d040aa872d00f30c162a980400ede30045dc04238f591ea864181988f5f2ba003d8038859202ae2178c7898ed31ce573476618ef31e435fcae70d72⟩,
⟨285,0xce8892c2020fc07903841820a802b8064020005,41,0x176207ea17e4bf60265008c02005358a610b78299475c0f2a1dc63be0c7f811d10bc3be8c7a18f10b2401c4c7688031d98639c9b983310bce35c86b398ef31e435fc7248bcb1ebe5738ae680f6⟩,
⟨293,0x1bd7dbe6a6c1f00e907083541920ba058026c12208703e81a80ae03801b80a4032005,17,0x1028194c58280e20e7932103ae06bf96922e9263d0c7882a72ee0055c0388e9e⟩,
⟨1470,0x2fc08003f81d80d605e,3,0x373075e8ebb⟩,
⟨293,0xdebedf353624b07c03a41c20d506482e812208704001fc0fa05902b810007403801600a4032005,25,0x66a0bfc1ea40f4977f2eca049419105be1acc35909b98d7d003c600803d974900f80cc42f382951d3c055c0389770⟩,
⟨293,0x1babd4de74049610107083601aa0c906082440fa05701c00a4032005,50,0x33507a92efe074c19105be0a4c149c092004604b404944068ede1dea0a5403e007d108e3a7893e03310bce35c86be9692179649fc7af95ce2b9a007807b0ac52b263dacc6e98de31c047149b98f592ba05d24bb81802320c01c40ab98f1⟩,
⟨293,0xdd5e9b73a024b08083841b00d506082440fa05701c00a4032005,33,0x2ce108016f861c8ede1dea149829205271394298c07d812f0b6230a409298f131da35c8c790d7f2d243d7cae715cd1eb25740ba4979a2fdc6008c830071⟩,
⟨2339,0x1babce8092c2020e106c03541920c105402440fa05701c00a4032005,63,0x2c185780cf6245a1eb41550ced2cb639ec87410ea229a60705f71003005240241cb0ede1d5a1ec045b087a12463bd4c581873052a01f003e88471f3c3a787f3127c25400cc42f38d721afa5a4893f95ce2b9a03d87b598dd31bc63808e293731eb25740bb81802320c01c40ab8ece154404945629593⟩,
⟨293,0x1babce8092c2020e106c03541820a804c02440fa05701c00a4032005,67,0x4f78b2d9006245662b4c1b89b70f6022d8b4896eb052a01f0b278e661d5a21008038ca8035e2fb89ea95381dea19fc01780290a5427245318046073203ec09785b1185663c4135813f12462a88767012502ae01c419885e71ae435f4b4915ce2b9a03d856295931ed66374c6f18e0238a4dcc7ac95d02e925dc0bf71906⟩,
⟨2339,0x37afb4ed646a6c3900d806a834019208804382000fe07d03881a009a005,14,0x67590e81958453468615e51d04399072f8cc203885f84c7a18f1⟩,
⟨4731,0xdd5ea6f3a024b08083841b00d5064830412207d035015c070005,43,0x5bb0b700ca121d043a8c0c90282bc2593c8138ca612463ae07518ef530e6299c7cf0e9e1fcc49f09500d721afe35f4b47169224fe3d7cae715cd2b263dacc6e98de31c047149b999061eb25740c7a18f1⟩,
⟨293,0xdd5e74049610107083601aa0c1054026012207d02b80e0032005,33,0x6618bc3ae061c8ea31dea2728531812f0b6201c8614927b31e863c4c7687e2100a04946b90d6731de63c86bf96922b9c57347ac95d02e925e68bf71906⟩,
⟨4731,0xdebed3b5379d0133092c1fc0fc07083601aa0c9050024410007f03e81c40ae005,24,0x21d059708140ca9194c561449198c830e63e7874f0fe624f84a806bf8d7d2d1c564c7b598dd31bc63808e29373⟩,
⟨293,0xdd5892c1f80e106c03541820a804c015c032005,40,0xc6317861c85b100e430a493d8ede31e863c475c18ed13943bd44028ad20b3c16902c90a91150a0494bfd979a1eb23d50c830d7231e435fc93f8f5f2b9c5740ae6811d00be126c6bc1692⟩,
⟨4731,0xdd56b1c2020fc07083040ae03a0148064014005,28,0x6423a04bf401d1101a29a8092007c00fa29842de0a6510ce3ca87718efa31e835c86b38f5f2b9c5740ae6801e31fe01c42c90157⟩,
⟨6408,0xd36083010007f03e81c40d004d01d00c0048005,8,0x6c6226c04c887a1198244c66117dd⟩,
⟨6413,0x1ac611803a41c20d506482e81600a004d824410e04c,14,0xb7616e0194243a0875181920505784b27902719505a38b4912a0⟩,
⟨6414,0xdd569b02020fe07e03e01e00d506082a00f0068030016809a03a0148064014005,14,0xc840f581ea65db0bb8007d12423758797968e2d243d7c0ab8ece⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6413,0x6ea849610107e03841b00d5064830415009102b80a4032005,57,0x9b52182614ca6f952b30302d34a9c041c27aa27244e5067f0a540490023025a14c216f0c87190d2b0a63207cf0e9e24e23f9893e12a01ace35f4b470e49179649fcae715d02b9a03d8ac98f6b31ba6378c7011c526e601c42c918ed31e249ec562811d09365a4819885e7⟩,
⟨6414,0xdd569b049610107f03f01f00f2064030415007803401800b005702480a4032005,20,0x1872272816781242f305d1c7ac0f532edc5dacbb8013f1e5437587978d721ace01c42c90ece⟩,
⟨4731,0x12583f01c20d806a830415009802b80a4032005,57,0x7a90cd43d38029807c1e205db4726977e2ff812e4bf597e92fd017d46c1862b0058149829380460732096803d827a02522984c870c2b10dc1388c868ece31da63c493d81570b2401c419885e71ae45a387248bcb1ebe5738ae815cd01ec2b1408e805f093635e0b490125⟩,
⟨6413,0x1b4ed646a6c4121c80b803601aa0d0064822010e08003f81f40e80710340134088024,13,0xceb21d032b08a68d0c2bca3a087320e5f0ed03308c7a18f1⟩,
⟨6413,0x6d3b53620910287202e011807083601aa0c905d02c014009b048821c10007f03e81d80e807103401800b005701c006402c005,17,0x5021ba4301470c90282c9e3298c86807700e609686bf80f61f2e3f98b4712a0⟩,
⟨6413,0xda7674049620910285c02300e106c03541920c1054024410007f03e81e40e206802b80a0032005,43,0x53403dd8b4d02b04f540a215380cfe18ac4b587c30a141434c8698731f3c49c47f312a01afa5a387248bcb24fe63a45518ac531de63c86bf95931ed66374c6f18e0238a4dccc7688050b4816f07880d73⟩,
⟨285,0x92c1f80e106c03541820a804c015c032005,47,0x30e44e50066025e01c8614990d2f2e5f787ac0f532fd65fa4bf417ee14d629842de05a41d1c3ca87718efa31e863c475c18ed0fc4201493d8ef831fe049408e8d721ace63bcc790d7f2d24126c6bc0f5f2b9c5740ae6805f⟩,
⟨293,0x3757ac7ce8892c2020f207083040d405701d00e0052008,16,0x568207475c0ede1dea5dc0423990631de63c86bf98f410bc5734ae70d72⟩,
⟨95,0x4960fc07083601aa0c105402600ae019,39,0xad0532881d1d703ca87718ef8024a638042f0efa31e82b10c6f18f10b24637410518ed0fca3afc00d8000003a006808e95cd2b9c017c19885e7238a4dcc6b918e431de63c86bf9692⟩,
⟨285,0xd3767442000f907483841b00d5064830416009b048821c0c0040,8,0x27142cfc58916342d1c5a4893f957c⟩,
⟨4731,0x19ba12582ec130018,5,0x5610c4018882f39373⟩,
⟨89,0x6eaf3a224b08003e41c20d806a830417409104381f40ae029,31,0x32986fc8060313e3aa459f805900e830a408e8e9e161e2c38abe13731afa5a38b490e49179649fc00d0ecc31de63c86bf98f131da639cbcd1906⟩,
⟨285,0x1a6ece884001f00e106c03541740b0054028013609104381c80d2060,17,0x186e1f2837b8c0e8f9720a63f98950085e1d3a3a78b470ecc100663c4c7698e7⟩,
⟨6413,0x92c2000e106c03541920c104c02440ae018,21,0x561270a4eec70d8e1a1f2e3f9858912a026e635f4b470e49179649fc2ab927b31c863bcc790d7f⟩,
⟨6414,0x674429012808003841b00d506082c012207103401800ae04902000e8052005,15,0x627c6fc0b49194c0ad8030081d31de63c86bf968e24fe63b4c738074⟩,
⟨6415,0x6dfb58e1780a404a01f00f003e81c00d406802b8124052005,16,0x58c06bc6000e5f14ee1e6014a8f101066310876f0eae1ae4055cc7a0074⟩,
⟨6416,0xdebeb203c010007083601aa0d005002601220600248090030008,16,0xa7001289dd8ca61c3437e0c7098e40034155cc7798f231da639cc700566⟩,
⟨6417,0xdeb81f40d80680328124048005,3,0x1db40d78e73⟩,
⟨89,0x6eac49610007e03841b00d506082a0130057,62,0x5178e5a29da644444a88b30f221e7002c0295056c271054a0b5216922cfcc31989f32204ab0c87990e023a0164bf7179a2ee03d50c830d7d2d1c3be4b490d721c922f2c93f98e61d98055cc7898ed154649ec29785e726e6639003a0c29321a35e0c73880331c0159800d055700be63bcc790d7f⟩,
⟨84,0x1baace8892c2000fc07c83841b00d506082e812205702480e8052005,45,0x9082fbe01500b717982f3430c00300e79194c5bdc78b0df92acc2074c4f98bf1dc62cfc5a58b0f161c55f0b4993731afa5a387248bcb24fe63d077d0074108463c4c7698e71d703be06b916921d9863bcc790d7f⟩,
⟨6418,0x67444960fc03c81c40d005702480e8052005,12,0x2de299440e98ef31e435fc77d18f131da639c6b90833⟩,
⟨6419,0xdebed382000e106c03541a00c1058026012207903401800b00570248100052018,22,0x5a489c4313e0a98c8817ee2ee05a3893f815731e863c4c7698e731c0159803a001a0aae63bcc790d7f⟩,
⟨6420,0x1b4ed9084a00f207403601a00b005702480dc052005,9,0x768035e5fa472f82a600b0055c03a0833⟩,
⟨6421,0xda7674425010007c03c41b40d006082e81600a004d824410e07903a01a00b00570248100074029,37,0x9962d30413cc2a92281f2a6184c5e0b4b29ce2a605a49538138864508048895116621e43ce07b0052a0a806bf18e602ae63d0c7898ed31ce2a8cc7798f21afe01d000d0833⟩,
⟨6421,0x6d3b3a210007c03c41b40d006082e81600a004d824410e07903a01a00b00570248100074029,18,0x2e17eb2f305db4bb7176a322a3b30c7798f21afe63d0c7898ed31ce01d000d0833⟩,
⟨84,0x49610007e03841b00d506082a0130057,45,0xf101ea66454c8992ac1dc264487950c4c00a83ae077c084200b230a4c868d671afa5a38b490e49179649fc6bc052f0bce4dcc00d05571d98200cc7a0efa31e263b4c7398e00acc35c893d805f31c863bcc790d7f⟩,
⟨89,0x133092c3200da06482e81600a0048821c0fe07d,5,0xf562cb8409c81f9373⟩,
⟨2339,0x37afb4ed4d89984960fe07e03841b00d506803241740a0048821c10007f03e81c40d0057,18,0x874165c205032a465309232b0a61c0c61981a303001649b98d7f1afa5a3800d0fe6⟩,
⟨4136,0x1babce8892c2020f207083040fa05701d00dc052005,23,0xdac0360879024a059441501572ee0641840e8ede108e21787660d722b9c63c4c7698e72b9a63bcc790d7f⟩,
⟨2119,0x6eaf3a224b08083f01c20d806a8304174091043815c074029,33,0xc29124630e84e510281a4e242840e8eb81dbc3bd4bf088471eb23d50c83169224fe0068c7a0f5f2ba02178ae695ce1d9863bcc790d7f31e263b4c738d72⟩,
⟨2339,0x8300fa07101800b404800c,3,0xd8c44d88a4⟩,
⟨4136,0x369d9d107f02000fa07903881a00ae03a014809c04800c,24,0x1cdc397c4898794119821e449197de1eb05fa8bf597ee14c863d077d18f131da639c6b90833103a63bcc790d7f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨84,0x24b07e03841b00d506082a0130057,83,0x4b1cc0e964f25c0400c6530b5b201232c8a9c08b3160c244c4e215e50f281ea43d687601206399072f8e721e2835905330d6330045fb8bf08f4d1ea640a0938806c18520580150191214ca20744198eb81dc63ca877c084710bc5734ae815ce1ebe0150551927b1df463d0c78815731da200c76618e731cc0068c7005570a5e159802f85e726e635c8c7218ef31e435fc6be968e2d242f2c93f8d78⟩,
⟨95,0x674449610007c83841b00d506082a4140057,10,0xc3193eb29382c346bf0d7d2d1c5a485e59488⟩,
⟨2119,0x19d112584602000e807083601aa0c105482440ae019,26,0x8a118491388618009793eb18522c787f91192238a4dccb49001717966390c7798f21afe3f94098948824fe5a386be98e7⟩,
⟨6418,0x69bb3a210007083601aa0c906082c015209b048821c0c0040,5,0x138a16242c7c8e2927f⟩,
⟨2119,0xdebe74449610007083601aa0c105482440ae019,35,0x6b41638ca619d637e07ce989f206e2d244e2012f0b6201c861499121d3c211cc7698e726e6392400b8bcb31c863bcc790d7f1fca04c4a44127f2d1c35f4ba4979a⟩,
⟨6419,0x2300d403c81d00b805802a4122087,3,0x5b8082390d1⟩,
⟨6422,0x6f5f58fa6d07c03c01980c8034015c032005,12,0x1dbc01802d20072194c04c861498ed1ae463c86bf979a⟩,
⟨6423,0x37afb21d3668f83500f807902c015208804381f40e2068032015c09e019,18,0x50c078d13901ec03f38bfa19f61fb4a170e5f1cc83ae077a85bd1ae421c4bf70ece⟩,
⟨6424,0xdebec87537a6cd1f08c03500f807903a419c0cc05802a411008703e815c032005,19,0x35b453b8e5f1e2016f02d20eae1d44645c0e20ceb194c35fc77c8d722fdc3a78a548ece⟩,
⟨6425,0x1bd7d6388c035010007c03c81c20cc06403041740b0054824410e07d02b8100074019,28,0x18fe06b45f882c9059c16c40390c2b32304aa06938b2e1f8c4020551191631e8005cc7218ef31e435fc7f2979a1d3c52a4c899488⟩,
⟨6426,0xdd5892c2000fc07083601aa0c105482440ae019,43,0x349c59702c91f8c40202d88072154406b461598ed195063c4c8c8e9e322637e0c24989f16962c3059b19072b262b14423979a1ea86418b490e49002e2f2cc7218ef31e435fc7f28131291049fcb470d7d⟩,
⟨6427,0x1baace8892c2000fc07083601aa0ba05c02a414009104381f40f20570248100032005,28,0x2f2e0180bf58ca60b7a37e0771989f16122cfc9b98d7d2d1c39240390c6b1d703b30c7798f21afe3be06b9169231e863c4c7698e7⟩,
⟨6418,0xce8892c2000fc07083601aa0c105482440ae019,54,0x6530c2e1bf033ac032189e20160994c3111000e104fac31014cf323631ac2d20f531e543be8c7a007231e2138875c0c2931da211cc89005f1d98639c2f393731ace392407b001717966390c7798f21afe3f94098948824fe5a386be98ff1df064686b91692⟩,
⟨6427,0x33a024b0cf04601fe0e1060828011c05801c0064028008,5,0x12240a5419fc12d025f⟩,
⟨6428,0xdebed3b643a6c0d402c011007903b01c40d005802b813c070028,9,0x78d0f602fe867d87ed1cbe399053717ee⟩,
⟨6428,0xdebed3b643a9bd3606a019c0cc058022010207903881a00b005701c00a0048005,8,0x2ac397c7870d6d323833ac6530d7f⟩,
⟨6428,0x37afbaadbe6b1f3a024b0d404001f80f807803841980c806082a412208703401600ae019,42,0x615991c00e401ccc8d983530bc4aa077613ef165c29ac7e310081d7016905510ece1e5464587718efa31e835c86b3927f10e203d800b8bcb31c863bcc790d7f291035f47f298ff158a564cba497ee⟩,
⟨6428,0x1bd7dd56df33a024b0d404001f80f807803841980c806082a412208703401600ae019,25,0xd27165c0b247e31008035a01c85510c2b31da32a0c78991c2f34005c5e598e431de63c86bf94881afa3f945629593⟩,
⟨6429,0x1ba9da76c87591a9bd1f08a42e00ce066030416008e04381f40f20710340140050005,13,0x14ed24581ef845b01c011783b706860907198433ac6530ee9⟩,
⟨6428,0x3755b7cd63e7404961a808003f01f00f007083301900c1054826012208703401600ae019,43,0x1980390c2b323a61849540d2727de2cb87e310081d705e5cbef0aa21d9c5fac09985bd0b483d4c7950ee31df463d06b90d671c92126c93f8871002e2f2cc7218ef31e435fca440d7d1fca2b14ac9991c⟩,
⟨6418,0x49610007e03841b00d506082600ae019,61,0x78100501f9c1d089c921f05e64097981c059209f8c310d2727de2cb87e3100800e42a880d68c2b31da32a0c78991c29523a78c898df83092627c2710b4b16182cd8c839593158a644877c191a1fca03d809880171ae4359cc7218ef31e435fc6be968e2d2439245e5927f1af021c4a440054⟩,
⟨6426,0x33a20f807803200d2057,12,0x1dbc31786300c291ae43b30c7798f21afe63c4c7698e7⟩,
⟨6428,0x674449610107083601aa0c105482440d2057,23,0x2cd4c16184827d63da07b3119b1fe4646874f11c526e663bcc790d7f1afa5a38b490bcb24fe5220ae715cd⟩,
⟨6429,0xdd584041c20c103c81a00ae019,2,0x53385a4⟩,
⟨3722,0x37579d112584041c20d806a830415208703e81a00ae019,33,0xc3a1394019809785b100e430a4745001a1ace35f4a440f5f1eb25740ba4979a320c3b78c7898ed31ce573475c0ef5323a5a48ae70d721d9863bcc790d7f⟩,
⟨6430,0x1a6ece8870035019a06d03241820ba05482440f0040,3,0x2cd47598ecc⟩,
⟨6431,0xdd5ed3b58e24b080838418206802b8124032005,17,0xc3a139401980978d672e925e68c830ede323a35c8ae715cd05ac0cc42f385b1⟩,
⟨3722,0x1babce8892c2020fc07083601aa0c105482440ae019,58,0x6e90e190a0e593c50d0ca6139430c061d0d27059c08c410f0000323e16c416b0c29323c4facc16189b30be61207b40f661d143ae076f0ef5323a5e687ac8f54320c0cc42f391c526e635c86be968e2d2439245e5927f29105738ae815cd1d9863bcc790d7f31e263b4c73991c⟩,
⟨6430,0x6d3b3a224b07903841b00c906082a4122057,21,0x184816543d989f58ff2233652688b391c526e663bcc790d7f1afa2f2c93f948831e863c4c7698e7⟩,
⟨6432,0x369dac7125852023007f03e81c40d005802b8124032005,8,0x18722728033012f1ace0b5819885e7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨3722,0xce8892c2020fc07083601aa0c105482440ae019,54,0x2f685ff099a141412d18dd0462087800d8000324008e416b0c29323c35ccbcb8f531eb05fb0bf597ee14d429842de05a41d703ca87718ef831fe3a28c8e0efa31e863c4c768ecc31ce0cc42f391c526e635c86b398e431de63c86bf96921ebe5738ae815cd⟩,
⟨6430,0x33a024b07083601aa0c905802a4140091,12,0x292c3e7893e12a02d243f947b598dd31bc63808e29373⟩,
⟨6432,0x67404961a908083f01c20d506082c0152091,37,0x11e823f84dd08d613d52a6c1070b370b4d1f3656147c91861303860c0c0698c330526124c25184b3090611cb47049b179649fca4415d02b263f947b598dd31bc63808e29373⟩,
⟨6433,0x3500f207402e81700b00548244114087,7,0x46ac85f142c227a42d8c898fe5⟩,
⟨6434,0xdd5edf358e24b080838418206802b8124032005,15,0x30e868589ca1d7004bcc8f8f5f2e925f84c830ede1ae45738c8e95cd⟩,
⟨6423,0xdebec87537a6cd1f08c43500f807083541600a9050026c12208e04381f40e206802b8120032005,10,0xc8b8ceb03883e74604181d1afe5a38b490fe5⟩,
⟨6424,0xdebec87537a6cd1f08c03500f807903a41c20d105802a412208703e815c032005,4,0x32304a989540fe5⟩,
⟨6435,0x6f5f69db21133092c1f408003f81f40e206802c815c07c005,10,0xe20ca91cbe33b87410ae315cc35986b21802⟩,
⟨6423,0x3757ac712586a02020fc07083541900c105d02a412208702b80e8032005,62,0x732076f0fda01dc3bc87b004b413e42790a1a0a1a648c2cf09c82a6c3fcc5831819169a442c7ca99182b0a6320c8b8fc620103ae05510ece185630a4c910ede31e863c86bf968e179649fc4388f5f2b9a03d87f28f541eb25740ba4977d320c3bd4c8e8e9e324252206be91c526e65a48ae70d72⟩,
⟨6423,0x1babce8092c2020fc07083541900c105482440ae019,34,0xb2e0f561f3a107859490bf139227280978aa2185663b4c7899172e923d647aa190609362f2c93f95d0158a564c00d8fe51ed66374c6f18e0238a4dccc900d7d⟩,
⟨6424,0x24b0a404600fe07d03881a00b005702480e0032005,6,0xdb0c390a48272807d812f⟩,
⟨6429,0x6a6f47d9d012588c42e00e106d028012208e04402000fe07d03881a00ae048,17,0xcfd1a1833ac6610d271f3a30207cf181d1afe35f47b598dd31bc63808e29373⟩,
⟨6435,0x3ec0fe07c03dc1d20d6,2,0xb4c16f7⟩,
⟨6436,0x19fcce808c04181a807b03041780b7054828012208703e81c404800c,4,0x124622404af9046⟩,
⟨6436,0x1b4ed90e9b33a024b11808304121a809b04601f40f607083681820a904881f40ec07403881a00b005701c00dc03200c,35,0x1da07370e640fda1ec02790b06169a3e549569536324801dc039825a0a1a2f2c93f8871291003d800d98e81f8c2a8856295931afa3f947b598dd31bc63808e29373⟩,
⟨6429,0x358f9d012584041f80e106a83201820a904c02440ae019,69,0xb29217e10704e489ca3248648cac298c8317864748040aa2185830ac61499181e2035ccbcb97de2eee3d4c7ac17ea2fd65fa4bf417ee073229a853085a41e3a3b8c77d18f41ae4359c6bf18f21afe126c5e5927f1ebe5740ae68ac500363f9474f192132403dacc6e98de31c0564ca4416921afa47149b998ff09c4645cae7168e⟩,
⟨6436,0x6eab4d9a3e0d404041f00f207483041600a9048821c0f006002b8124032005,24,0xf165d1c4648bf5143004bc73d89c80f7c51743d807e720863adca1f8ef71e5437586b9087129103f9474f0ece⟩,
⟨3722,0x24b07e03841b00d506082600ae019,51,0x2d6c88013d50cce411833f862b139201180968a610b4864907e3100805ac2a8861598ed31e2647427119171d3c6484c90191e1fca3dac00d98dd31bc564c56298e01d145738c8903310bce47149b98d7d2d1c5a487248bcb24fe35e0a440054⟩,
⟨6418,0x2250a605201f00f007483601aa0cc04c01f40f0068032015c092018,34,0x96e0538258819706e595f42d220df00360e64198401806180eb81dbc3bd46b918e131c85a4876618f431e206b465318ed31ce63802b3001a0aae63bcc790d7f⟩,
⟨6418,0xdd588942000fc07c03c01d20e106c03541980ba05c02c014009b04c024411006802b8124080018,25,0xb4c1f2a3d645e68d62188464480e217ee2f4e5e687aa19062d1c06b465318ed31ce63802b3001a0aae63bcc790d7f⟩,
⟨6432,0x37af9d108003f01c20da05d02e01600a004d824411008703c81c40d005802b8134092040,19,0x3bb05a60d831f2a30005e681b52fdc5e68c7798f21afe3be8c7898ed31ce35c80d6801a⟩,
⟨6436,0xda76c8429208003c81d00d806802c015c088005,8,0x1cbe1da06b6815c1b065fb0bcc1795⟩,
⟨6413,0x24b08003f01c20d806a8304130057,64,0x2fd20de86c18bf11800026c0da992419843ba47890f53324030c075c0c4c1e3a3b8c77c1912035a32986fc189f185264685848b3f16962c78c868d671afa5a38b490e49291015708e2937331c200682ab8b0d24f6639002a0bcb24fe35e077d0d721d6c63d0c7898ed31ce3b30c7005661d1463bcc790d7f⟩,
⟨6418,0x7083601aa0c905d02c01520a004d8244110087,9,0x16dd292452447c90ff225404714b471692⟩,
⟨6432,0x6eaf53624b0d483f81f80f807803841b40c105d02a412208804382000d0057,34,0x76f0ae3143428bc5830cf613942d3467592ad1f363e74ac28f9230c26070c0698c330926128c259848308e4dcc6b90d7f1afa2f2c93f948831e23d64c011906⟩,
⟨6437,0x37afac70d403e01e40f005c02c015209104381fc0fa07803501a00ae049,16,0xf601e348218d6e1d042fd4a170e5f1cc806ec75c0ede1dea35c800d18f4⟩,
⟨6432,0xdd5ea6c4960fe07e03e01e00e106a83041740a9048822010e08003501a00ae049,13,0xd6218846494c9017ee1eb23d50c830d7d2d1c5a48a4418f1⟩,
⟨6437,0x1b22d4d892c3520fe07e03841b40ba054828012208804382000f207103401600ae049,23,0x5e5cbf581b6141e2fc44e50ceb255a349c7ce95851f246070c6198493096611c9b98d671afe35f400d18f1⟩,
⟨6438,0x37afba9da76c841fc0fc04001e40e206802c015c092005,7,0x397c0dd8d6d1e9a360c6b197ee⟩,
⟨6439,0x6d3b536148070834412206802c015c092005,6,0x3b8063179a349cc7a18f1⟩,
⟨6440,0xd3767444620da06802e81600a004d8244110087,6,0xa5990091f26442cc17181d⟩,
⟨6441,0x34dd9d10e006a01820b705802a414009b048821c08003a,5,0xaa1169a411881b1488⟩,
⟨84,0x12583f01c20d806a8304130057,66,0x72f815517ea056c0db0c392a6c64a47ca99272f2e5facbf48d631e243d607a99926324a3ae06260f2a1dc63be0c7f992018526448c8e15cd2ba03d7cc868eb61df463d0c7898ed1d98639c586801a31c0157093d85570a5e1598745005424fe2f2c2f391c526e635c86b398e131c863bcc790d7f1afa5a38b490d78⟩,
⟨3722,0x1a6ece883a01c20d806a83241740b0050026c122087,5,0x192820a63f98950168e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨6413,0x674440811808003e41d00d806a83401600a0048821c0ae04902200e0052019,17,0x3a12002008cc0e9551138804b42d880f600e263bcc790d7f2d1c5a480ab801a⟩,
⟨6413,0x6eaf3a224b08003f01c20d806a82e81500a004c021c0d2057,51,0x40c0c0e888f31d2627c0c08aa30a7064402a2052f009401d0c8681ad194c39346f892ac107620f041f8c291d1404742f391c526e635c8c7098e41afa39246bc0ecc10642d9402a18f131da639c0ab801a100663bcc790d7f1ea85d24c830e9e⟩,
⟨6428,0x125846017609802b8104052005,9,0x7b0e4e49ec19885e731c863bcc790d7f⟩,
⟨6437,0x69bb3a20e106c03541920ba058028013609104381e00e4070,12,0x1dbc58d0b1799281d143f98950168e2d2463c4c7698e7⟩,
⟨6438,0x37579d112584001f80e106c03541500a004c021c0ae019,55,0x1c8c8fe922120023d647f1983a303a18447cb989f0a4c149c29509c41bf04a9807d812d0b6204c8614992512401bf84ac007d00f64dcc19885e71ae463906be968e1c9235e0c73977030042950c86991c2e920068bf719061064200c5b2805431de63c86bf8f54⟩,
⟨6413,0x1babce8892c2000fc07083601aa0a8050026010e057,38,0x43c879e06d6236cc92806c1852058015001690a8814bcc930a54321a6470bf717892ee05d247aa19060bce4dcc6b918e41afa35e0c73883216ca01500ab801a100663bcc790d7f⟩,
⟨6438,0x1baace8892c2000e106c035414009104381a40ae029,39,0x4b24904986f25be43f08200ded2d266044c0e8620299e3ca88298e8a1fcc215c61492ac10d421084378e9e0bce4dcc6be8e4931e863c4c7698e71d703be06b916921d9863bcc790d7f⟩,
⟨6442,0x6eab3a210007e03841b00d506483001740b0054028013609104381a00c0057,41,0x2f11cf2519887501600540453453289582be43b9079518a530e63868b17963632503e5c7450fe625405a384190b6531e83be8c7898ed31ce055c00d08031d703be06b916921d9863bcc790d7f⟩,
⟨6443,0xdbe67441f80f006002a00d0057024806c032005,31,0x183446d85e92f0a5d287a9976c2ed45dc013a810a12b005d41560ee41ace20c85b298f41df463c4c7698e71ae4055c03a080331de63c86bf85b1⟩,
⟨6444,0xd0057024811007002400c8030010005,9,0x524058c03ecbca97460048009807b05b1⟩,
⟨6445,0x369da9b08003e41e20e106c03541740b0050024411408703401800ae04901c0090032008,29,0x15301c365420b531551313a62d4c5f98b7303a606cc0e181a303040041d0992c035a32986f897011afc35fcb47169231e863c400d12ac⟩,
⟨6446,0x6f5b755ac707e03e01e406a034015c092041014806c032005,23,0x25c0305812d096609f0bf697e91e242b645c60f53066220c877d0eb602ae3ae077c0d7201ec16c479518f4⟩,
⟨6447,0x33a224b08003f01c20d806a82e81500a004c021c0ae019,40,0xdfc05bc094801f2ee064b8795192d325616c419885e7238a20c85b298f431e263b40ab8eb81df035c8b490ecc00e830a4c951926321a01506bc0e491afa4dccc73880331de63c86bf801a⟩,
⟨6448,0x6eab3fd9d112584001e00e106c03541800a8050024410e07d02b8124060018,43,0x47fc4479001124660741c7189f07d037e095305fe194c236c030028b1dc8179c6be8e49093620c8c7a18f131da639c0ab8ef81ae45a4803a17982ec45db8bc2976c02d22d9400d1926100663bcc790d7f⟩,
⟨6449,0x1bd6ce8892c28010007883a01c20d806803301800a003e815c09c030,18,0x4e50f5611a23d607080ceb19dc35f47248b6531de63c86bf8efa31e263b4c738d72⟩,
⟨6442,0x19d112584001f80e106c03541740a8050026010e057,56,0x58a2fc46171931035a32986f89701255864c07950a542fd65e14bcc0f532eda5db0bb7177031d205a455185440a5e64bc03a0c293254179c8e2937331c835f4724883216ca0150c7a0efa31e263b4c73801a1d703be06b916921d986498c86880331de63c86bf8d78⟩,
⟨6413,0xce8892c2000fc07083601aa0a8050026010e057,20,0x2eda5d1803e991c24f62504c951926321a0cc42f398e41af0200c5b2805431de63c86bf801a⟩,
⟨6413,0x674449610007e03841b00d5054026010e057,46,0xa8097011d705b987ac028b1df039d45db0bba1ea6641815186c12e9201c4490007b07e64a0455e8758321a055c00d03310bce63906be9692093635e0766083210062d9402a18ef31e435fcc7a0efa31e263b4c738d72⟩,
⟨6438,0xd36e5dc3c011808003841b00d504881800ae041014808003200a,14,0x70d13bb254018fc61484cd0b060c10c70928231c863bcc790d7f⟩,
⟨6413,0x33a224b08003f01c20d806a82a0130057,52,0x2aa25bfc15b028b10a22ee8bb68f53320c1b04ba31749324c2b102c4928205aa6374c5f18b83164626c49f05571ed43dac7b3190d0662179c8e293731afc63906be968e2d2439246bc083210062d9402a18ef31e435fcc7a0efa31e263b4c738d72⟩,
⟨6442,0x35399d108083841b00d505d02c01500a004d824410e069,12,0x107e5b546148e9d1d143a78766080331de63c4c7698e7⟩,
⟨6447,0xdd5e74449610107083601aa0c005d02a014009104381f40ae019,41,0x190f2dae5b647ac86110a4c149c07d85b118526494490095800fa0cc42f38ef92d2435c876618f131da639c7af801a2e925dc0bcd180214a864a86be93731064200c5b298ef31e435fcbf71906⟩,
⟨6447,0xdd5e7444960fc07083601aa0a8050026010e057,41,0x36b10f264943cf0c2900d805800b482a011b01510297992f14a864a8c8e0ad92fdc5e24bb817491ea864182f393731ae463906be8d7831ce20c85b280541ebe64340ab801a100663bcc790d7f⟩,
⟨6448,0x6ea44960fc06002ec13008002b8104052005,9,0x6c132381c9c4a098e431de63c86bf8832⟩,
⟨6449,0x1baace8892c1f80e106c03541920c005d02a014009104381a00ae019,31,0x1f453289581dc83ca8b17963632503a287f312a026e60cc42f38d7d2d1c20c84018b6531de63c86bf98f41df463c4c7698e700343be06b91692⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨6443,0xdd5674449610107e03841b00d506002e81500a0048821c0ae019,27,0x4a4c970f2a2daa64ac2d88c293262179c766080316ca63bcc7a18f131da639c7af801a1df035c8b49192a1afa63c86bf9373⟩,
⟨6446,0x6eab3a210107e03841b00d506483001740b0054028013609104381800ae030,44,0x5e239e4a3310ea229a57c870c816005405b2c53295c01dc83ca8c6c18a530e658bcb1b19281f2e3a287f312a02d1c20c85b298f41df463c4c7698e702ae00684018eb81df035c8b490ecc31de64a8c790d7f⟩,
⟨6443,0x67444960fc07083601aa0a8050026010e057,55,0x21e446109231eb03b901c716d92daa14b079505fe14a823603718ad92fd65e147a9976d2ed85dc00b48c29325c1510297992b32543be0c9785e726e663906be96921c9235e041918f402ae64c000d0f5f321a3be8c7898ed31ce35c85b2880331de63c86bf8054⟩,
⟨6443,0x33a224b07e03841b00d5054026010e057,27,0x1b04490007b07e62af43ac192b00340cc42f398e4093635e0419080316ca0150c7798f21afe3be8c7898ed31ce35c87af990d⟩,
⟨651,0x19d112583f01c20d806a82a0130057,39,0x3d4c14597892daa1b8c79504d80b780c1013f86c10d84162416a98dd127c155c7b5992b1ebe643477d18f431e220c8c768b651006639c19885e7238a4dcc6b918e431de63c86bf8054⟩,
⟨6413,0x69b73a024b08c04001c20d806a826012206a034815c070029,34,0xd68027194c0e647288df10b6220ec41e083f185249f074f0d7231e435fc6be8e492b264a0c07b18f131da0b542b303310bce055c00d98dd31bc63808e29373⟩,
⟨6443,0x6d3b6439d012583e41c20d806a8324160091,3,0x58dc93e1283⟩,
⟨6446,0x37afa6dd1f674049610007803841b00d504881f40e006802b80e0052019,54,0x4db93d12a7219fc295189c1390011807d8df82c9e04bc2d88132185264acb49826b1d5c63c86bf8d7d1df25a486b90e4925063b34c7a18f131da5d24bf708b60f60014c5f70029072c220c03e007d2ee0055c16a83310bce03d800d98dd31bc63808e29373⟩,
⟨6447,0x33a024b07883601aa0d006482c0140091,11,0x3e7882a0fe62d1c5a487b598dd31bc63808e29373⟩,
⟨6446,0x6eac49610007e03841b00d505402600ae040,69,0x165c195253c0ac298c3245c413c9e8867f313a6268c4f89c8139401186fc01ad025e16c40990c29325e4ab0c97002920120e583d808b611062560029807c00fa6434bb817491ea864186be968e1c924a0c6bc05a71ed603d85b095931d9a0b542b303310bce055c40218e816cc63bcc790d7f00a8006cc6e98de31c00a2c8e29373⟩,
⟨6448,0xdd569b73a024b07083601aa09103501a40ae029,10,0x614927c10843a78c790d7f1afa4a0cc7898ed⟩,
⟨6449,0x3755ba9da76c873a024b07e03841b00d50648300150091034015c052019,26,0x3e8a6512b03b90795192f32564a8019885e71afa4a0c2d398ef31e435fcac9801b31ba6378c7011c526e63be06b91692⟩,
⟨6450,0x92c2000fc07803841b00d505402600ae040,67,0x2658c2c13d62ab619fc4e40f97313e3d60023012d1bf04a98c8c0f2a2f305d1c0998f5314ca5db8bb8007d12b03b906be968e1c92126c94185a700363dacc6e98de238a4dcc16a83310bce16c4614993132603ae077c16921d9a64b877d0d7231e863c4c76880431d02d98c778d7816c2564c02a18f21afe1598c70028b⟩,
⟨6451,0x3755ba9d9084a41f80f807901a80b005702480e0010005,14,0x2e0f122fd65e607a9976d2edc5da8bb80eb61d703be06b90f2a⟩,
⟨6446,0x49610007e03841b00d505402600ae040,66,0xa8194f031683284c4e989b1bf0593cb2b8ca61cc806b40d78bee32580e5845b088300f801f4c99992d255864c82d88c29326264c075c0ef8325c055c16a8efa31e82010c7898e81d9a63b45b30b610662179c6b90d7d2d1c5a4872492831af0169c2b318ef31e435fcac9805400363dacc6e98de31c00a2c8e29373⟩,
⟨6449,0xdebe68849610007083601aa0ba054028012205702080e0040019,27,0x38681ac0f97254001b017d8c29100a09942c1807b2eac5d2419885e731e435fc6be968e1c923dac07b001b31ba63788e29373⟩,
⟨6450,0x1ac7ce8092c2320e106c03541920b00488104052008,13,0x2ac1d3c64bc93e12a02506055c00d98dd31bc63808e29373⟩,
⟨6452,0x334420908003841b00d506802c0140091043818009a0490120050010005,10,0x70d189d2776606c3209001012e0e8401201ad⟩,
⟨6450,0x6f5b4db9d012584001f80e106c035412205702080a4040019,41,0x16e42dda5bd879505821d3c37c4653193425583b840ba8c29326463d0c7898ed1ae463c86bf8d7d1c92564c9418f6b01ec641816a81572e885db4ba3007b00366374c6f18e0238a4dcc19885e7⟩,
⟨6450,0x6f5b3a024b08003f01c20d806a82440ae04101c00a4040019,46,0x7ac0bb62a024ab07a996e410de3be8c78990b185649f04298e751d3c0a8c03e8eb805721b1040d0ece32645e1cbb697472e8c5d1003d815705aa0cc42f38d7d158a4a0c00d98dd31bc63808e293731df064186b91692⟩,
⟨1740,0xdd56d3b58f9d012583841b00d5064830015009103e815c082020,19,0x25603660ee417723ca874f192f325649f095018ef31e435fc6be92831df035c8b4918f4⟩,
⟨6443,0x6f5b753b4ed6466884222090a004001c20d806a83001740b0054028012208a03e81a40c005802481040740380140080028008,29,0xe101eb033ac5db0c2e0d5a056c3d99934008632986f892ac18c83a7800d8f6b31ba6378c8307e231de63c8c7a18f131da201456c9797⟩,
⟨6453,0x6ea41f80c005401f40e20570248104040019,6,0x2be0bad12b063bcc790d7f⟩,
⟨1740,0x24b08003f01c20d806a82a0130057,61,0xbf5058c397c0ad015d325a3b8cc9a8f2a0b0464acbc397972e8e5d18ba200720b86046461486cc1ea63be8c7a18f11d7063b43f1080532643be0c7f990632621ca8c970d721ace35f4b4716921c922b149418d780b4e63bcc790d7f2b2601507b580f600366374c6f11c526e61598c70028b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6443,0x674049610107e03841b00d50648300160091,42,0xb2315bb2a6c488c9109835303019fcb2e10030c9c43a080910710c824534b2793bb2be43864b6595c02c686360c398f9e1f2e64bc7f3127c25405a38b490e492b264a0c7b598dd31bc63808e29373⟩,
⟨6415,0x6eac4960fc07803841b00d505402600ae040,84,0x1a10488cb2e0cee245660dc65489b71e8a54e4b498dbb112a643c5f71007009417d89e887b0116c220c4ac192c0cfe18ac29509c81394593c029807c00fa0e6402300fb025e01ec09917fb2fdc5e68bb817491ea8641877c96921ae44a0c2d38f6b1ebe0b5419885e702ae006cc6e98de238a4dcc2d8856631c020fc614992b0d9835e06be98f131da2d84ac9828b1d9a2010c740b6631de63c86bf8054⟩,
⟨6415,0x4960fc07803841b00d505402600ae040,48,0x1eb06460b6c97982e8e3d4cc99976e2ee001f44ac0ee3321e20fcb4905a700366374c6f11c526e63b34c7a0efa31e263b46b902d5100863a05b318ef0662179c2d88c2932561b306bc0d7d16c2564c02a18f21afe1598c70028b⟩,
⟨6446,0x375624b07e03841b00d505402600ae040,84,0x3134386482293de29e059706548f44160c37303d808b60f521eb4b27805300f8397c6530845035e012875c008e0cfe18ac293052713943bd41cc804601f604bc53198022fdc5dc0ba48f591ea864186b916921c924a0c2d38f6b1ebe3b34c7a18f131da0b5419885e702ae2010c740b6631de006cc6e98de238a4dcc2d88c29325635f45b0959300a863c86bf856631c00a2c9560d782daa5b5cc8786cc⟩,
⟨6415,0x24b07e03841b00d505402600ae040,61,0x4b932283c4844a88932fd23d4c4418a6b025201f003e8eb832663ca8c980ef831fe64b8b6a990f0b6230a475b015705aa3be8c7a080431e263a076698ed16cc2d8419885e71ae4359cb490ac50b4e63bcc790d7f2b2603d800d98dd31bc47149b9856631c03d7cc9586cc051601506bc0d7d⟩,
⟨6446,0x69b04960a8040015c08203a01c0080032005,8,0x2e8a5e1403d86c41034201419885e7⟩,
⟨651,0x12583f01c20d806a82a0130057,39,0x13cb6b96d51dc62560c8306c12e923be8c7a058300e463c461498ed325c1ca8c87992b1ebe1b3000d85a731ba1598c6f1593158a638014591c526e635c8c7798f21afe35f46bc0054⟩,
⟨1740,0x1a6d08003c01c20d506402e81700b0054824411408703901a80d2049,10,0x76f0c5e2aee64846300e9e2d1c5a48c7898ed⟩,
⟨6415,0x10007083601aa0cd05d02c014009b048822010e060,4,0x1f2e37e0953168e⟩,
⟨6443,0x6f5f4dba3ece8092c2000f007083541980c805482440ae019,31,0x3e78a4e0bcd322c1b30a3e09c8025e5e68ba491c526e635c86bf0d7d2d1c5a48ac992831d9a3f94c7885b1035a3298c76801a1f0830a4c790d7f⟩,
⟨307,0xd36e8fb3a024b08003f01e00e106a83301900a904c02440ae040,24,0xb4c04cc75c0c641df06418c958d721afc35f4b490e4909363b342b318e000343e1061498f21afe63d0c7898ed⟩,
⟨307,0x24b08003f01c20d806a82600ae040,31,0x44f480794a9309244307cf0f921f8a4ab0099990f1fca2a6c7c2191e2506564c5628b6616ca4dccc7798f21afe35f4b4716921c9235e002a028b⟩,
⟨6450,0x8003841b00d506482e81600a9050026c122060,13,0x15f21c344540a4a989b30de3da47b31912238a5a488b392a0⟩,
⟨6450,0xcdd04001c20d806a83241740b0054826c122060,13,0x149521ac3dacc16982b31ba49cc9411932238a5a38b4912a0⟩,
⟨6453,0xdbf6b1c1f80e9064830015206a02080e0060020,6,0xb7206c02924524475218f4⟩,
⟨4179,0x33a224b08003f01c20d806a8324130057,52,0x25be4b0c86696912db661bcc3715e12c9e454c90490fa2180431480798113098607485c1053326a168c7bf072724f6250431014cf29d864c895011670bce4dccc720d7d2d1c3be4b490d721c9235e002a028b02663b30c7798f21afe63c4c7698e7⟩,
⟨1740,0x33a210007803841aa0c805d02c0152091045021c0d2057,10,0xa44991a0d9835c876618ef1852639cc790d7f⟩,
⟨6450,0x19d108003c01c20d506603201740b0054824411408702b8104032008,37,0x11432aee522478e89c416da2dfc09797ec00c85e6061800601d703b8c77c190602641b306b90d672d1c5a4876618ef31e863c42d185b1185263c800d0fe5194c35fcc7698e7⟩,
⟨6450,0x33a210007083601aa0c805d02c01520a004d824410e06002b8104032008,18,0x822100f309252a48860f9232503f149561932321e3f948e298ef31e435fcb471692⟩,
⟨6454,0xce8892c2000fc07083601aa0ba05002600ae019,41,0xa5414b83ca8bf60bba1ea66418ba3974929382e407b5193205ac16c42d183310bce47149b98d7e1afa5a38b490e491af0015014581331d9863bcc7a0efa31e263b46b90c2920a6639cc790d7f⟩,
⟨6455,0x69bb3a217008003e41e00e106b03541740b00548280136091044021c0fa072032013408203a,21,0x904123a2eb46610e4c29503b7ca530d27324264a0c26149c29124714b4716921d9863c4c7698e7⟩,
⟨6456,0xce885c01f00f003e81e00c8057026812408203a,14,0x482091d175a33086180e5a1dbc35c8c7798f21afe63c4c7698e7⟩,
⟨6455,0x1babce884001f80f007083541740b00548280136091044021c0d0057026812408203a,15,0x29505439938326e0710bf717e11ea864186b90d7e31de63c86bf801a⟩,
⟨6456,0x1baad3767442000f907083581aa0ba05802a4110087,12,0x1f7e613078e949c29123cc8b47169231e863c4c7698e7⟩,
⟨6455,0x67442000fc07803841aa0c805d02c01520a004d824411008702b813408203a,29,0x1852f2e5f78bf58b6d17723130c9c091d1d703b8c77c19370d9847146b90d671afc5a4876618ef31e863c4c768c2931ce63c86bf801a⟩,
⟨6454,0x674449610007e03841b00d505d0280130057,32,0xac24eec8190e1a1f2e3f149561937194c643c2ae05570a5e64d82f391c526e66384c7218ef31e435fc6be968e2d2439246bc028b026663b4c739053⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨6454,0x33a224b08003f01c20d806a82e8130057,38,0x52a0a5c1e545fb05dd0f53320c5270ba39749305c168c2c1927307e61d60c9b13731afc6390b471692093635e014581331d9863bcc7a0efa31e263b46b90c2920a6639cc790d7f⟩,
⟨4179,0x19d112584001f80e106c0354130057,42,0xb7210d1208e6130753949c29122eb45dd0f53320c5d242c1857c1efc1c9c93d8941299e53b0c9b0c2920a63be8c7a18f131da3b30c738d721afc6390c7798f21afe35f4b4716921af001501458133⟩,
⟨6454,0x1babd3667401f80c00388104070020,2,0x360095b⟩,
⟨6455,0x1ac7d1f04001e00d806a82a412208703c01c80e006a,7,0x413076f0eae2d1c3be4b4918f4⟩,
⟨856,0x1babd63e9b347d9d008003f01c20d806a83001740b0054826c130091030015c082020,28,0x1c343e5c9561937326c0d6003604a200a05fb8bab17491ea864186b9168e2506168c07b001b0acc3f947b598dd31bc63808e28ece⟩,
⟨6457,0x6eab58fa6c07903c018007902c015c082020,6,0xbc417ed0dca2dfc7718ece⟩,
⟨856,0xce804001f80e106c03541900c005d02c015209b04c02440c00570240104074020,29,0x18491f803e48a5512ac32723ca8271104c18580d60c7a18f129142a886158c2931e435fcb471692250615987f28f6b31ba6378c7011c5⟩,
⟨6458,0x1bd6d4d85f829814807903c01c20d806602a414009103e81800b00570248104010005,27,0x3844a448dcb25503d6079501c119d616f86328c641d3c2fc45ff8c0000c001785d68c301dc664186530d7f31e83be8c788d72⟩,
⟨6458,0xdeb6a6c2fc14c0a404001f80e106c03541740b0054828013609104381800b00570248104010005,20,0x208861248078f92295a44307e292ac32743d4c77d18f431e25a38c878fe51df064186b91692⟩,
⟨6459,0xdd56b1f4d9a3e08003c01b00d506002a412208702c015c082020,10,0x795104c327263d0b470eb81d9c3be06b91692⟩,
⟨6460,0x369da6cce8092c41214808003e41c20d806a82a414809102c015c092008,23,0xb3c74f0d2723263e78826149c1ace35f86be968e2d244a0c7f28f6b31ba6378c7011c526e62a885629593⟩,
⟨6461,0x3755b21d3605001f00f006001c8082020,3,0x1b947950ee1⟩,
⟨6462,0x2050a401c40d40570268124010005,3,0x18062d8d72⟩,
⟨6460,0xce8092c23210007e03c01c20d806a830015209102c015c09204101c0080028008,47,0x29705d98a541ea63cb0c818eb0327c64f0a160890008632a0c9d990f1fca5fb0ba38eb81d9c3be0c830d722d2463a055118ed32745e5cba317a22e885ff0ba197491ed6006cc6e98de31c047149418e491afa4dcc5629593⟩,
⟨307,0x12584001f80e106c0354130057,49,0x184920103e488860fc5255864f0a450aa231da64e8bcb97a22ff85d18ba217432e920b582d8858306b03f9407b0f6b0036168cc6e856631bc1ca8c8f12832b262b14c70105302660cc42f391c526e635f4b4716921c9235e002a028b⟩,
⟨856,0x1c20d806a83241740b00548280136091,20,0x1ef851709211116227a442c8a1149530de6120c2118191ed43da47b31912238a5a488b392a0⟩,
⟨856,0x33740e106c03541920ba05802a4136091,13,0x149521ac3dacc16982b31ba49cc941035825404714b471692⟩,
⟨4179,0x9984960e106882440fe07d,4,0x1eac597095312a8⟩,
⟨6458,0x37579d112584041f20e106a82e81520a0048821c0fa07602f015c07803801b0078038014,34,0xa218f923250414c7440e5001e625b4ba6174d0bd218447ac96d90bce4dcc6b90d671afa5a38b490f5f1d9800687f29802320c2728a3e10bf138863bcc790d7f⟩,
⟨6458,0x1babce8892c2020fc07803841b00d505d02a4140091043815c082019,64,0x136e56ec7c916911eb22fb8b278c3b324e3990c8c01bb058c04c80330eb816e4646875a193a171c42fca3e05260a48149c29509c4139409d407d810a025e2b64bf7179a2e923d50c830d672d1c5a487af8ecc31e863c4c7685a30b620b5861483581afa6390c77937331ce63c86bf83310bce3f9407b001a⟩,
⟨6460,0x1baace8892c2020fc07c83841aa0ba0548280122087034015c092019,35,0x4bc4e50064255a349cac28f9231866124c238fbf1e3a5b64a448f3226e635c86b38d7d2d1c5a4876618ef31e435fcc7a18f131da639c2d882d60662179c00d0fe5⟩,
⟨6458,0xce8892c2020fc07803841b00d505d02a4140091043815c082019,48,0xc6c183c03005e91e2415b42ba17972fec5eecba50f530b045facbf497e82fdc3ca85b6993c18c83b8cc9d0d671a8e5a487248f5f1df435c875b18f431e263b476602d618520d606be98e431de4dccc7398f21afe0cc42f3801a⟩,
⟨6458,0x674449610107e03841b00d505d02a4140091043815c082019,45,0xb8e1e5435b8bf60f581ea6641872697472e865d2473a812f2dc027108239048309252a47c919282dae5b54956193a1fca0068b4716921d9863d077d18f131da35c82d88c2906b035f4c7218ef26e6639cc790d7f⟩,
⟨1410,0xce8892c2020fc07903841900c004c02180ae019,33,0x58218d63ca8b6a8ee31d70247477c057c320c2b102c4974931ba2e407b591c526e663907af8ecc16ca63bcc7a0efa31e263b46b905b11852639cc790d7f⟩,
⟨1410,0x33a224b07e03841b00d505d02600ae019,46,0x3de86ad208852a456c8ee32f0e3d4cc831849123a5d1cba4982e30562a8c2be058324e62af43ac193a0b0430a41ac137331c835f4b4716921af021c41458f5f02663be8c7898ed31ce35c82d18b6500a863bcc790d7f⟩,
⟨1404,0x19d112583f01c20d806a82600ae019,41,0x11513883ca885f90d5217064d49500c2900341b04361057c1efc1c9c4a094cf29d816082d198e41afa5a3877c96921af00a2c7af81331d982d9402a18ef31e435fcc7a0efa31e263b4c738d72⟩,
⟨1410,0xce8892c2fc14007c83d01e40f007083601a20c005d02a412208703f81f40ae03a,35,0x5284c601558309439e4c908cfc1dbe3ab8578091d143427944688cf62a6c27286759053255047149b98d7d1df235c87660b6531de63c86bf98f431e263b4c739489⟩,
⟨1410,0x37579d112584041f20e106c03541800ba054828012208804381f40ae03a,21,0x1849322652bc7c919280b043d64b6c96d529125a4c9b998ef31e435fc6be968e2d245e24c011906⟩,
⟨2290,0x3757ac8ce884041f80f807803841b00d506002e81600a004d8244110087030016809203a,24,0x2b805b2cc6c0e191f2e64a0b2792a6194c23c848e8b722d1c5a487af8ecc16ca63bcc7918f131da639cbf71906⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1410,0x1babce8892c2020fc07083601aa0c005d02a4140091044021c0ae03a,42,0x2930af109ea22f050d09e511a21ef43d809c4227a4508c2494a91eb23e48c9416d7255823c82c118022f125df47aa19061ace5a38b490e4910e23d7c5b28aa331de30a4c890d7d26e6639cc790d7f⟩,
⟨356,0x6eab3a210107e03e41c20d506002e81600a9050026c122088043815c09203a,33,0xca6254c05907c9091d3092319077199211e3a5b64b6a94891e644714b4708711ebe2d94c7a0efa31e263b4c73801a1d703be06b916921d9863bcc790d7f⟩,
⟨2290,0x6eab69dac8ce888003c01700a404041f80f807803841b00d5068030014006002c0124074005,18,0xb278ca61c320614b65891d2b803b8c7af8b6531de63c86358f2a31e863c4c7698e7⟩,
⟨356,0xce8892c1f80e106c0354130057,78,0x3c40bf51178234473c8d730f7a1ec04e210471710411082414ad2dae23c8c2498d81f243e5cc9419272f105e5cbef0f532fda5facbf417ee14d631ac5438f2a1898059075c0ef831fe1608614991200342a8c2ae127b07e6155c297857c1df463d0c7898ed16ca3b30c7385e7238a4dcc6b90d6731c26390c7798f21afe35f4b4716921c92126c6bc005410e20a2c7af8133⟩,
⟨1404,0x3757ac7d36092c2020f907083681800ba054828012208703e81c00ae020,18,0x8298f921394612436b8fc01eb23b7cb6c96d526e635c86be8fe516c25228bc49906⟩,
⟨1404,0x6eaf58fa6cce8092c2020fc07083681800a9048815c090019,31,0x3e48c2492ac1f803b78609857c09445fb8ba499361ea864186b90d7d250603d800d8fe51ed66374c6f18e0238a4dcc767148a0b1e168c5b09593⟩,
⟨1410,0x24b07e03e41c20d806a82600ae048,59,0x2b8c34c86a019d619e4bfe0f581f3a5e14bc1978930381b1078b184b12b641347e00ee31e3a5b64b6a96931e645a487af8fe51ed66374c6f11c526e62a88562948a0b1e168c5b0959331e83be86b9057c31e230ac614991e250635f4c790d7f0acc63800b20133051601506bc168e⟩,
⟨1404,0x12583f01c20d806a82600ae048,38,0xc248fc01f2452a895619391e5413882c1057c31e863c42c7948a16c230ac61498f21afe5a38b4900540266564cc8f12831afa15987f28f6b31ba6378c700164238a4dcc6bc028b⟩,
⟨1410,0x1babd1f099849610107c83841b00d505d02e01520a0048821c0fa057,18,0xab81146309252bcc6118bc1f243e608298f592db25a4c9b98d7e1afa5a38b490fe5⟩,
⟨2290,0x3536148070834412205802b8124010005,9,0x2c4035a2fc46530ceb254c4aa06938d7f⟩,
⟨6418,0xdebe9b44001e008083f01f00f007083601aa0d00640300140068030015c032005,7,0x593cc8b0e192d965700c7898ed⟩,
⟨1410,0xdd5e9b747c24b08083f01c20d806a83201800ba054828012208702b8124032005,31,0x52a4c890e9e32426124c6c0f921f2e3e60479058228f827204e5012f2f345d247aa1906238a4dcc6be968e2d2439247f285b105ac0cc42f398ed⟩,
⟨6418,0x6eab58f9d012584041f80f90708354152091035015c092019,40,0x25e2728032041c1a4e56147c9181c31866124c2598473242319078e96d92daa52247990d721ace35f4b4716920936564c941801b1fca3dacc6e98de31c047149b985b105ac0cc42f398f4⟩,
⟨1410,0x33a024b08083f01c20d806a830015209102b8124080019,67,0x1e048218144217e51f0c24896b13903e481fa804604ca04bc47917622e8e5e5c7a997ec2fd65fa4bf417ee14d631ac2d20f2a32243ae077c18ff0b043be8c7a18f131da3b3454d8b661ae4359cc7798f21afe5a38b490e4909363d7c5629593323c4a0c6be80f600363f947b598dd31bc63808e293730b620b5819885e7⟩,
⟨6418,0x3755a9b0a403e41c20d505d02c01520a004d824410e05802b8124010005,13,0x192130923c747c918f411e463c48e2968e2d243f947991489⟩,
⟨6418,0xdeb67404961480a004041f80f907083541800a904881600ae04902080e0040008,40,0x8382728c0e0f550dae6320c258f581ea6464c7e01903287e3a9c7580ee112b61b1076718ed32245b64b6a94891ae435f4b49049b1ebe564c941801b1fca3dacc6e98de31c047149b99906⟩,
⟨6430,0x6f5b58f9a20bc04041f80f807082600ae0490208080010005,13,0xee318ca5b5c52a0f53009e3ca877d18f41ae4168c2b31906⟩,
⟨2646,0xdd56df02f00f807802000e006a02c015c092038,5,0xa5618d83cb07568eb0⟩,
⟨84,0x92c1f80e106c0354130057,53,0xfc0309252a47c90f9e255829584ad86c429143b38c7698f1323c644877c17ec2f0e5e5cc8317472e8c5d240cf05a30e54160816b05b10af83f947b5801b31ba1598c6f12832b2663800b20f5f02660a2c02a0d780662179c8e293731ae435f4b471692⟩,
⟨307,0x1a6ece884001f20e106d03601ac0c905d02c0136040,5,0xb41167e5574abe0b65⟩,
⟨356,0x1bd7ce8892c1fa0f007083601aa0c905d028012005702000a4032005,57,0x9b7270a4f28b0a8e1f2bca387470d0e64313e62645a58a6e169254e0293852a1388272803d027a0b783b7875707b01046014c03e885e1df25a486b90e492d285a3c76618f431e263b4c7397492ee05fb82c902d50662179c09995cf16ca5a386be98ef31e435fc6bf1373⟩,
⟨651,0x69bb3a20fd07883841b00d506482e81600a004d82400c0040,25,0x137423c44f408fc14db2b3c570c96f8b5231942cfcc319811306860b8c4d989f1c285864b4716942d1e573cad30b65⟩,
⟨356,0x6f5f3a224b07083601aa0c905d028013009002b8100052019,22,0x21818320ea41084c6e8f68003600680b2028b238a4dccc6f98e131c835f4724805416ca63bcc790d7f⟩,
⟨1072,0x12584601c20c1050815c052019,13,0x1b31ba01eca0207580662179c8e2937331c863bcc790d7f⟩,
⟨383,0x92c2300bb04c02400ae029,9,0x1a1efc05fca6794ec31c863bcc790d7f⟩,
⟨356,0x1bd7ce8892c1c20d806a832413009002b8100052019,8,0x86005900bf974916ca63bcc790d7f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨356,0xdd5e7444960e106c0354192098048015c080029,57,0xed8120c241c7ac8ed71c3e349cacf0e1a319c627c4e50b491dbc20a815b00cf01982178037028b0034108829d85620aae1590297816402665698ae78b650bce4dcc6b90d7e31c263906be968e1c925a50b4780541d9863bcc790d7f31e263b4c7397702fc205fcba49906⟩,
⟨1404,0x6f5f5379a312583d01b80d806a832412005702080a4040019,43,0xe2865302401100187caf082160d0c17b431f92c206041ae421098dd1eca133426f04d409b0006c000001a060801ec16a83310bce47149b998df31c26390b9e17492ee05e245e58832104263bcc790d7f⟩,
⟨1410,0xd646a6c49611007083441920300148080022005,4,0x194c0314b098d27⟩,
⟨3448,0x1ac8d2067443c211007403841b00d5068032410e0300138080022008,28,0x29de22cc9188ceb19dc0f4c1f210ea048c0900b6d80922bca58e865310e621dc61c0c3f987431386268b47169231cc63b4c73801a⟩,
⟨356,0x6eaf3a224b07083601aa0c904c02400ae029,55,0x226435c8879079c0f4c1200092194c42b033e85612706388c70d0d780b043a780b080cd00dc3d7c00d04220a72155c2b2057c1546181436e882110641c705e581640bce47149b998e131c863bcc790d7f1c925a50b47805431da639cb9e17702f1205fcba49906⟩,
⟨1404,0xce8892c29011807e83841b80da06c02a013009002b8124080019,37,0x2ce18dc349ca9f0e1a30bc6338c61189f0e122d2429209c401f604bc00d8752061416c42180592238a4dccc720d7d1c9205fc16c08030662179cae795a616ca63bcc790d7f⟩,
⟨3448,0xce8892c2500fd07c83841b00d505d02800ae04001d00c0052008,21,0x153e056c6338c61185e1d3c2cfc9f793f42af84dcc6be968e2d245a3cae795a616ca63bcc790d7f⟩,
⟨1404,0x6eaf3a224b07083601aa0a804c02400ae040,57,0xd7111e3b7876b94d52b86572c65318ce006c2d2454284d7056c03306370d7802ae63a40b7801a08442a8c29d85620aae1590297857c2b9e2d949b98d7231c263906be968e2d285a3c02a18f131da5dc0bcd017f2e92641816c0c2902c8639c40198ef31e435fc19885e7⟩,
⟨356,0x37579d112583841b00d50540260120057,55,0x63289bd98b20a70541c02496592c9a37c4b98883f107a3a78066801a08443d7c2ab8564194c14e42c18b6b104220c838e057c05b030a40b2017f2f125dc0ba4973c320c0cc42f391c526e635c8c7098e41afa3924b4a00541d98200cc7798f21afe63c4c7698e7⟩,
⟨1404,0x6eab3a224b07e83841b00d506482e814009002b8100052019,59,0x387c0e009ca120c33ac653027a1dae5854b098d272fba5d1cae58e1a2ed85db8c67189f00fa2cfc00b88230b303b8c437828b31c83924b4a168f24be36a0c7f8d671d703be06b916921d980b5419885e70b783ca809995cf16ca5a386be98ef31e435fc6bf137331e863c4c7698e7⟩,
⟨1404,0x37559d112583f41c20d806a832417409002b8100052019,21,0x2fe1ece2afc211182b275850109e793860eb015f019885e7238a4dccc72168e16ca63bcc790d7f⟩,
⟨1404,0x1baace8892c1c20d806a832413009002b8100052019,17,0x42205fc52dc7bf0751299e53b0561057c0662179cc72005416ca63bcc790d7f⟩,
⟨4802,0x35919d112588242200e1068832413007101800a4030011,27,0xd8844f05f510f214b01e30243048402486758ca60b045854b098d2731da639c29785e726e6639003701570034155cc7798f2⟩,
⟨307,0xdd567444960e106c0354192098048015c080029,60,0xa58090c01f8092091e2fb865312c425924b7c59f989b3138627c70a12c22e745db8bb580cf1e543b8c437815700dc04cc145801a084414ec93d85620aae15902be15cf16ca179c9b98d7e31c263906be968e1c925a50b47805431e863c4c7698e71d703be06b916921d9863bcc790d7f⟩,
⟨651,0x6eab3a224b07083601aa0c905d0280130090043815c052019,54,0x3c880992a7232986f68df100483ca8b0c96d617d221504378e9e0c0a058415a17872eda0a8cba397462e8801ec0ab80f6003447149b998e11afa392402a18f431e263b4c738eb81df035c8b490ecc17961c70c720832104204ccc7798f21afe0b5419885e7⟩,
⟨1404,0x6eab5399d111807e03ec1f00f003f41c20d806b03541600a004301a40c0029,3,0x5b60428886d⟩,
⟨651,0x37559d112583841b00d506482e8140098048015c052019,52,0x2db038687950d270b780950185173a2e8e5db815a057c15881084c6e98be317062c8c4d8f6a1ed63d9814591c526e635f8c6f98e11afa3924b47805431e863c4c7698e71d703be06b916921d981c70c720832104204ccc7798f21afe0b5419885e7⟩,
⟨1404,0x37559d112583841b00d50648284130090043815c052019,56,0x13232983c892c12a724b7cabd8deb00483ca8b6b0be910a821bc74f060502c20ad0bc3976d05465d1cba3174400f6055c07b001a26e635f8c708d7d1c925a5002a18f431e263b4c738eb81df035c8b490ecc17961c70c720832104204ccc7798f21afe0b5419885e7⟩,
⟨2129,0x6eab69da9b12584001c20d8064822010c06a02b81040600290100064022005,28,0x2c185a988a9886d1d3c5b902c102b41cea5ce4bb682a32e8c01ec0ab8d721afe63d0c78883205aa0cc42f3986f317c3d988e29373⟩,
⟨6,0x37559d111808a03f010007c83d01c20dc06c035419205702080c005202000c8044014004,32,0x6041dd4bb68e642e8c57940030229258a3c584e212df2d4c5544ab416361afc5a38c7a18f131da639c75c0ef81ae45a4876618ef31e435fc4190000⟩,
⟨4802,0x3755b4ece8e5dc1f00c0043015c082030014806402200a,15,0x5d1cbb7027f046816f04368f2a31de63c86bf98f431e263b4c7382d5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6,0xce8892c1c20d806a832415009804802180ae019,39,0x214400316d825843d8421098dd317c601c7b50f6b1ed03d9819885e7238a4dccc6f98e12d285a3c02a18ed31ce3ae077c0d722d243b305e5871c31c820840998164100663bcc790d7f⟩,
⟨6,0x67444960e106c03541920a804c02400ae019,18,0x70916192dac05f89c61389051615f000d000626e6392402a080331de63c86bf8164⟩,
⟨382,0x2000fd07c83c41d00e106c03581aa0c9058028010e060,17,0x16f92a645420b15150a316862fcc5b9539313a6270c4d0ded1c345864b49168f⟩,
⟨382,0x6eab3a224b08003e41c20d806a8324140098048015c052018,58,0x6284972a6c329854e953921582eb86f685380a72160802497852e745fbcb98176c2edc5da815a0ee310de05f8b1b0d671afc35f47248f572d280150c7a18f131da639c75c0ef81ae45a48766071c10642084099852f0bce4dcc03704220ac86384c72001a0aae63bcc790d7f⟩,
⟨651,0x6eab69dac703c81a80d2029,3,0x215c43518f4⟩,
⟨31,0xce8892c2000e106c03541920a80500260120057,52,0x2a143d60b19989d17682ee470d05390b045e14b9d176c2edc0ad000f828b1e5405f819885e71afa3924b47805424be63d0c7898ed31ce3ae077c0d722d243b305e5871c10642084099816400dc10882b218e131c8200c00d0557000c63bcc790d7f⟩,
⟨382,0x6eab69da6ece8892c2020fd07082600820300148080030008,12,0x2ed80ad0bc2886f0a725b587af98f431e263b4c738832⟩,
⟨1404,0x18006c02080f8070030016809004000c,4,0x2f0c0d9035c8899⟩,
⟨2129,0xce8892c1f20e106c03541920a804c02400d2057,69,0x18ca3164566ca8394db111e15f04f28f58012439a0a808ca61cc85b904e212c129ea54e496f957b1bd658644378b841afc35f472496942d1e497cc7a0bcb106463a4551852f0bce4dcc93d8157003e05f803704220ac8638400d0557000c208438e18e402663ae077c0d722d243b30401805431de63c86bf963602c863c4c7698e7⟩,
⟨2129,0x67444960f907083601aa0c90540260120057,54,0x35c8328079c0f081200092194c42b029605380b040124bc2973a2e605db0bb7176b2ed40ad0428963626e60cc42f3969400a863d0c7898ed31ce3ae077c0d722d243b305e5871c10642084099816400dc10882b218e131c8200c00d0557000c63bcc790d7f⟩,
⟨6,0x33a224b07083601aa0c90540260120057,68,0x64227404881b2194c223c73212c123de53d4b19920425b84ecc5dc85380a72160802497852e745cc0bb6176e2ed40ad01458f2a10a2007c0bf015700dc63a400d0422154649ec2ab85640a5e001841088320e3804cc2f3937331c263906be96942d1e015040198f431e263b4c738eb81df005906b916921d9863bcc790d7f⟩,
⟨31,0x37559d112583f41c20d806a82801200570248100052019,62,0x5aa0e641dc6295c4118f2a056854f8bf6176f0a4e2710bcc179901f604bc03300641a4e38509c5989e319462fcc31185f30c061789f793731c925a50b4798f41d703be06b9169205b00cc42f385920b62569800b85981b5063fc6b3968e108463c4c7698e71d986390ae78b6531de63c86bf8d7d⟩,
⟨31,0x1baace8892c1fa0e106c03541200570248100052019,19,0xbf87b58abf084463749d61404279e1d6000f8b650662179c8e2937331c863bcc790d7f⟩,
⟨31,0xdd567444960e106c035413009002b8124052019,26,0xbb697460568160c410871c003e1648c72005431e83ae077c0d722d240b6019885e7108463c4c7698e71d9863bcc790d7f⟩,
⟨307,0x3753b7cce8892c1fa0f907083601aa0c805d02a014005702000e8060005,41,0x14622dd85bdcae581bf319c6178c5f98a22ed65dc059f93ef169635e058793f42af84dcc6be968e2d245a50b4798f431e263b475c0ecc05b030a4c7388030662179cae795a616ca63bcc790d7f⟩,
⟨766,0x6eab7539d112583841b00d506402a013005702000c0030011,42,0x7078ee31a4e039403197982edc05bc7950c4c02661588ae78b651ace35f4724805431e83ae077c0d722d240b601988842185263c4c7698e710063b3029785e726e649ecc72001a0aae63bcc790d7f⟩,
⟨2129,0x2000fd07083601aa0d0066828013a060,14,0xacf121423d06328962183431366270c4f8e1a2d285a3c9d992dc⟩,
⟨2831,0x1b4ed638520220071034015c0920410100044010005,6,0x1628bfe013403941248489⟩,
⟨2948,0xda76c842000fd07c83c41d80e106e03401780b0,5,0x18ca3164566ca839701⟩,
⟨6,0x19d112583841b00d50540260120057,70,0xaf68e64258839c8c65805d1e5456785c216591dc62c3c64000bd25b84ecc653052c0a701b3802497eb2f0a5ce8bcc17302eda5db0bb7176a02fc0334419071c05fc0068211053b0aae159000f884205b030a40030eb81df00590c7a18f131da200c76618e70662179c8e293731ae46384c7218ef31e435fc6be96922d285a3c02a125f⟩,
⟨31,0x1bd712583841b00d50540260120057,21,0x15cf1616169c05506dd2e9263bcc790d7f00a8564c3a985660844006cc6e98de31c000188e29373⟩,
⟨356,0x1baad4d892c40a12808803f41c20d5064830413009003c815c0600290100064022005,13,0xee329ec219c74f0582015001f419885e71afe35f4ae798f1⟩,
⟨56,0xd36892c1c20d806a8324150098048015c080029,62,0x79b98c300706268a7b8e121c283af4b19961906423b8c22d845c08c40590c7898ed1afa5a387248ac52b263dac16903310bce03d877c0d722d245698a0280ac00366374ba197442e8a5db4ba306dd0b483ca858515cf165e63bcc790d7f00a8641800f849c084463782b3075331c000188e29373⟩,
⟨356,0x36f9a6c09402a00f202900c8044014005,8,0x10a8397c091807d1d70120c767049c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨56,0x92c1c20d806a82a013009002b8120080029,33,0x381852059019885e70036637477c0d722d245db4ba306dd0b483ca858515cf165e63bcc790d7f00a8641800f849c084463782b3075331c000188e29373⟩,
⟨766,0x4962090f084d82000f407083701b00d506483041780a805001e40ae0400140064022005,32,0x4802485f70ca60ef24b1096484f91432143496f8b060f864fbc5a90b4930c6626cc4e189f31de63c86bf8d7d2d1c0b4819885e701ec1690c768805⟩,
⟨56,0x4960e106c0354150098048015c090040,50,0x23f0ee3051458646938e1405fc63c461498ed100a00e072496942d1e2a8c562959305a40cc42f395a6280a02b000d98dd2e885ddcba186dd0b483ca858515cf165e63bcc790d7f00a8641800f849c084463782b3075331c000188e29373⟩,
⟨766,0x6ea849614809403f41c20d806a83041740a805001e40ae0490148064022005,21,0x164d1c1e3b8c65318f101ac0390c76884402c80cc42f38d7f1afa392477c0d722d24573c2de0c6f⟩,
⟨56,0x24b07083601aa0a804c02400ae040,51,0x383c7718d2701ca018c63598f11d7063b43f1080505fc31bc01c17972eda5d1836e85bc0b483ca858514052b9e2cbcc7798f21afe35f472480542b261d4c00d98dd238a4dcc24e02d2084463782b318e0000c0cc42f38ef8320c007c6b91692⟩,
⟨168,0x6a6c4960e106c03541920a804c02400ae029,49,0xe6d0112304804904350150329885605821ae45a5002a0f6b2f9c18ac32080492e605d0cb9c97872e8e168c16901231d3c01f4bb69746015415983a9842200366374c6f18e0238a4dcc19885e7123c00e0c7798f21afe2b140030c6f⟩,
⟨766,0x1b7cd36674049611008003f41b80b00348104058029010007c032011,25,0x11ef112021c01d08d2731d03ae0045025515443b38562959300366374c6f18e0238a4dcc24e02d20662179c5e58e9e⟩,
⟨31,0x24b07083601aa0a804c02400ae029,70,0x57786a01434375c0f58ebd1d7605d441e816f185202a0c7682fe1ebe1b2c0f18161024601f4c7098e41afa39247ab968f00a8007877c1906003e35c8b490bcb2e885d90bfe18050c560124b98091e158a168c16903310bce226456417392e865db4ba317872e8e02a82b3001b31ba47149b9875308446378c70000631de63c86bf8038⟩,
⟨6,0x12583841b00d50540260120057,64,0x31945678c4d94d51c4632986e900921ebe0e9c12006cb07841a1869398ed0f761ecc1450805003e142844c8ae00c562b2002497872e725db4b9817572e8e5d18ba185a3123c02a85e5803805a4006cc74842231ba2a8c2b318de0ea6564c56298e0000c0cc42f391c526e663bcc790d7f1c925a50b478054⟩,
⟨31,0x19d112583f41c20d506482a40ae040,23,0x3fb87df8f6b292c63745a08b4028082d089f4919b238a4dccc720d7d2d1c5a48ae7948816ca63bcc790d7f⟩,
⟨55,0xdebe7444960e106c035416e09804801600ae0400108050022008,40,0x6e0568c8d0e9e05880b385f88ceb2cba349c70e8e14313e42fc5a4813100be1d443ac11c526e65a38724968f31da005ca4418e42b9e2d94c778d7d1852007c003005431ce63c86bf979a⟩,
⟨56,0x67441fa0f8070835419a0c806082c00d2057,3,0x53dcc8d0e9e⟩,
⟨168,0x1bd7ce883f41f00e106a83341900c105802a40f00570100064022005,15,0x53dca568ede015600e077a8d722d2463d0c7898ed1852639cc790d7f⟩,
⟨55,0xdebe7444960e106c035413009002b8100032011,41,0xf6a1642017ca4e00a8194c00d82d20308047200dc4e2012f2e9247149b98d7e2d1c5a48c7680f6002e5220ae78b651afa0b5cc6f98e131c863bc19885e70b6230a400f800600a8639cc790d7f⟩,
⟨168,0xdd567444960e106c035413009002b8100042019,70,0xb760e64216c295c4d690bf2fd8149c29509c42f300968097806300c8349c70a0c6b0b48627cc2498552b96617c7950b3f16962d1409893e900be1d443ac11c526e6359cb470e492d285a3cc7a18f131da569807b00172910573c5b28d7d05ae637cc7098e40662179c2d88c29003e001802a18e71d703be06b916921d9863bcc790d7f⟩,
⟨95,0x33a224b08003e41c20d806a82a40ae040,13,0xb4100be52709b98d7e1afa5a38b49148816ca63bcc790d7f⟩,
⟨55,0x67444960e106c035413009002b8100032011,44,0x29ee52b46530ee3090c122403200a918d6169079500a81d703be0c8300371ae4359cb490ecc31e863c4c768017291035f416b98df31c2639019885e70b6230a400f98e700be573c5b298ef31e435fc02a0006⟩,
⟨766,0x67442900fd07c03841aa0c806082c00b00570280118010005,10,0x65301ad00700b1016718ed1852639cc790d7f⟩,
⟨55,0x33a224b07083601aa098048015c080019,47,0x169011c8f2a01505d20c8317992f340bf85f88ceb2cba349c70e8e14313c61889f49404084400dc02f85b105ae30a400f80172910573c5b283310bce637cc7098e431de63c86bf8d7d1c925a3c02a000631e863c4c7698e7⟩,
⟨168,0x8003e41e80e106c03581aa0c905802a4114087,12,0x2db64300c5e90d1232c55dcab8949829385224b471692⟩,
⟨2826,0x19bacbb892c35210007e83a01c20d806a832415a0a9050022010e006,22,0xfb9309247e4e7887510c01c3a4ea8b70189e319460c0a0b184c309661209b996921c925a50b47942c⟩,
⟨2827,0x1babce8e5dc49610007e83a01c20d806a83441920a9050024011008703c015c0820380120080018006,40,0xd7c3ce4b0d0a952a6c450c58514b7119a21e41b689352cb8329876f16152c265864c7a18f131da639c5e599061588639075c0ef52d2402a0b4a0d7d1afc47149b98d721d9863bcc790d7f⟩,
⟨2849,0x8003a01c20dc06c03401920b0054828010e060,3,0x627086b0e1a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2826,0x6eaf3a224b08003a01c20d806a8324140098048015c032005,64,0x2cb63e28914900d160c52cc36d98b01614611c5da11961f7e3d6432b90bf28f8387c295067d0bda27104e5049d0214068808a85bc16165854b0c8b210bce35f4724968f00a800185e5801e2f121b7421102fb00d801cc13285a301ec3dac21080aa2e92641838e003731be6384c7218ef31e435fc8e29373⟩,
⟨2827,0x1babda767472ee24b08003f41c20d806a83441920b8054821c0e206902b810406002f0120080032014,60,0x7a00e9c6b205ed0afe143456b0657139412e070f897d1eb24ae85d712e1121a453c7340e6a21d43990b701872282c6130c25184b1f7e179c9b998e41afa5a48724969431e863c4bae97e105f60994ba499060b463a7869388c719d65854c7698e7299e50b0a6914b7119a63bcc790d7f⟩,
⟨2827,0x6eaf3a397712584001fa0e106c03541a20c9054824010e078034815c082024010006402800c,40,0xd7c3ce4b0d0a952a6c51f058594b7119a21e41b689352cb8329876f16152c265864c7898ed31ce2f2c2d199061588639075c0ef52d2402a0b4a0d7d1afc47149b98d721d9863bcc790d7f⟩,
⟨2827,0x37579d1cbb892c2000fd07083601aa0c9054824010e078034815c082024010006402800c,33,0x14d82b3c52dcb73157b319642f886010cc21ac42e05858eb81dea35c8b4716922d1e3b30c7798f21afe63d0c7898ed31ce02a0b4a0d7d1afc47149b98e9e⟩,
⟨2826,0x37579d112584001c20d806a8324130090034815c032005,58,0xf9960d1c3e62f0c2389a6217046587df923d228242fca3e052a0cfa27104e5049d0214068808a85bc16162c2874f168e2d24392400f06dd08440bec036007304ca168c07b00a81ed610840551749320c1c7001b98df31c26390c7798f21afe0018b4a00541afa35f88e29373⟩,
⟨2827,0x6f5f3a397712584001fa0f807083541a20c905482400f006802b810404800c,41,0x141e2bca632c732159e19803b5ca69142c120c52dc46388cd10f20db449a8ceb194c3b78b0a96132c32349cb4a168f31e863c4c7698e72fc22b10c720eb31d703bd4b490d721d9863bcc790d7f⟩,
⟨2827,0x6f5f3a397712584001fa0e106c03541920a9048021c0f006802b810404800c,33,0x14d82b3c52dcb73157b319642f886010cc21ac42e05858eb81dea3acc6b9168e2d245a3c76618ef31e435fcc7a18f131da639c05416941afa35f88e29373⟩,
⟨2826,0x1babce8892c2000e106c0354192098048015c032005,51,0x387c85c0f591d482ed05d60d83217e149c4e209ca093a04542de0b0b16143dac039806c0842108813280aa2fdc5d24c8311c526e6637cc708d7d2d1c3be4b490d721c9201500030ecc31e863c4c7698e70e386390c7798f21afe168c01b80f6⟩,
⟨168,0x4001f20f407083601ac0d506482c015208a,5,0xf6a01505270b471692⟩,
⟨2827,0x1baad63892c2000fd07883a01c20d806a8324152057,20,0x21703df8a2f14f22dc85bbca6d95072a10467cb0c91c526e66390c7798f21afe35f4b471692⟩,
⟨2826,0xce8892c2000e106c0354192098048015c032005,43,0x17b4211056f021402a8bc417472fda5fb049a8b7f17723b8c58585bc1e5402a0a4d0eb81df02c282f391c526e635c86bf0d7d2d245a5002a00061d9863d0c7898ed31ce2f2c38e003731c863bcc790d7f⟩,
⟨2880,0x6eab69dac8ce885202000fd07c83841b00d606a83201600a904d8160010005,50,0xa778ce219d60b1c6320fe31fde57b0b2c91ab227a57a0aef159b271606bc86012c331946194c3f8e642dc862f8c5e942c25ba50d8868957123263da8c260f1d2938522479911c52d1c5a48b4a168f1d9863bcc7a18f131da30a4c7398f2⟩,
⟨727,0x674449610007083601aa098048015c032005,53,0x2c617dc2fd4a7c8e5f1cc8295c0348c6b00d452b47950b6d16803ae077c17ec2f2e6418ba397462e865d242c185b105ae30a458513730662179c6b90d7e31be63846be96922d285a3c02a00061d9863d0c7898ed31ce1c70c7218ef31e435fc2d18037⟩,
⟨1073,0x37af9d1cbb892c4601e008003d01c20dc06c03541920570208080032011,38,0x1c50ca60480220034315e1079c4e0c2f692c70d72388c26684de09b0349c132825108625e24ba4973c26e63924c7698e71796168cc6f02d20662179c2380ac431c863bcc790d7f⟩,
⟨1073,0x33a397712588c04581e008003f41c20d806a83241520570208080032011,28,0x2e905fb411c8b7f0b782c2c795190608625254b4a168f1d9863bcc790d7f31e863c4c7698e70b465270b4716921afc0b4819885e7⟩,
⟨727,0x33a224b08003841b00d504c02400ae019,58,0xb2c8ca62a0e52b42430d2716fe09447950ef82fd85ce4c8317472e8c5d242c185b1185210c423802d215885270c59189b084263747b50f691ecc006c00d02d70662179c8e293731ae435f8c6f98e11afa5a38b490054000c3b30c7a18f131da639c38e003731c863bcc790d7f⟩,
⟨1073,0x34dd9d1cbb892c28008002080c0040019,8,0xbda15bc34005e726e663905e585a3⟩,
⟨1412,0xdd5e74449610107e83841b00d506482a41200570208080032005,60,0x283a5794a17170930903990b0d11431ce416104e209ca14f636a008a8d730b783ab87728ede1d4824d42188f6b05f61084211026501545fb8bc497491eb264188e293731ace637cc7098e41afa5a3877c96921ae45a5076618ef31e435fcc7a18f131da639c2d18f5f2dac5b60b6d00f6⟩,
⟨1412,0x674449610107e83841b00d506482a41200570208080032005,25,0x422086202a8bc417472fda5fb05bf89350b783b8c79505842d243b30c7798f21afe63d0c7898ed31ce3d7cb6b16d8⟩,
⟨2826,0x33a224b07c02401000570208080032004,31,0x16f01390f2a2e8a6418bc29789086211c01690ac40842637410f001b00000cc42f391c526e6637cc7098e431de63c86bf98f431e263b4c7385a3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨55,0x19d112583841b00d504c02400ae019,22,0x5b697ec320c5d1cba485831852161058516d82dac3d7c16b871c006e639cc7218ef31e435fc02a0006⟩,
⟨727,0xce8092c3800fd07083041600a9,2,0x9f49405⟩,
⟨1412,0xd4de74049611007c03c01980c003c015c032011,9,0x4350900329876f18f11ae463bcc790d7f⟩,
⟨2826,0x19d012584402000fd07083601aa0c905c02a40f005702000d8032011,33,0x18ed15361610b098ff62198526885f8eb813903b345b302d71dea466c0540d721afc63bcc790d7f1afa5a48b4a0ac52b263dacc6e98de31c047149b9849c⟩,
⟨652,0x34d99d012584402000e106e03601aa0b805482400f005702000d8040008,20,0x1d4612043e2028c16182d2ca028b6115443b386be968e2d2421c4562959309381088c6f18e0⟩,
⟨2948,0xd404001f20f407903a01cc0d805c02c0152087,4,0x2db662f48689571⟩,
⟨3448,0xdebeb1f3a024b10284001fa0f907083601aa0b805481900ae04901b0080032011,32,0x1563b7c74f0b841d10468c72689c81d9a2d9816b9863309852706b90d7e31de63c86bf8d7d2d1c5a48b4a0f6b01545d2400d98dd31bc63808e29373⟩,
⟨3563,0x1bd7d63e74049610007c03d01c20dc06c03541880b805482400e205702480d8040019,39,0x26dc85f93d5169650144c6048018bc0930055848931de63c86bf8d7d2d1c564c7b5973c015414a833f80900c56142812c85b12e920b4819885e701ec108800d98dd31bc63808e29373⟩,
⟨652,0x37ae24b08003841b00d504c02400ae019,67,0x3ae07668e6416cc4664a7b94ad1dbc37ac77a8d782f7406bc5f70c8100520d40048062b0a14329812c80360b6263c461498ed05182c282cf05a415281de854286dd01545d58ba4973c1ae4359c6a398ef31e435fc6be96921c923d5cb4a168f00a800183a9849c05a4108819885e701ec006cc6e98de31c000dc8e29373⟩,
⟨2826,0x19d012583f41e40e106483041600a9,5,0x119b05ae52208e29373⟩,
⟨3448,0xdd56d3b5379d012584402000fd07083601aa0c9054815c032011,29,0x12c925be61bc86610ee2c26329821a84801dc82c2ca4d18ef31e435fcb4a0f6b31ba6378c7011c526e6127077c0d7216145a486be98f1⟩,
⟨3563,0x1baadbe6b1f3a024b0b805001f00f00358104040011,10,0x4e504970d68242c23c8ee417723ca824e0ebd⟩,
⟨2827,0x1baad4de7404961700a004001fa0e106c03541920a902b8080032011,27,0x2c2ca498deb16cc3b3475c0d7831e263bcc790d7f1df035c805600a82d2835f824e001b31ba6378c7011c526e62c28b490d7d⟩,
⟨2827,0x49610007083601aa0c904c02400ae019,47,0x43307520d271d701b94a45025516c23b38c768b0b16145e1cbef17472e8c1b742d20f2a015802a06bf0d7d1df25a5002a00062b261d4c00d8f6b31ba47149b9849c05a41088c6f18e0006e0cc42f38ef8320c0a306b91692⟩,
⟨3448,0x6eab3a024b08003f41f20e106c03541900a9048015c040019,75,0x53bc6710ceb017a5ce4ba302590a14120033f85b11dc84e0c70d0c2931da46bc71195ec2bd03f8c2e90fef2b3c50e0c4f12c31f106328c32987f296c6304c5f18bd28584b74a1b02d7170855c4abc119330c6613078e949c29123cc86bf18ef31e435fc6be968e1c925a50b4795931ed6127016904220662179c07b001b31ba6378c7011c526e63be06b91692⟩,
⟨4802,0xd4de74049614808003f41c20d806a830415205802b8124080008,34,0x96e92c3216c2fb874f02c4059c2fc4675965d1a4e387470a189e30c4617cc2482d716965220a028d7f1afa5a3872496942d1e564c7b598dd31bc63808e29373⟩,
⟨5469,0xdd56a6c40a1780a404001fa0dc06a82c015207903501600ae04901c0044010005,21,0x14f92bda52946938ee3194c399003180e501c839c8635805c1d7035fcb4a049c1df035c8b4918f1⟩,
⟨4802,0xd4de8ff3a024b0a404001fa0e106c035415205802b8124080008,5,0xb66258463bcc790d7f⟩,
⟨4802,0xdd569b73a024b10285e02e014c0a405002000fd07c03841b00d506402a40b005701c0080022008,49,0x137427cc388c9bd8f37313c6328c61982e316a62c8c5898b62a0e53fcb2c8df12c9a52b46f592c201c631e875e8eba1d9a5574c788c2931da63c86bf8d7d2d1c3924b4a168f2b26006cc6e98de31c047149b98ef81ae45a48795049c⟩,
⟨5469,0x1baad36674049611008003f41c20d806a83201600a90480100040008,40,0x25864b74aef10b616a853dca550eac090201386938e14313c6188c2f986630920b5c5a5940515365a38b490e492d285a3c00d8f6b31ba47149b9849c08446378c700ece15442b14ac9948a⟩,
⟨299,0x24b08003841b00d504c02400ae019,56,0x74247bc04508901a4e18aca55012b04aa0414c9e8bcb2aba63a055112c22fd85e1cbcb97de2f445d1cba317442e861b742d204e21e5402b06bc0b0b320c0a306b90d7d2d1c5a48b478054000c2b14ac98753003663748e2937309380b4821118de31c000dc19885e7⟩,
⟨652,0x49611807083601aa0c904c02400ae019,40,0x21985268b098eb81dea161076698ed0b482a505b30a9b0dba02a86b918ef31e435fc6be9692000c2b14ac98f6b2dac573c05616d8025601503a9849c0844006cc6e98de31c000dc8e29373⟩,
⟨1412,0x6ea42320fe07c03c018008002b8080032011,27,0x2d9876686ba1c9c2b7873f8e6914f6358c6b985bc0b4812007950ee12fd85e1c7ac19062e8e5d10ba48d7231de63c86bf849c⟩,
⟨55,0x12583841b00d504c02400ae019,39,0x317805599061d4663c47950ecd185263b42d20b6615360a3036e80aa0b085b68b6c15cf2dac3d7c095849c00361088c6e98de0ea6564c56298e0006e47149b998ef31e435fc02a125f⟩,
⟨299,0xd646a6f2ec11007083441920900180080010005,6,0x490ca60498584c6938422⟩,
⟨652,0x36f9b4ed9084001fe0fd07403841b00d506803241740b0054822810e060,12,0x29b046a0b7310be218037bc86b10b821985a38b49168f⟩,
⟨1412,0x1bd7d6467472ec0e1068832412007102080e8040005,19,0x21e41e3036d00e601b06758ca6013c04acb0a96131a4e63b4c73847031de63c8211173c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨652,0x6eac49610007083601aa0c904c02400f0057,45,0xbae0a723d6454a028c219816107518f171d703acc77a8d722d24392493d801a0aae3b3024e071c08e0007c29785e731c015982110564006e6384c7218ef31e435fcbc4990601500018b4a00541afa35f88e29373⟩,
⟨2827,0x1bd7da7092c1fe0fd07a03c81d00e10688324152098048015c082018,55,0x5084aed16e01dae41840f98f8a06ce195cc23919610f24f58836852c228642fc1e303cc07880f90039806c2a6c33ac04f012b1c3e585469391c51afa392424e001e003463b4c738fee0aae1c70238052f0bce4dccc70056608441590c7098e431de63c86bf973c⟩,
⟨2827,0xdeb892c1fe0f007083601aa0c904c02400e0057,41,0x14d822b246a077010be2180435885c0b0b1d5c47149b98d7d2d1c5a50b47927b31e263b4c73801f00a83fb82ab8ea41df25a486b90ecc31c0159824e04220ac800dcc7098e431de63c86bf8006⟩,
⟨652,0x375624b08003841b00d50648260120057,45,0x14db2350541c85f10d6233e3fd8b0c8b0b1eb23a905da0bac0a722a1c14611c51afa3be4b490d720aae49ec766049c0e3811c000f800600a814bc2f3937331c015982110564006e6384c7218ef31e435fcbc49906⟩,
⟨652,0x1bab12583841b00d50648260120057,40,0xb08433075c0ea31d663bd45438a940a725b60b6b0f5f05185e24c830d721afa5a4800d05571d98127038e0470003e001802a052f0bce4dccc7005660844159001b98e131c863bcc790d7f⟩,
⟨168,0x1fa0f907083601ac0d506482c015208a,3,0x2a0b6c1694⟩,
⟨1412,0xdd569bb3a20f807403841b00d506482e81600a9045021c102041,6,0x7fc8bb91ebe63c4c7698e7⟩,
⟨2827,0xd646a6c2e011008703841a20c904001c40d00670180080022005,8,0x3b20f106758908013c5854693801e⟩,
⟨2827,0x1baace888142f017008803e01e00e106c03541920b0054821c10005702080c0040011,34,0x27809c4217e1ec085c0b0b1c9a39c84be0b831d1c14946b30ee316fe5a3800d18f131da639ca4d0eb81df035c8b490ecc31de63c86bf8a871e541270bbb9730⟩,
⟨31,0x12583841b00d50648260120057,45,0xff92dac2c2cb9c97de2fd45e18bc297830a7216105438f2a0150526875c0ef8051811c038e001f238a35c86bf0d7d2d240150003052f0bce4dcc2ab927b1d9863802b3049c0844159001b98e131c863bcc790d7f⟩,
⟨168,0xda76c873a21d00a403f41f00f0076834419c0c8048015c010005,14,0x73201af2cb00b1492d991a1a4e2fc467598ed1852639cc790d7f⟩,
⟨652,0x24b0a403841b00d504c02400ae021,63,0x4b1096e95de216c2d50a7b94ad01503ae077a8c4205fc2fc4675965d1a4e387470a189f31106198c248b3f2b3c2d145a594882b4c573c5b28b0d0e381d609b98d721afa5a38b490e492d285a3c02a000624f63b3024e18ed00de30a400f98e731c01598211056431c2639000d0557006e63bcc790d7f⟩,
⟨168,0x24b0a403841b00d504c02400ae040,62,0x96212dd2bbc42d85aa14f7295a02a075c0ef518840bf85f88ceb2cba349c70e8e14313e6220c331849167e56785a28b0c169652202b115a62b9e2d949b98d721afa5a38b490e492d285a3c02a000624f63b3024e18ed00de30a400f98e731c01598211056431c2639000d0557006e63bcc790d7f⟩,
⟨766,0x37afa6ecff674435010007c83d01d00dc06c03541740b0054821c022008,15,0xa40488bee111e4b0cc5f04dc28581e0496e9571216c3efc00d1489⟩,
⟨1412,0x29011003881a00ae0490208080022005,7,0x2ff8162809b01340924244806f⟩,
⟨2827,0x6f5f3fd9d108003e41e80e106e03601aa0ba05802a410e0570248104040011,21,0xedf2958161074f02fe309852706b90d7e31de63c86bf968e2d2463c4c7698e700de0068b9e179a⟩,
⟨2828,0xce885202200f807803200f00570208080022005,10,0x2c20ea332343b30c77849c1852639cc790d7f⟩,
⟨2827,0x37ae24b08003841b00d504c02400f0057,54,0x9c185611c464decc4f18ca316a62c8a83964d2cb237c4a568b0c1dea2c2c8e28d721afa5a4872496942d1e0150003001a0aae1270211056431c263a4551927b0a5e179c9b998e431de5cf01460ca616d602a0bcd0c29003e63c86bf98ed31ce63802b30037⟩,
⟨2827,0x1bd712583841b00d504c02400f0057,22,0x58616d82dac2c2c02a18e00acc10882b218e131c800682ab803731de63c86bf801f2e780a30054179a⟩,
⟨2828,0x11084001fa0e506e03601aa0cd,6,0x970159e25985960b4a18ca⟩,
⟨652,0xdd5892c1c20d806a8260120057,66,0xb2c950c1d52599c73216df161862d052b989e313a626c50c8e23139459946440f59190033ac6770bb417583d7c064853918842a1c5858ca616d611c0054028c2fdc5e68bc499061afa5a487248f572d1e015029785e726e600682ab8ecc093810882b218e131c863bcc7898ed1852007cc7398e00acc00dcc790d7f⟩,
⟨2827,0x1bd6dd569b849622d0e806682e010007a03c01c20d806a834419c0c8054826012007903601a0080018,20,0x1eb03ba870209070a7e496c77193731c92497c93d98f131da639c2b10b6531c01598c720d27⟩,
⟨168,0x24b08003841b00d504c02400ae040,65,0x12c425ba577885b0b5429ee52b4585965d1c3a3850c14989f31103b5c63597df30c46178c331849167e56785a28f2a2f305e689f48b4b29101588ad3005f01502d949b98d7d2d1c3924b4a168f00a800182ab927b093810882b218e131c830a400f98e71d703be01460d722d243b30c700566006e63bcc790d7f⟩,
⟨1412,0x1bd703881a00ae0490208080022005,3,0x1610bcd173c⟩,
⟨2827,0xdd56d3b3fd9d108003841aa0b0054821c0f00710340124060011,19,0xc804888a0035e223c732142c0f02434485b157729123c74795168e2d241270037801a⟩,
⟨2827,0x6eab3fd9d108003c01c20d505802a410e0570248104060011,24,0x2f2e5fac0330b6d18843cc8585848918c83b8c6b398f131da639c037801a1d703be06b916921d9863bcc790d7f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨2829,0x369db21d3767442000f907a03c41d00e106e03601aa0c805d02c0152087,18,0xaef1500258653c8c3292dd296662f886890b6218c2e10abb95712af05224b471692⟩,
⟨106,0x6d3b4db97607883841a209004501e40b005702480c0040005,11,0x1b38b9d8ca62f3259340350d7f093863b40378422⟩,
⟨3448,0x12584001e20e807083601aa0d006682600ae018,23,0x4e0c2b08e2326f66278c6518b53164541c6f89659238a4dcc6be8e492d285a3c02a127b31c863bcc790d7f⟩,
⟨6,0x12584001c20d806a8260120057,53,0x173b2f321b380720ca61af001a86358c4c1e542c34a568b0b08e01c7005411c51ace35f4b4a168f00a8001800d0557093810882b218e131d22a8c93d852f0bce4dccc7218f131da30a400f98e71d703be01460d722d243b30c700566006e63bcc790d7f⟩,
⟨6,0x92c1c20d806a8260120057,37,0x17972fd603945b68c4c16ca319077196d82b9e5b580030eb81df00a30614801f31e263b476618e700341088c7005570ac8159801b8d721ace6384c7218ef31e435fcb490054⟩,
⟨31,0x4001fa0e106c03541920c1058026c122060,14,0x7f30f941ed460749c6189a313e384870a12a0238a5a3893f95a6⟩,
⟨55,0xdebe7442000fd07083601aa0b004881800ae0490200064010005,17,0xb49313e271070a012f11e45a38c7698e724fe2d94c7798f21afe16c4ba4979a⟩,
⟨55,0x1bd7ce8892c2000fd07803841b00d5048815c080019,32,0x1a4e3850167189b04623d98000001a006e20fc40188472f34471476618f131da49fc2d882d61852007c5b298ef1c9235f49b998e731e435fc19885e7⟩,
⟨106,0x33a224b08003f41e00e106c035412205702000a4032005,49,0x3f5071c5d8c023026532585e6403201ad11e4349c6530e141bf06278c3113ef02ae16602c90d72093649fcad305b105ac0cc42f38c641852007c5b28e491afa4dcc76618ef31e435fcc7898ed31ce36a0c7f9906006e359cb4700f6⟩,
⟨106,0x19d112584001fa0f007083601aa09102b8100032005,57,0x7681ce405740d697951cc8329847916ec321e3e5476b992130923f94ae5938b30c004c47950b4527d2522002f880300d44714b4716942d1e63d093f95a60b620b5819885e718c830a400f8b651c9235f49b998f131da639c75c0ef8320c00dc6b916921d9863bcc790d7f⟩,
⟨55,0xce8892c2000fd07803841b00d5048815c080019,18,0x40185992910007000d006a1b5063fcc8300371ace63906be968e16ca63bcc790d7f⟩,
⟨106,0x49610007e83c41c20d806a8304160091,9,0x138c1c24383c956127f2b4c007c7249373⟩,
⟨168,0x3536148070834412206802b8124010005,8,0x58a06b45ff0ca611e44a986938d7f⟩,
⟨652,0x6f5f3a224b08003841b00d504c015c080029,48,0x18840a9876f09c42af82d2459f989f322002a0757190e02ae20fc16c03312d1c3be4b490d721d9863d0c7898ed24fe30a400f8e4931ce14bc2f3937324f6639000d0557006e01a85b28d7d000c0150c7798f21afe5dc0bcd17ee⟩,
⟨95,0x19d112584001fa0e106c03541740a9048821c0ae040,37,0x113728585174a5f92ab2dd862acc511849321e3e5458f15cb167e2d2c2ae0b4527d2522002f91c526e66384c72168e1c925a50b47927f2b4c00dc0350b6531de63c86bf8d7d⟩,
⟨31,0x19d112584001c20d806a82600ae040,60,0x1cc82c30c4d8e72194c385002e006001505facbcc176d2edc5da80b788331e543130099881d1d703b8c77c1906051820fc16c080300be006893d85570a5e00dc0350c29003e49fc5b293730662179c6b398e41afa5a48724968f00a8001876618ef31e435fcc7a0efa31e263b4c738d72⟩,
⟨55,0x197608003841b80da06c03241740b0050026c122060,8,0x1f2e386820f92a009363dacc6e91c5⟩,
⟨95,0x1babce8892c2000f007083601aa0a804c015c032005,67,0x3d649eb09b717dc2bcca9c8abf31380b183098b7210a21ec070d05260a48149c29506fd12401bf80990053138802a00ba80fb02d220fc09685b1185200dc2c4875800f664709b98d6731c835f4b4716921c925a50b478054000c3b30c7898ed31ce168c00f97492ee05e68bf71802320c0b5440198ef31e435fc19885e7⟩,
⟨95,0xdd5e74449610007803841b00d505402600ae019,22,0xc93189b31ba3d9800d80110034017c40183310bce47149b998ef31e435fc724800631ce007cba49906⟩,
⟨307,0x49610007e83841b00d506482a4122057,19,0x4358a4a18cb31923df89c594cf29d80d60950137331c863bcc790d7f1afa5a48b4a168f⟩,
⟨95,0x6eaf3a224b08003c01c20d806a82600ae019,26,0xc9907270eb02e402c182d60b6230a4099805f2e9264189b983310bce6390c7798f21afe35f47248054000c639c5e5801f⟩,
⟨652,0x92c23010007083701b40d8064826012205702080a4032005,14,0x1b85890eb001ecc8e13730662179cc7218ef31e435fc6be8e49⟩,
⟨652,0x49611808003841b80da06c032413009102b8104052019,15,0x626c70d0f660018006814612a0238a4dccc7218ef31e435fc724849b⟩,
⟨2119,0x6d3b3a224b08003841b80da06c02a0130091038815c082019,40,0x19dc30c864389ca0c260198030012d0bd2004413a82370b0616c4614828c2f305d1cba5176e2ed40ad043502d512b0200c19885e7238a4dcc6b398ef31e435fcc7a18f131da639c5e585a3⟩,
⟨2827,0xdd567442000f007083601aa0c805d02c015209b048821c0c00570208064028008,15,0x5d20bf6826516da1d60c9c19321afc63bc2d18c2931ce63c86bf8fe5⟩,
⟨2829,0x37559d108c84001fa0f007083601aa0c805802a413605802b8104010005,17,0xb6d16805fb0bcb97472e8c35f875c0ef81ae45a4876618ef1852639cc790d7f⟩,
⟨2827,0x674449610007803841b00d504c015c032005,36,0x16161c9c5c80583161a03d89b998e41afa39245e585b105ac30a409988471d703be06b916921d9863bc771805f31e263b400f968f2d1c001802a18e731e435fc19885e7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨95,0x33a224b08003c01c20d806a82600ae019,34,0xbf60b6d2e8e52705c80f6a00342c2c2d88c290266211c75c0ee31df0017c8e293731ae435f8b4716922d1e01500030ecc31de63c86bf98f131da639c5e5801f⟩,
⟨2119,0xd3767444620e106d03401740b004d8244110087,3,0x49ccc94182e⟩,
⟨2827,0x34dd9d108003f41e20e807083601aa0c9058026c122087,17,0x111721d461c0b6d98cb319253d49c59389108e41507f3168e2d245a50b4792ac⟩,
⟨2829,0x337410007083701b00d0048822810c060,6,0x9410e1a31ba626c7b58f66⟩,
⟨652,0x674449610007083601aa0c904c015c052019,30,0x3e89412eda3a784239746161641507f3028c0662179c6be968e2d24007c00d0b0d2558017c003168f00a83924c7218ef31e435fc8e29373⟩,
⟨2827,0x37afa9b08003f41e20e106c035416009104381800ae0490208090032008,19,0x59646530e16035a2fb801483a120026074c4f8e1a0eb0160cba48d7f2d1e4ab007b001a⟩,
⟨3448,0x6a6c2000fd07883841b00d5058028012208703401800ae04901c0090032008,15,0x59646530e16035a2fb8c9603a120026074c4f8e1a1afe5a3c956001a⟩,
⟨652,0x33a224b08003841b00d505402600ae019,45,0x176d05685d18490010e157a1d606bc0eb810843be0c830b0b0b6230a4146015705aa200c19885e71ae435f4b490ecc31e863c4c7698e70b46007c00d0b0d2558017c003168f00a83924c7218ef31e435fc8e29373⟩,
⟨2827,0x33a224b08003841b00d504c015c042019,25,0x19320e4e1d606be801f161a4ab002f968f1c926390c7791c526e60b5861481330518001802a18e731e435fc19885e7⟩,
⟨95,0x19d112584001c20d806a82600ae019,57,0xbee058c53e45fa8e641c9a295c0348c6b1e542d00a568eb81df05fb0bcb99062e8e5d18ba1974904ca2c2c16b05b1185204cc14600f600342c34956005f0b460cc42f391c526e635c86bf18e41afa5a4872496942d1e01500030ecc31de63c86bf98f431e263b4c73801f⟩,
⟨307,0x67442000fd07803841b00d506403001600a8050026012206002b810403000a,47,0x900d783a11cc8400407d0b0c303a2144c4d989f194c386875c193e01503be0bcc19062edc5dacbb5177002d40a8041f815705b020c82a208031ae46384c7216922d1e3b30c7a18f131da00682ab98ef1852639cc790d7f⟩,
⟨652,0x6f5f69fa6ecff67442000f007083581aa0ce05802a411008703c01d80bc050027813408c04101d009002c00c,23,0x13d41e98a9513880ef07df08c73098223c43c949c06da3ad07548eb82d1c5a4876618f131da639cbbe97ae⟩,
⟨2827,0x1b4ed3767442000f907083581aa0ba05802a4110087,13,0x16e5295052987df984c29385224b47169231e863c4c7698e7⟩,
⟨652,0x6f5f3a210007803841aa0d105d02c0152091044021c0d0057026812408203a,41,0xe5f0f1c33001e989060778231c43c836d123a3b78585828c0a4a35986210bfe1ac801cc0360ceb179a02a09540d271ae435f8c7a18f131da639cc748aa331de63c86bf81ad00345e68bd717e1⟩,
⟨2827,0x2000e106e03681b00d005d02c014009b048822010e060,2,0x7cb8e1a⟩,
⟨307,0x19d112584001e00e106c0354130057,47,0x5e5cbf58bcd16da3130c9c190605182c2c0d68ca6321e1b302ae0133066247146b38d7e31e263b45e5801f0a5e179c00d0557185200dc1f9849b0ac8638493d805f31c863bc003168f00a83924b470d7d26e6639cc790d7f⟩,
⟨285,0x34dd9d108003f41e20e106c03581aa0ba058028013609104381c80d2060,23,0x54c8b7c95392a105a98ab8950a023a3a78b4916941fca2c2cb4718b7313462fcc4e18b4313a3868956168f⟩,
⟨652,0x6d3b6422290fc07d82000fd07c83d01e40f106c03581a00b0,9,0x15322df254e4a8416a62ae25428b8098b4⟩,
⟨31,0xce8892c2000e106c0354130057,73,0xe162dde2fb873200271ce4136c02e8f2a05183ae077c17eb2f306418bb6976e2ed45dc00b4811d02ae20c81d0854410064770c5f98b7303a3f947f182fb313a6270c4d189f161638689560133185200dc00d03f324f6155c2b2005f1796007c9b98d721afc6384c720d7d2d1c5a4872496942d1e015024d80061d9863bcc790d7f31e863c4c7698e7⟩,
⟨95,0x1bd7d6383e01e00c005402000d00570148064014005,10,0x9485bc1dbc256003e97701ae463bcc790d7f⟩,
⟨285,0x67444960f807903c01800a8040015c032005,28,0x2fda5dbc5bf82b40b78256075c0f2a1dc63be0c83005f10bc0b5440183310bce35c876618f431e263b4c7385a316ca63bcc790d7f⟩,
⟨307,0x1a6ece8892c2800c005d8200040019,7,0x18a82b7868031c8168c4a08b65⟩,
⟨652,0x1ac70a083e01e40f0035015c082019,8,0x16fe16f079517ea320c5e14bc498f4⟩,
⟨307,0x1a6ece8892c2800c005d8260100019,4,0x2661c9cc720b65⟩,
⟨1740,0x19d112583841b00d506482600ae019,30,0x21898dd127c006c008801a023a0d60099828c238a4dccc720d7d2d24001876618f131da639c7af96d62db02d94ae7801f00a863bcc790d7f⟩,
⟨2880,0x33a224b07b029814009804882200fe05702080fc042018,25,0x185313704404453106d200e199c4e208790cfa14b04f288c20bfc2c186be85660a5e179c9b998e40aae63bcc790d7f⟩,
⟨3567,0x1babce8892c1c20d806a8324130057,68,0x2ac329872d192524ea299829c05f515bc1ea446c0b400f6014e40b018022fdc5e24bb80f59320c179c6b9169431da639c7af992a0a8820c85b295cf02ae200c1ac001a324662f042396d81d145b6800f8d7e1ba438647cb841f0ac863848e2968e0aae4dcc6be927b1c920fcc36618e431de63c86bf849b25400018b478054⟩,
⟨3588,0x37afb4ed9087201d20d806a834019208804381e40e206802b8104060029,14,0x8a682f12bca397c7320e721706058015017ee2ee020c80ab801a⟩,
⟨3863,0xda767444961c809483d81b00d506803241800a004c024410007f03c81c40d005701c00c0042018,29,0x114d218a57945a00e6411b039c856f0b832fd65e14bb6976c31e863c4c7698e716ca155c20f856431c26390c7798f21afe47149b9849b⟩,
⟨4089,0x1b4ed90830010007f03c81d40bc04101f00e0060027,7,0x5ff03d497831cbe23607390ade⟩,
⟨3863,0xda767444961c807b03601aa0d0064830014009804882000fe07903881a00bc05701800a4042018,37,0x3280f3e236057897882ff85fb4bf497e814cc3fe45a007b002c03c5c19885e71d9863d0c7898ed31ce107c2b218e131c847149b9849b0034155c4190b6531de63c86bf8d73⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨382,0xce8892c1c20d806a8324130057,72,0x229a0bc4af28e5f1cc839c85c181602fd45db0bc2817e0a723c5c7ac0e041d703ca87718ef81bde3748c9188321c3262f0c39854410063e5c423992a1d140d6000d041f07e649ec2ab85640d984a808e293731afc6384c720d7d2d1c5a48724968f0936001876618f41df463c4c7698e71ae43d7cb6b16d82db42d94ae7801f00a863bcc790d7f⟩,
⟨285,0x67444960f807903c01800a804c02000ae019,18,0x21898dd127c006c008801a023a47149b9828c16ca63c4c7698e71d9863bcc790d7f⟩,
⟨1740,0x6f5f3a20f407083701b00d505d02c015209b048821c0d00570248104032008,29,0x12c725ba2fb889b9849058c42fca3e0f92108e14904e20758015003ec09785832f345d24c7798f21afe5a38c7698e70b4616c400d0fe5⟩,
⟨1740,0x33a224b07c03d01e00e106e03601aa0ba054824410e06802b8124082019,42,0x643861319dc17a44e50c32046e09d4097806300c05d1cbcb974a2fd85facbf40eb816da3b8c77c19060d9800688e293731ae4359c6be96921d9863bcc790d7f31e863c4c7698e70b620b5819885e7⟩,
⟨285,0xce8892c1c20d806a82600ae019,38,0x771893c320c10c42c4974931ba2e407b586cc023a04cc2d8828c238a4dccc7216922d285a3c0030ecc31e263b47af8b652b9e63bc61498e731e435fcc8d017e2db05b5800f8054⟩,
⟨307,0x67442520f8078015c092041,5,0xb6d2fd66418bb69770⟩,
⟨1740,0x1a6ece884a01800a804c01a0092018,6,0xb4854410062d9400d0557⟩,
⟨3567,0x6eaf591a9b07f03841a209104001c40d0030,4,0x19d623fc9540d27⟩,
⟨3588,0x5e010007f03c81a00ae049,2,0x6b18c42⟩,
⟨3722,0x4601a807a03a01b80d806a83341740b00548244114087,7,0x57b496396e025be411cc909692⟩,
⟨3863,0x69033a39a40d405001aa0c005802a4130095048821c10007f02080e0060018,10,0x46c08c20cae1ef429c104325b84b7496f8871⟩,
⟨4089,0xdd5e7444960e106c035413005702300e0042008,79,0x4984c180ae00ac2606446c13de1f3a2d00675945d18645b8016295f432463a2865300601afc0068bcd18bc1c323e5c7248bee258e3c5cc248f9207e6126cbc48f591546211c6f7891d0a5e179c5b917ee320c63c4b490ecc1ace5b687af98ed24f6155c2ae06cc02662d94c8d16d82dac30a40bf18e72b9e007c08e91c531c26390003168e1afa63bcc790d7f26e65a50b478054⟩,
⟨4089,0x6eaf3a224b07083601aa09802c815c070021,49,0x36810f2397c4660e8212100bd8039806c1ff22ff8c7a001a0aae5f8448e8b7231e263b46b38b652b9e14bc08e85e726e6639075c0ef51c085fb8c830f592db46468b6b0c2902fc639c7af96922db0007c02a0d721d9863bcc790d7f⟩,
⟨4089,0x37579d112583841b00d504c015c070021,85,0x41d28583b5c447876d11322b8056f08d816800574a2e8e642dc0648caf68e8a194c06147fc8bee258e3c5c6bf16942d1e63d02b2001a31d22a8cbc4979a2fc262f042398491f2437bc48e852f0bce2dc8c788d6731da5a381f9849b1afa155c2ae06cc02662d94ae791c526e66384003127b023a639075c0ef51c085fb8c830f592db46468b6b0c2902fc639c7af96922db0007c02a0d721d9863bcc790d7f⟩,
⟨4802,0xdebed3b4dd9fece888c03500f406e03601aa0b0054824411008703881a0082039,22,0x450076d17dc3990963943c25ba223c89b8fbe217e2710c8989d315282a443bd169231e863c4c7698e7⟩,
⟨3567,0xdd5e7444960e106c0354130057,58,0x7fc853925843ae077a8e0430923e484238def123a2dc8bf717891eb264186b90d671afa5a38b4916942d1e3b30c7898ed1ebe5b682ab83f3093663a4551852f0bce49ec2ae06cc02662d94c8d16d82dac30a40bf18e72b9e007c02a011d000c47149b998e131c863bcc790d7f⟩,
⟨31,0x67444960e106c0354130057,92,0x15e20ca85a0076a1ce40574a2e8e642dc057d05f71923258e37487450f171c326124c5e0f971f24211c6530539324e06146b997882f2e5f78bfe0f582fda5facbf417ee150e247475c0b6d1e5431307718ef81bde1570366013300342a8c1f9927b0aae14bc08e991a185205f85b296da2db0573cb6b0f5f003e3be8c7a18f131da3b30c7383310bce47149b98d721ace35f8c7098e431de63c86bf8d7d2d1c5a4872496942d1e015024d8006⟩,
⟨285,0x67404960fd07c83841b00d506082440ae040,23,0x54c8b6816f72b8854f8ae48e1d30bc6338c6118bc313e4fbc59b157c161c56986bf0d7d1c925a3c94196d8⟩,
⟨382,0x6f5f4dba3e12583e41c20d806a8300130057,50,0x586155702645598c8698bf1008169cc4d989c31343f94a9c8e1a16162720479012f2f345d24c77801b1ed663748e28ecd31d063b42d882d6185200dcb6c18de2b264a0c003168f00a83924b470d7d26e663c86bf856631c0007c19885e7⟩,
⟨285,0x12583e41c20d806a82600ae040,73,0xd3e035e12d42fa802712d60fd4023039900a004bcbb117472eda5db8bb5976a00fa2094771992d02ae64c040205a720983ae077c190602fc63d016b05b131e230a4c7698e81d9a2a6c5b3011d006e5b6079903310bce35c86a398ef31e435fc6be968e2d2439247ab968f00a8126c5629593250600187b580f600366374c6f11c526e61598c70001f⟩,
⟨382,0x3e01e00c805401a40ae048,9,0x85e31e220147670c2b185235c8c790d7f⟩,
⟨2119,0xd6383e01e40f003901a80d2049,3,0x3b786308c5e⟩,
⟨2830,0x7c03c81e00a803901a80d2049,7,0x3bd44220840100a63b4c788847⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2880,0x6f5f3a024b08003f41f00e106c03541820a804881a40ae019,25,0x59202681f887670b0e02fc01a86b918ef31e435fcb49001b31ba471401b98de31c0564c941968f1c925a386be9373⟩,
⟨2880,0x6f5c49610007083601aa0a804c01a40ae040,20,0x10086434c740ecd0b4e2a6c5b30b4031de63c86bf8054000c2b14ac9856631c0007c08e9749⟩,
⟨3567,0x674049610007e83c81d00e106082c0152091,13,0x184932266180a44119205ae4a0c7b598dd31bc63808e29373⟩,
⟨2880,0x37ae24b08003841b00d504c01a40ae040,32,0x32562a6c5b30def2558643c5858fe516803a78c7798f21afe5a4856285661ed663748e2803731bc6380ac99283003e0018b4780541c925a386be9373⟩,
⟨3722,0x37ae24b08003e01e80f006e03601aa0c806082e81500a004c01a00ae04802000e8032005,38,0x4db8b4b17dc539ca9c052a011c272003d039604f416f03d808b610f43b78c74007d00a601f00ab82d50b2463c409f8aa2100a30ac61483310bce35c8c790d7f1afa5a38ba49770⟩,
⟨308,0x1bd7d36e74049610007e83841b00d506082a012206802b8124080019,24,0x313e2cd870a0a94015004d0c76801b31ba4714bcd003731bc6380ac992832d1e3924b470d7d26e60b5819885e7⟩,
⟨308,0x6f5c49610007083601aa0c105402600ae040,50,0x4db8bee29ce02382950b4b0f6022d81cc807a2a7063a0029807c02ae16484e48aa2100a04d009782d60b623a2803503310bce5a505628566003663748e2811d2e925dc001b98de31c0564c941801f000c5a3c02a0e492d1c35f49b98b40⟩,
⟨308,0x37ae24b08003841b00d505402600ae040,59,0x399052b8eae1618149c75189581af0626c03d18f400fa055c6fc02d60b6263c44020132185263b4c740ecd0b4e2a6c5b301340662179cc7798f21afe3be4b490d72158a159800d8f6b31ba471408e97492ee05fb801b98de31c0564c941801f000c5a3c02a0e492d1c35f49b98b40⟩,
⟨727,0x674049610007e83d01e40f007083701980c105802a4122040,25,0x113728585174a5f96e0314e6124b76186330be6180acf0b451bde522016b95a625063f947b598dd31bc63808e29373⟩,
⟨308,0x1bd712584001c20d806a82600ae040,32,0x32562a6c5b302d72558643c5858fe5026800dcc7798f21afe35f4b4716921c925a50b478054158a564c94180060acc3dacc6e98de31c0007c8e29373⟩,
⟨95,0x1bd7d63e7f01f00f006002a010006a02b8064014005,4,0xbe21784020d72⟩,
⟨308,0xdeb892c1c20d806a82600ae040,70,0x98509b626e826a4c919829243450cc8041142303044dcc24985531783e7085f947c1f243e78c8b09c811e4211c09782d60b6230a47f2835800be63c4c7698e81d9a2a6c5b316da2b9e5b587af81342f345d2419885e71ae435f8c7218ef31e435fc6be968e2d2401505629593250600182b3001b1ed66374c6f18e0003e47149b9811d⟩,
⟨2880,0xdd503e01e40f006402a00d2057,7,0x3b3c7738b0e18cc05f877c0d72⟩,
⟨3567,0x1bd6ce8092c2000f807803841900c105402440d005802b8120080019,50,0xc1a922430bc3d608038b4a1dd419fc29509c814d6011803d01242fd65d1cbb6976e027e3ca87718efa31e80b542c918f1154420146160c2b18520cc42f38d721ace63c86bf8d7d158a564c941801b1ed66374c6f18e0238a4dccc7f9906⟩,
⟨3722,0x6d3b5379d012583841a209804881a80d005802b8124070024,23,0xa00d683992f3232980321927254c349c6b90d671afe03d800d98dd31bc47149b982d60acc638019885e7⟩,
⟨3863,0x353624b08003841b00d506082600d406802b8124080024,46,0x5f7192c25880e8496f9001166c6074c4e189f1c283a28b4a001b1ed663748e284e2006e6378ac99283000c5a3c02a0e491afa4dccb4702d60662179c2d20f2a31e863c408e856631c0007c75c0ef8320c04d06b91692⟩,
⟨3863,0xd4d892c2000e106c03541820a804c01a80ae040,45,0x2c62f2e2fd4ba30e5f321405680ae87801e2e3ae000d98dd238a3be06b902d61bde2d00b49006a09c400dcc6f159325065a3c02a0e492d1c35f49b980060662179c2d20f2a31e863c408e990602681598c70001f⟩,
⟨4089,0x353624b070834412207a03401600ae04901c00a4032005,12,0x2482728ba40f392f32597005412a625500b5819885e7⟩,
⟨3863,0x6a6c49610007083601aa0c105402600ae040,53,0xbee32584b101d092df20022cd8c0e989c313e38507fc81570fc43af478b85a41e5463d0c7898ef31e435fcb4a001b1ed663748e282d61bde2d00b49006a09c4641801b98de2b264a0cb4780541c925a386be937302680474003056631c0007c19885e7⟩,
⟨4089,0x69b33a024b08c04001fa0dc06c03541820a004c02440d005802b8124080029,45,0x11031fda572cc0e180d136e6338c31185f16964f54803866717dc2d245a515380cfe18acc96052a139001181cc807a024835f4b4716941ed60b5819885e715442b14ac985920acc055c00d98dd31bc63808e29373⟩,
⟨106,0x49610007083601aa0c105402600ae040,50,0x4e40b493218627c43d0e1400f8349cbb680642e8c3fe42c90aa2100a3b38c768f1705ac37bc5a0006a0662179c6b90d672d242b1407b001b31ba4714271003731bc564c94180062d1e01507248d7d26e61598c70001f023a641809a168e⟩,
⟨106,0x24b08003841b00d505402600ae040,64,0x187a2728535806602485facbcc17472eda5db803e89581dc83ca86bc18f402ae64c016b18f110083ae061498ed31d03b342d38a9b16cc01a819885e71ace63bcc790d7f1eae2b1400d8f6b31ba4714c7f8ef81ae45a48271003731bc564c94180062d1e01507248d7d26e61598c70001f023a641809a168e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨106,0x12584001c20d806a82600ae040,63,0x29dc29397ec0f000968bcc0e8a0b4c3ca8032006618c863d016b18f11d7030a4c768ecd15362d9816b92ac1a4e643c5858fe500d4138801b83310bce359c6bf18ef31e435fc6be968e1c925a50b478054158a564c94180061ed603d800d98dd31bc47149b9856631c0007c08e8ef8320c04d06b91692⟩,
⟨1446,0x34dd9fc09403001500710340064014005,3,0x1f44ac0804⟩,
⟨106,0x92c1c20d806a82600ae040,74,0x9c289ac217e51f070c867f0a5427207cb8f92008c03ec097992705ac30a47f283580b4c5d1cbcb976d2fd85fac53585bc0b483a387950ee331e863c475c18ed31d03b3454d8b662b9e5b587af806a1df063fcc830134023a0cc42f38d721ace6390c7798f21afe35f4b4716921c925a3c02a0ac52b264a0c003056600363dacc6e98de31c0007c8e29373⟩,
⟨285,0x6eab5380f006402a00d2048,6,0x43798f1100a30b06158c29⟩,
⟨285,0x6eab6f9a9c0780320150069,9,0x805108063b476798f11dce3b8c633011d⟩,
⟨308,0x3f01f608003f81f20f407783a01b00d6,5,0x16f92a6454e4b531571⟩,
⟨3133,0x37559d012584001fa0f207083701b00c805402440d2057,22,0xa7914b62dba536cb7795072a1062d0c4e989c313e3868956011d1d3c63c86bf8d7d1c924a0c77c0d72⟩,
⟨3567,0x3c01900a8034015c0900410100064014005,10,0x156007b02ae0b54c788805185630a4c790d7f⟩,
⟨3722,0x1baad4de6882b814808e04001fa0f007083601aa0b0050024410e068030015c0920410100050010005,20,0x6a0195c1d0864120022144c0e8c81194c627c0300e1a1dc602a0c788d671a8e35fc7ab968f⟩,
⟨3722,0x6eab34410007e83c01c20d806a83201600a8050024410e068030015c08203a0100064014005,15,0xae44028ece31da3a28bcb97512f765d18ba2058305ac37bc6b900f6⟩,
⟨3863,0x1a6c09402a00d004101d0064014005,3,0x1f440d0805⟩,
⟨3133,0x12584001c20d806a82a0130057,53,0xe5017ea1f88163015702b405746bc05c3185263b478b97972eda5d1802802fb16164ab07450c3d320c64c419885e71ae4359cc7798f21afe5a48562801b1ed663748e2872a0b4601a82b3003731bc6380ac99283003e0018b4780541c925a386be9373⟩,
⟨3448,0xdd5e9b33a024b0fe067033410007e83841be0d505001c409a04101c009004000c,19,0x4f989ba0f5927542eb844806c406da256c9b9968e2d282f2cbc4990631d02a885629593⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x82010001f803e007a00f001d803a007200d801a8034006600c80188030325800bc017002d005800ac01500290050009c01300250048008c01100210040643000f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c00500090010001c0028004000600080008000 else (if page<2 then 0xf837bc03d807a00f2059003c007700ec01d403a007300e401c4038006f00dc01b4036006b015023c8034806800ce0198032806400c60188030993e00c0017802e993300b8016c02d005800ae015802a805300a40144028004f02560138026804c009601280248048008e01180228044008664d00210b0f else 0x17202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa0152029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108169802f808301043c5c13e0081010001fc03f007d)) else (if page<4 then 0x1ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc019603282c200c90190160806380c6018a031006180c20182030005f80be017a02f005d80ba else (if page<5 then 0x3244647c09c8138026e04d809a8132323004c0097812e025a04b009501290250049c0930124024604880908120023e047808e011b0234046408c0117325c045808a8114022604480888110021e0438086810c021604280848108020e0418082810402060408080810001fe03f807e80fc01f603e807c80f8 else 0x323805d40ba017302e464500b8817002de05b80b6816c02d605a80b4816802ce05980b2816302c405840b0015f02bc05740ae015b02b405640ac015702ac0554c88815402a60548c84015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004fc09f1916027a04f009d813a))) else (if page<9 then (if page<7 then 0x36c06d40da01b3036406c40d801af035c06b40d601ab035464900d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c48188030e06180c28184030606080c0818002fa05f00bd817a02f205e00bb8176 else (if page<8 then 0x3ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c2038207000df81be037a06f00dd81ba037206e0c9381b7 else 0x46a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f6)) else (if page<10 then 0x4e609c8138827004de09b8136826c323609ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b00bf812b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236 else (if page<11 then 0x56c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34145028905100a1c143028505080a0c1410281050009fc13f027d04f609e813c827804ee09d813a8274 else 0x5ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba0572049415c02b7)))) else (if page<18 then (if page<15 then (if page<13 then 0x66e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf417e02fb05f40be417c02f7 else (if page<14 then 0x6e80dcc1b9037106e00dbc1b7036d06d80dac491836a06d20da01b3836606ca0d901b1836206c240a06bc057c06c00d7c1af035d06b80d6c1ad035906ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338 else 0x7680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb0375)) else (if page<16 then 0x7e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b5 else (if page<17 then 0x86c10d421a0433086410bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f5 else 0x8ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a11302258deb089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437))) else (if page<21 then (if page<19 then 0x96a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b8476 else (if page<20 then 0x9ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6 else 0xa6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f7)) else (if page<23 then (if page<22 then 0xae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c93d85620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a786cc0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c0537 else 0xb6816cc2d905b10b6016bc2d705ad0b580a302d585aa0b5264642d405a70b4a16902d185a20b4216802cf859e0b3a16702cd859a086016642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c185810b0015fc2bf057d086215ec2bd05790af015dc2bb0575) else (if page<24 then 0xbe417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf322e64742de84e20b7816ec2dd05b90b7016dc2db05b5 else 0xc6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f3))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xce419c4338066f0cdc19b4336066b0cd419a433406670ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a0633 else (if page<27 then 0xd641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a34346068b0d141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a0673 else 0xde01bbc37706ed0dd81bac37506e90dd01b9c373193d0dca64ec37206e30dc41b8437006df0dbc1b74c9b06dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b3)) else (if page<29 then 0xe601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f1 else (if page<30 then 0xee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc3990731 else 0xf601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b90771))) else (if page<34 then (if page<32 then 0xfe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b1 else (if page<33 then 0x106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f1 else 0x10da21b0435886a10d221a0433886610ca0a2c432086310c42184430085f10bc217442e085b10b4216442c08573216215842a885410a62148428084f109c2134426084b109421240bf8848108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0ff9322a20cc4190831)) else (if page<35 then 0x115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e else (if page<36 then 0x11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae else 0x125e24b8496892c125624a84948928124e2498492892412442484490091f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e223c047788ee)))) else (if page<43 then (if page<40 then (if page<38 then 0x12de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930 else (if page<39 then 0x135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0190912fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b88970 else 0x13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af)) else (if page<41 then 0x145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef else (if page<42 then 0x14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f else 0x155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a9632522a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f))) else (if page<46 then (if page<44 then 0x15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae else (if page<45 then 0x16662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c44588006a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee else 0x16e42dc45b80b6f16dc2db40998b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a02d7)) else (if page<48 then (if page<47 then 0x17662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b73 else 0x17e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb4) else (if page<49 then 0x186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f02fc30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf4 else 0x18de31b86368c6c18d631a86348c6818ce31986328c6418c6211c5870c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31107021920188631086208c40187e30f861e0c3b187430e461c0c37186c30d461a0c33)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c70 else (if page<52 then 0x19de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0 else 0x1a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf0)) else (if page<54 then 0x168035b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d30 else (if page<55 then 0x1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd801f00a835e86bc8c3d000c35dc6bb0d751ae835cc6b90d711ae035bcc8d0038 else 0x1bca3790585990f1bc637885868de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b9816f86e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa))) else (if page<59 then (if page<57 then 0x1c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38304288e0b1c1438247040e071c0c38147018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e001b8df71bec37d46fa0df31be437c46f80dee1bda2c846f60dea1bd237a06f38de6 else (if page<58 then 0x1cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e26 else 0x1d483a8c7510ea11d403a7cc9b8e9e1d3a047474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e66)) else (if page<60 then 0x1dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea5 else (if page<61 then 0x1e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee5 else 0x1ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa905300b23d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f26)))) else (if page<68 then (if page<65 then (if page<63 then 0x1f423e807cf8f9e1f3a3e707cd8f9a1f323e60c940f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b02623de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f64 else (if page<64 then 0x1fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa2 else 0x2042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff03fdc7fb0ff51fe83fccc908ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe2)) else (if page<66 then 0x20c44184830105f20bc417482e105b20b4416482c105720ac415482a105220a24140827904e209a4130825904a209241208239913208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48139026204a40908119022 else (if page<67 then 0x21444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc41948321063 else 0x21c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a22e1086810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a3))) else (if page<71 then (if page<69 then 0x2242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e2 else (if page<70 then 0x22c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a44908919122 else 0x234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b19162)) else (if page<73 then (if page<72 then 0x23c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2 else 0x2442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e2) else (if page<74 then 0x24c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a48909119222 else 0x253e4a7894e929c25364a6894c9298252e4a5894a929425264a48948990725204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f864bc93d127924f049dc93b127524e80d60939927224e249c0937926e24da49b0935926a24d249a0933926624ca49909319262))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then 0x25c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0 else (if page<77 then 0x26424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e1 else 0x26c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c909919322)) else (if page<79 then 0x27424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b19362 else (if page<80 then 0x27c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a2 else 0x28425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e2))) else (if page<84 then (if page<82 then 0x28c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a119422 else (if page<83 then 0x2940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d161451b0a35946a28d251a0a33946628ca5190a319462 else 0x29c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a1)) else (if page<86 then (if page<85 then 0x2a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e1 else 0x2ac25580aaf955e2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca911521) else (if page<87 then 0x2b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab19562 else 0x2bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a2)))) else (if page<94 then (if page<91 then (if page<89 then 0x2c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e2 else (if page<90 then 0x2cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593c586164e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b119622 else 0x2d3c5a74b4e169b2d345a64c9196982d2e5a58b4a81342d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb311661)) else (if page<92 then 0x2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f else (if page<93 then 0x2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df else 0x2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f))) else (if page<97 then (if page<95 then 0x2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f else (if page<96 then 0x2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f else 0x303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df)) else (if page<99 then (if page<98 then 0x30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f else 0x313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f) else (if page<100 then 0x31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f else 0x320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 40, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6440) : wantedMask i=outRhs i := by
  by_cases hh50 : i<3200
  · by_cases hh25 : i<1600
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
          · by_cases hh23 : i<1472
            · by_cases hh22 : i<1408
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
            · by_cases hh24 : i<1536
              · have h := outPg1472 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
    · by_cases hh37 : i<2368
      · by_cases hh31 : i<1984
        · by_cases hh28 : i<1792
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
        · by_cases hh34 : i<2176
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
      · by_cases hh43 : i<2752
        · by_cases hh40 : i<2560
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
        · by_cases hh46 : i<2944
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
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
  · by_cases hh75 : i<4800
    · by_cases hh62 : i<3968
      · by_cases hh56 : i<3584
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
        · by_cases hh59 : i<3776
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
      · by_cases hh68 : i<4352
        · by_cases hh65 : i<4160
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
        · by_cases hh71 : i<4544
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
          · by_cases hh73 : i<4672
            · by_cases hh72 : i<4608
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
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
    · by_cases hh88 : i<5632
      · by_cases hh81 : i<5184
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
          · by_cases hh86 : i<5504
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
              · have h := outPg5568 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
      · by_cases hh94 : i<6016
        · by_cases hh91 : i<5824
          · by_cases hh89 : i<5696
            · have h := outPg5632 ⟨i-5632,by omega⟩
              rw [show 5632+(i-5632)=i by omega] at h
              exact h
            · by_cases hh90 : i<5760
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
          · by_cases hh92 : i<5888
            · have h := outPg5824 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases hh93 : i<5952
              · have h := outPg5888 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg5952 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
        · by_cases hh97 : i<6208
          · by_cases hh95 : i<6080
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
          · by_cases hh99 : i<6336
            · by_cases hh98 : i<6272
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases hh100 : i<6400
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6407, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u25Bank45971) j)) : ∀ i<6440, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
