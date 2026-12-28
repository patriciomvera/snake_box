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
    let pair : Nat × Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704041802951c0341531d040309042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b0508040d0235912130560802101e0201090104150a020311010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,534) else (if page<2 then (0x1c03906100403282040110f0721070401c12e09070f050201c0200f10030c06025b019d329b7c11180603029032c401802f5010060401c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070232d36710402911060432d367104039050501bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c11080501018833f82d0406018807072d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c0300f031e050230a102bb01801f10410603318a018040200404318a01800206018802ff31a4020460411f1809032d02a530e62f100839600804019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c1904032f9902891f09030520100f0a27130425100c100230e002cb20510f07290703018732ff38019f09110e08210f0903050d00,576) else (0x19f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603378a09200304180d04081d0b060334901901a137040436e609110e29050401c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c04455729070302bd019d2f8602cf645709011708070b0201872d02a52d32a8045c35080303c0042510040331863b040801991c0c070301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c0502380102202002021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a91632010710031309027231d4681837094f0703029001cb32840830182816133e0a0330a102a30180372830060301b7180828040332c401804027072106035c018733ae217b090a132e090433fb42025a1930180704019d31a93001873711060410570a4f270a0e070433fb01b601073a050501c03807100f05050700,556))) else (if page<4 then (0x801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070335b207120305018732ff01d70910010e070301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040301e333c620205009112e080331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060236e609110e0821060336ff010806190504019d5b30e672020c2f180f0a100b032d30d002bb2f10080199070533b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b20240c0c050a00,595) else (if page<5 then (0x2f01b5020a5d018730fc02ca20205911080436de050c10010e06033001cf12120c30060201e0130c032d05022008781f04033384502047091728070202ea33a10460111f06030283300199020c0910010e111f0b0201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e12022f8502b301b7092f050336d7071110012e06032d33fb01b73018050302d232e01a1d040433ac097603020211070301c0011f010e050301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060330a103a3282916070218080301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040401c02117030436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023010050300,585) else (0x2b35d234116050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090202a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f020535b9130e0811050302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309040536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050230a102a3303020360158080201b730a102a30180371a060302905a32f508240460113e090231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f3014050700,587)))) else (if page<9 then (if page<7 then (0x1e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d0204012107022d33d801c9070508041001130a0203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f050303da2f8602cf64081001280e083c0b01432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080132a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e06022f8601d35010018008130411112e0b0232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f01402830050332f003a641071424060331b87a0640171824050800,618) else (if page<8 then (0x2df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306010291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050233a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f070201b332d36710402910010e090201b55b33e7600102250b0444050b00,602) else (0x1c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e320100806010181060800,356))) else (if page<10 then (0x1b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806032f8501ad0186191e20211236201f0b0332cf602008730d06131f0f100b0310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060102e9702d30a901a807050c0c04031b0a072276100201d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a0a02048631f00c250708061430172708090d010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b027f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f02080900,631) else (if page<11 then (0x19d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e090333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c060102bf019c2eea1b02bb0f2020311f510b02318a0180370c1421060234ae021c20100102090315130554050a0a17201202318a7b083d201806022eea1b02bb166a1f41100802019e2f8502bb681840200808090235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e130e080900,598) else (0x80840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070201e401f62f8602ca0f112057131d020f0c0230fe03d20f3a040330df039b2908110721080800,440))))) else (if page<18 then (if page<15 then (if page<13 then (0x60010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180840090400,474) else (if page<14 then (0x18070020601e0100c03030638070134b024036410080102040517210c0102e9019d2fb0042501fb04050c01210c11030f03230903150f0716170203d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d0102bf019c2f854f6002019a031c020a352f240c09141103542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331861f1c04019c21060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a201010492010101800b0200,533) else (0x36e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030306380c0800,412))) else (if page<16 then (0x1731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a29070701210e0800,417) else (if page<17 then (0x18d33170a1e05022f8502bb019f241d17060233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400905025d02d02d2f8601a301a8040b0907381111301609180807130101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908090232f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c100700,550) else (0x19d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e01b501f72f8501db30480801852a210b022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d0183172808110800,484)))) else (if page<21 then (if page<19 then (0x39c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c7071148060360019b042216210603328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb370920110500,491) else (if page<20 then (0x32b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a03804060e10140700,421) else (0x1f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713160900,440))) else (if page<23 then (if page<22 then (0x20020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df020230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b28060102f0435d230401019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01019d2f8603b3085f0811070130a303a3170861100601019d2f86028b01a8183f090810080a013288010431db047c04180500,541) else (0x2001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f040233864906020186050434b3770f131628060132be0e03773927060132f9033047201b25070102903197018801a8080611150407070a07180a0a261706130232ac01b0103f03020221080133ae06126f040203b252410302400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f1031050202b33720204a050301b602a3329008332f060301b602a3329008511106032d01e232c906774047010b0d0a2e0c025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101cc2f853a02c920181f0948090201c1010501c0010e08210502348859104e21200602338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f1110080236ef111f0807090707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c00303400206190400,533)) else (if page<24 then (0x1c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050103db2f8502ca051b0c0d0718180a0301f72f8502ca051b0c0d071811073a0c0201fb04080911050235b21e126f040320010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a1030190600,436) else (0x39d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c02021b0400,408)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x2bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c030638070234885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09151c0700,500) else (if page<27 then (0x1c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701308501f601f1182711070504200a000180010132e102cc01850e4c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180421e0700,526) else (0x180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac0180470830050201e35b2e32be1018031517180a2f0116210f010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060435aa0808317f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f0a0710200900,597))) else (if page<29 then (0x20100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f03032020200301019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070101cb2f8501eb01800f0206491f0901370c010180601f03020c060201eb01e01f060b05020180601f03060830200800,406) else (if page<30 then (0x35ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c001300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c8487703012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c0301018001032008020202060202040438030101801030210400,452) else (0x180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa040184092420240800,349)))) else (if page<34 then (if page<32 then (0x32a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f030204280700,497) else (if page<33 then (0x2d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c61d63280400,453) else (0x35b2721d030235d3010334b3771003022d35b0020331d90187020334dd018202030808020233a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f070102b35d2308390502039a4812030235a3070f12012e06012d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c17180801019c2f8502b31803210403142108072910010e0917120102fd31d10807170a0f070a10050a0a0e050c10010e09061116014001020810020133cb04086a061018200f290a00,453))) else (if page<35 then (0x1fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d70187040202be32f408285f40290700,419) else (if page<36 then (0x32a2100246040201811e213f040230e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f0918202e0600,505) else (0x34a2093769040334ac3505051748171008012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070235a3010d01071d060301f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617300a00,525))))) else (if page<43 then (if page<40 then (if page<38 then (0x3da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c2410310900,437) else (if page<39 then (0x31b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722090332ec08071704060f070a010906050a0a470a110132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df0403330400,580) else (0x32f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c022011108030560360b00,504))) else (if page<41 then (0x35aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c140a370900,541) else (if page<42 then (0x1ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080101e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad0201831131370600,529) else (0x6a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490406019d309101c03f09010710055b0a0231e037091808510602019d30911801e70a070709050a0a47060d01019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e20380800,489)))) else (if page<46 then (if page<44 then (0x35ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f050101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc03111304190601019e2f854601c518186810084f050b0136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a063b0800,519) else (if page<45 then (0x30f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e480901019d2fe10401ec040b09131b0a0709190d022f30a25d3004018c3f090817080a0c02019d31d12b0c0f0a070916030a02019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c1020060102ea09033d4105022f8602cb040b1c1b11091930170b01039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe01140d203e0600,601) else (0x32cf018006027010061008032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0203d930d90180030531a8310801990e050201f708061b07050204862f8603b308390a0408080133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff0302040404019d309101c00145050502a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f06030815060202d0071909080f060702019d2fa002b12620020810055b0a0133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09081f0702019d3091180e01b20e110807110a032e338f0803032f8502cb030902020f05100b11071851400f00,561))) else (if page<48 then (if page<47 then (0x40438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f101108410700,541) else (0x8080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e080402020638410400,361)) else (if page<49 then (0x20010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b32030331c402d60202022e2e0702338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906010f070161081906020828203f1205023393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100808030101800103200103100404030110100202100e0202180802470400,417) else (0x1800101019d31d9503f04025b01b333c6221d050235d301032d35a8020331e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333cf06027e040406024836040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80106110403029030d002cd0204080f0c14071118090107160211120201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d10189030332c51b02ca20205006031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100103080808490400,390))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301700103101002020c0202030101f00e020201fc02014b0400,507) else (if page<52 then (0x20e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700c044d0400,435) else (0x3a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100e024f0400,329))) else (if page<54 then (0x35b2060228203f120701080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411100502019c2f85038b2827100901570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed0402540500,383) else (if page<55 then (0x349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b4207012f8602ea020502cf1b09033d05025b30fc02f10110310602180731030302cb1f09032d1041070102ea09033d0839060107010441010310311f03022eef02b33d43081722070106022003011c010133d70f0701610819070135aa2020480e140601411f0f13040131d908285f040231d405170c080507114712570b00,422) else (0x1f050c010e0a170111070a025b319702c80e113806041f050202081606081f090308130a10050a0901270c0134c20103135a020231ba1f0504083f070426090135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060101fe01090b0d5e06000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300,412)))) else (if page<59 then (if page<57 then (0x34af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b0708210702030319090305141c080206070a0705040818180902010e09070908011f080302cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c240802031c090305032d070301e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070230f61f0502020f0f0a10050a0b0208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010f0907090308130a10162a0b011f0302043807030e2809011801c80f090709030c2909030711070903050711180903180705040807190709190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0803030d0f0702030c0d0209110502080a27601100,643) else (if page<58 then (0x2d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b0804020206020204041803012801020712160302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f0180600300,343) else (0x5d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710304018932be1018032c180a0f0602066a0d0001800101019d31d93003032e01e033ac28203f060132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030335aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e80180640300,397))) else (if page<60 then (0x5b34b1020201e333d70180030132eb0e122049080601018934b17e030233d70a0272040233ce09074037050233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b04033593202039066a0600,384) else (if page<61 then (0x33b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c40080134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b30180700300,430) else (0x1c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a02033940780900,488))))) else (if page<68 then (if page<65 then (if page<63 then (0x2d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a200406019d2fa002d703090287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050102cb26190908101a070103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f0301860600,513) else (if page<64 then (0x1b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f113008025b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c0101870700,521) else (0x18d0401cb040d10060402e120070305308a01c0200804030907080302ca3f070307110604100f3803051220060106050301d70a1a04040302d90804200c04060402ca460307110505019401c0042c010303070302b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f070302d901070289083007080505070104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b02090709030c1907031c090202c9100f11080710070333c907210f110117070f09027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f410101870900,473))) else (if page<66 then (0x1c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c001370304018801b60a300807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040501913f0a03060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a02510291100f30050301af121f030431d0281703070717070302d908201007080a01870800,526) else (if page<67 then (0x32a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e130f01870800,438) else (0x2af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208070504110707020b041907032001c018070514060331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c02052e2d34b9100305071108090331c401b60a1f120504070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c03807101201870800,514)))) else (if page<71 then (if page<69 then (0x1807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b605090121172801870800,521) else (if page<70 then (0x2b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03807030e01880600,552) else (0x2e3070908040202be1e020402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b00080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202200103081802023001031010020230010310080801890400,434))) else (if page<73 then (if page<72 then (0x1c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb3709081f018a0600,457) else (0x19f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c251c030908018c0800,397)) else (if page<74 then (0x1bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2021040401c02002050183019f0d1e161e010908018e0a00,426) else (0x206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d06022f8502cb1f09030c08111f090140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e30709030c06042f8502da1903050719100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070231d909030c0f0a070e080201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f070232900104101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec1202070501910700,416)))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then (0x2801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d129030320010310083801910400,385) else (if page<77 then (0x1e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103001950300,436) else (0x31d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010333ef010401b53393020402af1801100402020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e030809012f8502d208190f1811070801400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11090502070101bb061f1f030101990700,426))) else (if page<79 then (0x2a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401104801990700,404) else (if page<80 then (0x20838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d0316050307010202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830019c0700,425) else (0x2bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200838019f0400,451)))) else (if page<84 then (if page<82 then (0x19907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a50400,349) else (if page<83 then (0x1ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f8110106091706032f8502ce0b1118081107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c2001a80700,451) else (0x1fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c102f01a90700,408))) else (if page<86 then (if page<85 then (0x2c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f09182001ae0600,430) else (0x1f80714041805020b02a507030418060302b70302020a0e11070202a5071f04020b110701328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b20700,469)) else (if page<87 then (0x1fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b00711030502b007070a0707041e080101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05181101b80800,509) else (0x80103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c2901bc0700,415))))) else (if page<94 then (if page<91 then (if page<89 then (0x32d401f807031e0f060120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c02021801030808020218040401c50400,317) else (if page<90 then (0x21e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab1107011001c90600,342) else (0x1801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040306010201f60205050507100201d60a00080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c030120010302080801cf0400,322))) else (if page<92 then (0x2b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a01d70700,375) else (if page<93 then (0x34db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a802030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba0c0201e40400,307) else (0x1e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b50101358901f30200,292)))) else (if page<97 then (if page<95 then (0x1c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e702a10200,278) else (if page<96 then (0x1a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca02cb0200,280) else (0x1860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a302f10200,280))) else (if page<99 then (if page<98 then (0x5b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e0101018903970200,253) else (0x4c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f03c10200,216)) else (if page<100 then (0x2b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f03e10200,226) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f90200,185)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6440 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6440, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6440,0x1bab12584001d00e106c0354130057,74,0xb151617139207f486e13a3204a14cc4ec868c094e04740a785c71d720da471b98bf31d66144c45984a30e861b0c349868196c644895294a915683ba403a006d187030d8028858d2ed4649c6c28d943226365456b801d01fc006839c85ad163815c47088dfc25904b306fe90031b184a887c398fe31fe64048f195b11b205ab86c78e632d5a364c9c88d8b⟩,
⟨6441,0x37559a208c04001e00e106a83201740b005482440d20570208080032005,15,0x3a9c77f159532244a94a548ee9187004882c68d772d5a5ac475c1920⟩,
⟨6442,0x1baad4e04001e00e106a83201740b005482440d2048,12,0x1d4e3bf8aca9912254a52a47748c38186c5ab4b588eb8⟩,
⟨6441,0x12584001c20d806a82600d2057,51,0x31f07a30ec81d96565463492a529523ba4c87006a05c016f0c9517b82ece5d90c948f1332503ae019c85f41b0a644c6ca96b10ae2006839c8b1c1c224b306fe90031b184a887c398fe31fe64048f195b11b205ab86c78e632d5a364c9c88d8b⟩,
⟨873,0x3757ac7d36674049610007e83e41e00e907083601aa0a9050015c09a04101c009004000c,15,0xda471b98ea31766154c2794cd29763be86c28d942d5a5ac473196ae⟩,
⟨6442,0x3757b21d3667404fc24b07e83e01e40cc03881a00c0057028013c09a04101c009004000c,28,0xf38301851487ac1cf2276c6680e3c122e3dd446c8ed31774225478806d106f01bcc4b58d8517ae5ea8c0119271dd22ad056b95b1⟩,
⟨873,0xdd5892c2000e106c0354130057,61,0x16651eea276c5cb011d0b8e3b2475c992a06d2645467d8cb6322401d00368c3815683ba4028858d0270603cbb51928324e365478a16b11b0a2b5c00d07390b5a2c702b88e111bf834dc966167b259037f48018d8c25443e1cc7f18ff3202478cad88d902d5c363c73196ad1b264e446c59929⟩,
⟨3769,0x3645a6dcd1036819c0cc06401a00ae0410100064014005,14,0xbdc02d1036c5d9c1700cfb196c17400910c36321c35dcc898d95⟩,
⟨1778,0x1baad63e9b347c10007803601aa0c806002a412208702b8104040019,10,0x2e4106a0de46454b568ed31dd23c4c6c296b1⟩,
⟨873,0x92c2000e106c0354130057,44,0x51216341700c3832241bc855a0eb932400da4c9492cc259034dc6fe0dfd2006363070883390be836146bb8d932d5a398cb570d8f15ae56c49510d8b0ae200687c398fe31fe64048f1939117ae1ce458e0d90⟩,
⟨1778,0xdeb892c1c20d806a82600d2057,58,0x58c10230dce40944ec867b0d185a3808e814f1f5e615877c986a30d025acc8912a50da252a455a0c1b187030d894d8eb81b0a644c6ca8d932d5a2b5cad892a21b163e1c5eb8f7b2dee5be41b48d8f2f54163418200512ed41ce400d18fe31fe478c9c885ad163815c4c808d90⟩,
⟨3468,0x19d0125850010007f02080c0040019,5,0x6a60c701b602bd0bd7⟩,
⟨3769,0x1b7e12585e01f00f005402000fe06802b81040740310140080032005,16,0xb8e2e5877c8ec912d06454c89190e0fe2047c6c29910322636545eb85ad⟩,
⟨1778,0x6eac4960e106c0354130057,51,0x171c5cb19151df23b24c89096b1dd230e061b12921d723630379058d00fa603cbd5176a1eea649c19c85f4320a6440c898d951b263c50b588d851b162b5cad88571003463f8c7f990123c64e445eb8739163836407bd96f72df25bec1b48d8f⟩,
⟨3455,0xdd567404960f807803841b00d505402440d2057,6,0x94d8d7f1d70364cb5892a2⟩,
⟨3455,0xdd567404960fe07c03c01c20d806a82a012208002b8104040019,33,0x180b2f4c35cc6c60f74095a35fc2e3892c1e883bf878a99153224643808f8d853220644c6ca8ad701fc0068c7f18ff3202478c9c885ad1b7c64806bb96ad⟩,
⟨3769,0x6eab58fa9c07c03c0190069,4,0x1d5c3d1077f1915⟩,
⟨4763,0x37540f8078032010006902b8104040019,15,0x3b2c7890c6914da5d902c68ee918706438c890eb91b0a644c6ca85ad⟩,
⟨6440,0x3755a6dcd103f81f00da06402000d00570208080032005,15,0x35cc7ba0f44301a3c54c8a97682ed46448091190e1b0a35dcc9005c8⟩,
⟨6441,0x6eab58fa6c07c03c81e00c002b8104040019,5,0x6f40b6c64546c28ee9⟩,
⟨873,0x4960e106c0354130057,46,0x4b58a670da26034bd417680b1a30e0c8919291dd264a094d85c8252435fc78986f22df65be4b7b8f7b06d216b439c8bd716380068c7f057131fe56c4c808d901b16363c8f193911b0a6414c8819131b2a364cb5696b1⟩,
⟨1480,0x674449610007e03c41aa0ba05482800ae040,9,0xf971636364cb5694a716e26440c898d95⟩,
⟨602,0xdebe7444960e106a82a414209002b8100032008,13,0x25a1f0e10b4c7f142223c64e44c828d9316e26440c898d95⟩,
⟨1778,0x49611808003641aa0c105d82dc1520a604c02400ae04001b0064028008,21,0x9be286e61d02999880310261fc1320b4e0ec04e989d391e327226414c8819131b2a364c6db14a7⟩,
⟨602,0x37af9d112584001e20e80708354152098048015c080019,39,0x26f8869988030d461d8a03900716ae2cb859586f221b8635cc660f97236009688f193912d5a0b8019c85f401fc275409a8016294e64145b88d932ed430d8c84163b06d26440c898d95⟩,
⟨602,0x1bd7ce8892c2000f107403841aa0a904c015c080019,30,0xc41186b16b641908298f9723604a7812d09d5026a478c9c896ad2d625da8c849907186c6420b1d8369002c529cc828b713220644c6ca8d93⟩,
⟨1480,0x37af9d112584001c20d504c01a40ae040,48,0x6c13980b3042d21a639f865b1003060861a85b00d8016562d5c2e4056c0ada15842b7825a322a0058c8914a71da630d8c870b711b023adc773990832046414c8819131b2a364cb56963b2d543c406c496b12d560da46c28eb8⟩,
⟨1778,0xdbe03e01e40f006402a00d2057,10,0x42a0f020fe23ba86388c1b1b0a6440c898d95⟩,
⟨2843,0x1bd7ce8092c2000f107403841aa0a804c02400ae040,44,0x30fe4738b358b5e196c4fcc01b068c186c64385aa85130fa42050a11826402360c4003e82dc16761d8821683390be86440c898d951b265ab4b588db62c760da4bb515b101fc0068c7f18ff23c64e442b89901⟩,
⟨2862,0xdb04001f00ef070837c1b80da06b03401820ba05b82c014009f048821c080036,8,0x2d705c684d3940416544fccc6e8b55⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨3099,0xdebea6f3a024b08003e01e20e807083701aa0c105402440b00570248100050019,50,0x1d61206005061440db1880196c2d6c82493d00f121938023065b0d182cb8a938e3630ec635cc600b6a16aa555cc8487d210263650c8819131b2a364cb568e632b623e1c07f12cc25440b8019c85f4026a0068c7f18ff3202478c9c8976a⟩,
⟨3099,0xdebedf35379d012584001f00f107083701aa0c105402440d205802b8124080019,37,0x167b1bfe325c812804a133a3b6034606381da6011842b01600b36306cc8819131b2a398c75c0f8725984a8817003390be86454c8909db026a0068c7f18ff3202478c9c8976a⟩,
⟨3099,0x37afb7cd36e74049610007c03841b80d506402a012206902c015c080019,16,0x10ac204c76999091dd02dc860d9915322430d8c8719103226365437916b1⟩,
⟨2843,0x37ae24b08003841aa0a804c01a40ae040,51,0x2cb8a938e3630ec635cc600b6a0d182d54aab804613b204b016f859b16da2ad040a0c1b25444b3058d86f2067217d06ca0d932d5a398c6db163b2d543c406c496b12d560da46c2976a1d702b5cad8857100343e1cc7f18ff320217208f19391⟩,
⟨2862,0xd6469b73a024b08804001f00e106e032013e07103481140800360100044018008,28,0x1bfe5998b3d942307de325c5b9024b196c267476c0ee817cc06d86358c36321c6440c898e6300343e1cc7f18ff3202478c9c889db⟩,
⟨2862,0x37afb7cce8092c2000f807903c01c20dc06402a413009003481600ae040,39,0x33ec61c025018d0265024001a11dd22cb801400970d1818e02898eff04c8046c18802dc094c1d8821683390be836146ca8d932eba5da856b95b101fc0068c7f18ff23c64e442b89901⟩,
⟨3099,0xdebe9b449610007c03c01c20d506402e81520a0048821c0d205802b8100032005,26,0x59990dc16e43ec84ce8ee800d431c809a82e0322430d8c871391067217d06c29910322636546c996ad2d625da8bdd9003⟩,
⟨2862,0x37ae24b08003c01c20d504c01a40ae040,31,0x61a85ab92a516da52a460d92a2165c364cb568db62c765aa87880d892d625aac1b48d851d7056c42b8801a1f0e63f8c7f99010b90478c9c88b1b⟩,
⟨3099,0x1bd7dbe6b234da10007903c41c20c805d02e01600a9045021c0f006902000900400140088030010005,27,0x5e5c3e017f1116a1fa47698ea21cfc5c1c87783e0239e092c1288cb617cc00d861b190e32265d7475c08831e1a12985fa8028⟩,
⟨417,0x37ae24b08003841aa09804801a40ae040,45,0xb570fa6508c0d08c1b012e18e02898aa504c8046c18802dc0dd41d8821683390be836546c996ad1b6c58ec7880d892d625aac1b48d852ed42b5cad88f8701fc0068c7f18ff23c64e442b899010b90220c58d8b2e⟩,
⟨417,0x1bd712584001c20d504c01a40ae040,24,0x20c240b4c35112a1f5e3f8c9511003259806845970b1b1f0e63f8c7f95b1320217208f193911b265ab4b588eb8⟩,
⟨1480,0x1bab12583c01c20d504c01a40ae041,49,0x123f1eea61585dd108a204a61a0368868c1fbc27684b594a9254416b40890c1c186c046c5ce8b9e0ae22df439c95b132021bc86c091e32722364cb568f101b125ac4b558d852f543ae000c8b9c17ae36d8c898d952c760da4bb51927⟩,
⟨2843,0x3500e805e82c0152087,3,0x434ca2a1599⟩,
⟨2862,0x6f5f69da6ecff67443500f107402e81700b0054821c092011,17,0x98005006e045084e60f2039f887190d321de3f74c8a9912321c64200380019⟩,
⟨1077,0x6eaf69d9d112584001e80f207883a01c20dc054826012008702c015c092041,35,0x63acc6995bc2a4c59e021a8aa5165c2c6cc85042d156a15bc29c11cf2cd6163465b072b03542ddc2fa11e327226408c829910322636546c9976a324e0064c871908⟩,
⟨3099,0xce8892c2300f107403681a00a904c024410e05802b8124082019,16,0x30d441987d789d50e6c1d9c09a858c27226414c8819131b2a364c00c9003⟩,
⟨3455,0x1babce8892c2000e106a82600d2057,42,0x830902d30d444a87d78fe307fc15b460d90032598129421a8ed3186c3adc773990827226414c880d932d5a5aa8b560f101b125ac4b558d851d702e705eb8db632263654b1d83692ed417200d09927⟩,
⟨417,0xdd5892c2000e106a82600d2057,36,0x30d43ebc7ef05e02952205095112cc186c01f45cf057116fa1ce4ad899011afe172000c8b9c17ae068475c03390be8478c9c899131b2a364cb568db62c760da4bb51927⟩,
⟨1480,0x6f5f69d9d112584001c209804801c40d005802b8124080029,24,0x85a03b42b780160b362a9415e8832320464146c997912f762dc4c8819131b2a6454c89190e32100b8419c85f4⟩,
⟨3455,0x6f5f69d9d112582a00e206802c015c092019,27,0x325c67f09db187e04d4031805f0c4000644160960057a166cbb517912f766454c89190e32100b8440919103226365419c85f4⟩,
⟨1480,0x1bd7da7674449610007083701b40a804c02500e206802c015c092040,38,0x9fe056b19f638d88188c3f196c6300035806300be2d5400c82bf1058158429c0d7f253c1720170881227220ce42fa19051b26398cbc897bb16e26440c898d95322a6448c871908⟩,
⟨3456,0xdebedf33a224b08003e01e80f007083701b40c804c025012007103401600ae040,66,0xa871707249440b8b3b91ca29a457a496a95a327785a109fe18511c6c6208c4018ef31d263009d50cfb15542d5486e0c48187e34dc4ea89db00c6051009a82e01f0e2b582b79422085810b419c85f423c64e44c8019021cc65da8c8a80ed002c529c2e4190516e2364c7698ee7322030d8c898d952f766448c871908⟩,
⟨3467,0x37afb4ece884001c20c105802a412208703881a00b00570248064014005,19,0x3eec67d9054187e2754031813505c06440c898d952ed45eecc8a9912321c642094f1003⟩,
⟨1480,0x37579d112584001e00e106a82600ae040,46,0x7850c5028202d607d9056d1b16400c7cb81c1253c360000b14a70b903610c890ed3186c64385b88ee732104e4419c85f4320a6440c898d951b265ab46db13012c765aa8b560f101b125ac4b5583691b0a5eecc9381a1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2904,0xdebedf33a00f006402a0130090034015c014005,14,0x588c361dfe2050253007d085a1d88c898d952ed463fc2b89901⟩,
⟨3456,0x1a6ed2004a02000e106e034019e0c1054028013e096047021c0d006001b0064014005,7,0x22f403f93f00fa4383c6ff93fc⟩,
⟨3467,0xa401c40d005802b813c092005,3,0x6fc61f8bfd⟩,
⟨3471,0x674049612808003841b80da068033c19a0c1054025012206802b810006c019,26,0x8038d8016541a3032d864e20620ce42fa0d931cc62ad4ad899103226365456b801a254440a47c398fe31fe64048f19391⟩,
⟨3472,0xdebe9b73a024b08003e01e00e106e03681b20c80540250122078034015c080019,29,0x190901142dc86c78cfb1b1601ac0a20d84026a0b80c890c36321c0ce42fa1910322636546db176a2f225eec00d18fe31fe64048f19391⟩,
⟨3472,0x37afb7cce8092c2000f807803841b80da06c832015009804a01a00ae040,61,0x16b82e1850104ac18dd1d00383c3b48b550370541881389da0d1800a002c88c80a6604cc02303a41d9030700b0007f00f80200189059b00e405185b68ab410283ba46c812a216b00ce42fa0d851b28364c7318db61e8a3624bb517912f762b5cad88f8701fc0068c7f18ff23c64e442b89901⟩,
⟨4754,0xdebedf34db9d012584001f00f007083701b40d906402a4128078034015c080019,54,0x93f8b4f2724568cc28984a2d084ff0c1d18391c6c63a47dd0fb41f78400c216843101da3b4c76c0c971972324067d8cfe1b16017c4ed81441b0804d41701912186c643819c85f43220644c6ca8d931cc636d8bb517bb2b6200687c398fe31fe64048f19391⟩,
⟨6440,0x34d99d0125889423010007c038415209804801600ae040,36,0x1372434cc2b068c137c6200c3f85130a6643705ab026413b40b7008d842d0ec40ce42fa0d931f0e03f800d18fe31fe478c9c88571320252a4a118b6d2b6261d8c3518da⟩,
⟨1458,0x1bab12584001e00e106a82600ae040,55,0xb4c17001b6187032e0c8905b21edc2d009630d3716743f908130b43200664a0c350b5728462db4a548ab4252436407c3801a31fc15c4c7f95b115ae64042e403390be8478c9c88d932d5a36d8980963b2d545ab07880d892d625aac1b48d852ed45eecc9381a1⟩,
⟨1480,0x33a212807c03c01900a803c015c082005,11,0x3be4c89017e186c643840919081b0a6440c898d95⟩,
⟨126,0xdeb892c1f00f006402a013007803401600ae041,17,0x7e0ae22df439c99010b900ce42fa11e327225e4400c8b9c17ae644c6ca976a⟩,
⟨107,0x6f5f69d9d112583841b40a904c021c0d005802b8124082019,36,0x2898418073f186a03703ebc16810dc2936400c29689d500d61cd82c88767020604d4170058c0b5a4e4419c85f4320a6440c898d951b265da8bdd8019322a6448c871908⟩,
⟨449,0x1babdbe674449610007803841b80da06c832015209804a01a00ae041,61,0x1060236c566491c12d524fe32d80c68bba1eea15acb4213fc30a238d8c1d183930d43ed07dd8faf20520704801842d125c0ff82b6856f0a7001ac67d80ed1b163610c8a99121da630d8c870ee7321017d08f1939132046414c880d931cc63624bdd980200322e705eb8db632263654bb51927⟩,
⟨449,0xdd5892c2000f00708354130057,55,0x616091f89bd1eea2c605dd06c62114409436890dc0cf61a304b594a913b44a882d68112183830d808d8b9d173c15c45be87392b6264040e0807e00322e705eb85b223c64e44c898d951b265ab46db13012c765aa87880d892d625aac1b48d852ed45ea8c9381a1⟩,
⟨1458,0x37afb4ece8892c2000f107083701b40c806201a00b005702000a4032005,46,0xb2e8cb0196259d8a910e7e036c06e071b02d03100635cc60189f0a5a1c605aa813802062754387859b026a020018905a31b26398cbb51791322a2dc4c880d3700cc6448c870d772f760b8461b19083226365419c85f4⟩,
⟨1480,0x37af9d112584001e20e106a826012006802b8100052005,58,0xad196842bc238d8c7798e9318032e45aa89db19f633f865b02bf063a12440760544085a364c73197911a6e0198c89190e1aee5eec1708c3632100ce429c05f4272215bcc81056d0ad816c87698ee71e203624b5896ab1b0a583cb55163b1b6c0da4b56990516e26440c898d95⟩,
⟨3472,0x1bd7da769bb3a20f803c01a009203a01b80a4014005,20,0x9ca00a00da03a1114e222c0dc07ab1ce805b018e805810725e44170991532246438c840160⟩,
⟨4754,0x37afb4ece887c02000f807882c00f006802c015c0920440148030010005,13,0x1841d2639d02728c0100500b40bdd991532246438c840160⟩,
⟨1458,0x1bd7ce8892c2000f1070835413006802b8100052005,61,0xcb02cba32c4b3b1522196c39f80db01b825240eb080f983d1c6c620cc4018d73180627c5550b5513aa36402e4056c0ac214e02d90d3700cc4e446bb99051b265ab47318db62d54583cbdd8ed31dce3c406c496b12d5636141708c362c760da419c85f4322a6448c87190816e26440c898d95⟩,
⟨1443,0xdebe74449610007883841aa098034015c080029,36,0x9f02c6011984df16bc275413285a33100555c55282280ac23e0800b0000003216c85b891e327226414c880d931b6c5da8bcf02e1186c6420b1d83693226365419c85f4⟩,
⟨1443,0x1babce8892c2000e106a82a0130057,70,0xc6a98be2a4438d8b4396842cf6325c73f0f75036c2fdc58282d009641880b3585230a5e14b4298070c12621c343b3816001fc04e002a0103057a090c00c855810822e705eb85a3322a0b84c890ed3186c64384090ee732100ce42fa1910322636546c98e631b6c58ecb550f101b125ac4b5583691b0a5da8bc897bb3046649c0d081c1⟩,
⟨1458,0x6f5f4d99d012584001f00f1070836815009803401600ae040,31,0x26403df92cc119004b002a0762284601fc2cd831200e42db455a0814067217d06ca0d932ed45e4456b95b10ae200687c398fe31fe64048f19391⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1480,0xdebea6f4819d008003841b80c1054028013009004381a00c005802b8124014005,23,0x3600816068c19f6144c2998d3709220990091842d0ec46440c898d952f2263fc07f02e0026a5da82b89901⟩,
⟨3456,0x37af9d012584001e20e106a8304150098034015c080029,69,0x15a32bc209dcc7398ed30ae32cc65896761cfc3b4c76c0c97197259ec81281b60370363c346002f027001181d201600b364c04b078f101b125ac46c2979101fc0b80c8a991213b604d4bb5057125981720a118c362c7664382d916ab2d5a3e1c00d18fe31fe64048f19391156a56c4c8819131b2a2b5cb550db606d2398c19c85f4⟩,
⟨4754,0xdd5ed3b4da1fc08003d01b80cc06403040d005802b8064010005,16,0x180239e416801b0036c2a8865b01382f76649c61b19131b2a6454c89190e⟩,
⟨1480,0x375624b08003841aa0c105402600ae040,71,0x568ca020cb90d1830ec32d8cfb2cf61938af08d8f20624a4871b18ef31d263000330b551da61f483f88d8025981720a118d771b26398c98096aa2d583c406c496b11b0a5e44bdd8ab52b62644056b8f873224643817003390be8276c09a8c360b6407040d096ab1b6c5ab4b1d83693226365400d18fe31fe478c9c8976a324e15c4c8085a3⟩,
⟨1458,0x1bab12584001c20d505402600ae040,80,0x2d702724c6c9875196250109fe16762e18383c73f13ef03701efc464004a204a0b4002a007f02c01a3031c052d0a66204c7698138008c040c95112cc13b2642477405b016762dc82e41915026a0b80c890c36321c16c819c85f41b286440c898d952d5a398c6db163b2d54583c7880d892d625aac1b48d852ed45e44bdd992703420704ad8857100343e1cc7f18ff3202168c8f19391⟩,
⟨1443,0xdd5892c2000e106a82a0130057,26,0x9100860e7216c800d18fe0ae263fc56b99010b460ce42fa11e3272235dcb56963b1e8a3624b5583692ed45e44c9381a1⟩,
⟨602,0x6f5f3a224b08003c41c20d505482600ae040,40,0x85a2cb8801990a30d42cac55a8b570ad815b42b0856f0a70529c12d0b710be84e44c8119051b265ab461b163b1da63b9cc8819131b2a5330c8a9912321c64207880d892d625aac1b48d85⟩,
⟨602,0xdd5e7444961000708354130057,46,0x8169061225461a87f18faf07fc15b480192cc094a01ac21a8b9c17ae0968a66191532243b4c61b190e1dce64209c899053220644c6ca8d932d5a36d8b1d96aa2d583c406c496b12d560da46c2976a324e06840e085a3⟩,
⟨1077,0x674049611808003e01e20e106402a413007802c015c090040,15,0x4a94c94186a16d430805b694a91dd230d86c299131b2a364c78695b1⟩,
⟨1458,0x1bd7d4de74049610007903c41d00e106082a413006802c015c092040,28,0x239c32d869b987f01d8048ca06842d0ec42c6c808986a16d446c0a5394231b2a364cbdd95b10ae200687c398fe31fe64048f19391⟩,
⟨1480,0x1bd7da76a6f3a010007903c41d00e105d02e01600a904c024011406802c015c092008,23,0x39f887781b8239e0b4065b052d01d8099021687621b2a5da8bdd8f8701fc0068c7f18ff0ae26404c8a9912⟩,
⟨1458,0x1bd7d4de74049610007883841aa0a904c01a00ae040,47,0x3ebc951186a2022400c2e40d3700cc526c76989d91dd02dc82d914cc322a64486bb9910322636546c996ad1e205ac46c297bb2b623e1c17003390be804d421a96ab2c7636246db0369003463f8c7f91e327225da82b89901⟩,
⟨1077,0xdebe74049610007883841aa0a904c01a00ae040,25,0xb6a0fa62db4a54990e0b6404d421a8d932d6236d86c4963b2d560da4bb508832b6215c400d18fe31fe64048f19391⟩,
⟨417,0x6eac4961000708354130057,27,0x413c7f1868c259804485cf0b9d086a3e1c00d18fe0ae263fcad8990104b4168c0e081a123c64e446c996b11b6c0da4bb51927⟩,
⟨449,0x1babce8892c1c20d506082a0130057,44,0x188e276c48d883910580b0829c0d7f1b083dd47b715eb2bdc57b49c899052d5a36d8c0119271ef6068475b8ed31dce3c406c496b12d5636141708812322030d8b1d83693226365419c85f4322a6448c871908⟩,
⟨126,0xdd5e7444960e106a82a0130057,46,0x30f09310a5e14c07ba8f6e057a040cb7c16f7003216b403f0b9c0ab02dc40e0991532240b847698c36321c204875b8ee732100ce42fa1910322636546db163b1e203624b5896ab06d23614bb517913046649c7bd81a1⟩,
⟨449,0x49612807c03c01c20da06c832015007802b8120032005,6,0xa30c1c186c3614c898d95⟩,
⟨319,0x1babdbe6b1c49610107803841b40d905401e00d00570248100032005,12,0x32122dc8045013f1b080ce42fa191032263654bc89927⟩,
⟨319,0x1bab12583c01c20d505402600ae040,67,0x2724b5c18da30ec5c30c2c0e80204806e0a8310270f7e1a30299802f11900150023010307483b20af7007f02c0166c4ed014616da2ad040a0ee9321c644809f813505c007045ac06f2067217d06ca16ad1b6c58ec7880d892d625aac6c2976a2f22649cb6601a106d22b5cad8857100343e1cc7f18ff320201f88f19391⟩,
⟨319,0xdd5892c1c20d505402600ae040,78,0xa87924a19626164c2b902327de59d83df88c81cfc015003f813803704094025085600501a3031c191502c0276428982e03224204c769813302060e9061b190e32123ba02d80b3b155a2dc8af5813f067217d0c8819131b2a364cb568db62c765aa8b078f101b125ac4b558d852ed45e44c9396cc28545a2c0d0836915ae56c47c380fe003463f8c7f91e3272215c4c80807e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨126,0x6eac4960e106a82a0130057,25,0x122023e16b439c813f003463f82b898ff15ae640403f11e3272235dcb56963b1e8a3624b5583692ed4649c7bd81a1⟩,
⟨318,0x1babda76b1c49610107083040e206802c015c092019,31,0x17e830604d70a20099451582420b50276c62382d831fc08ec114001a000004f817003390be8478c9c899053220644c6ca976a2f76649c7ba95ee⟩,
⟨318,0xdd5e7444960e106a8304130057,39,0x3140801842d01da00642b685610ade04f86c20d812bd657b8af69902320a5ab46db17bb324e3dec0d0807e186c58ec7698ee73220644c6ca8f101b125ac4b5583691b0a6448c871908⟩,
⟨319,0xce8892c35019e070837819a0b70548280130091047021c0ae018,17,0x13ef20fa42282b5923829a4455483190dc2936364c2b699053220644c6ca9003⟩,
⟨326,0x3757a6ece889f84cc24b06002000e204c01b80c003a005,14,0x1bb0161193022604fb08ea073219902fa09e40d805ea8c938b71⟩,
⟨107,0xdd5e7444960f00708354130057,76,0x20c046d8acc923825aa49fc2a0814613aa555409f985130ac60e8c1c986a196c44a47d7818d200640a4497042d19f633f82b6856f0a7003b46c5806b16fe36042fa11e3272235dcc8119051b265ab498097bb3004603c7bd96cc28545a2c0d0807e186c3b4c7738f101b125ac4b558d85322a6448c87190800322e705b89910027c36d8c898d952c760da4bb51927⟩,
⟨107,0x6eaf3a224b0708354130057,55,0x53d8a1e14d22e02514c86d906520224184c350faf1f6a15b460d9003034a3dd4a6616f82dee01ac00c8b9c16e204f8c8a9912186c6438c8411e327226414c8819131b2a364cb568db62c76583cb560f101b125ac4b558d852ed4649c7bd942a2d1606841b4807e⟩,
⟨318,0x1bab12583c01c20d504c015c090040,36,0x534276c16e011b085a1d882e515ed32242db460e0c38186c0ce42fa19131b2a5ab46db0d892c760da4bae976a324e068403f15b10ae20068c7f18ff320201ac8f19391⟩,
⟨319,0x1bab12583c01c20d506082600ae049,34,0x588c6815c83bfc5510a96094c1ba821687621edc172caf6963b1e203624b5896ab06d23614bb5181c324e3dec0d0807e0ae20068c7f18ff320201ac8f19391⟩,
⟨318,0xdd5892c1e00e106a82600ae040,70,0xb8b124b27de4e48b8391c8247051688319155309461a8c1e98391f5e44a48019052205210b467d80ed1b1605106c20c72322a644886e149b1da664384ec8ee8155a2dc809f8135027c6440c898d951b265ab46db163b1e203624b5896ab1b0a5da8bdd992728545a2c0d0836900fc2b5cad8857100343e1cc7f18ff320201ac8f19391⟩,
⟨319,0x1bd7da76a6f3a024b07a03c41d00c405c02a413009003481600ae049,30,0xb3b11b81cfc2fd401400970c7032d8289803604c80c4021687621b2a364cbb500fe003463f8c7f91e327220b802b89901067217d0c8a9912⟩,
⟨324,0x7883a01b40d005d02dc1600a9050026c122087,4,0x30d43ebc8331003⟩,
⟨318,0x6eac4960e106a82600ae040,65,0xcfe197212447af006601e400d8188013f085a1d880a2149b299827644ed9915026a0b80c890ed3186c64387740aad16e457ac09f03390be835dcc8819131b2a364cb568db62c76583cb560f101b125ac4b558d852ed45eecc93942a2d1606841b4807e15ae56c47c380fe003463f8c7f91e3272215c4c80806b⟩,
⟨107,0x375624b0708354130057,44,0x1fbc3080c35096b29523ba47d786d1024416b45cf0b9d16fa1ce45eb813e1f0e0068c7f057131fe56c4c80806b00fc5a2ca150f7b03425ea8bb5192723c64e446c28d771b265ab46db163b1e8a3624b558369⟩,
⟨126,0x12583c01c20d505402600ae040,84,0x1ee857b87ab8dff1a9c325c81281b8097e18086240cfd19fc1a30017897b13b4276c20002d900be362c02c804607480c4809a97832f725da0bc7178f2f185e2cbc882a91d961bc84990d771aae36d8b550f491e205ac47d10ed21dd464887890d8515ae10c421698ff094c3d101700c382c760ce42fa00fe16da56c42cd8571320264200b0081400386438c890df500d65ab47a296ab1cc636241b48d94⟩,
⟨318,0xda601a4092029,3,0x39ec426084d⟩,
⟨319,0x6d3358c24b08c03c41c20dc06d031014009804881a00b00570248100070024,32,0x196259d86ff8cb81d00620081281b603702d58346002f13b401181d201351b26398c00e0fa205c015c4c8083390be857ac5b695b132106438c8912cc⟩,
⟨126,0x92c1c20d505402600ae040,58,0x4c8001e119022303df807f053c5e38bb3813f027c4b30af5807e02c0166c40a13911b2636d8b55160f1f443b4877519221e2436142188ab415ae10b4c7f84a61e880b8061c163b067217d007f0571320200705b695b132106438c890df500d65ab47a296ab1cc636241b48d94⟩,
⟨319,0xda601c40d2049,3,0x39ec6330c64⟩,
⟨326,0x69b347c22507a03041740b00548290128088,8,0x2a864b643fb0fe430d43e8844194a9⟩,
⟨126,0x4960e106a82600ae040,35,0x5a2c7d78b57028c400ca54807e16da4e446c993012d5851747d10431156856c456b842d31fe6404c84190e322437d4b568f451cc636502530f4400d63624b558369⟩,
⟨417,0x6ea7699ac612584642000e106e036814009104401c40b00570248104040019,33,0x16841c6c3ed07ba0d37177433f414486d11b1604fc4b593911b0a35dc6c98e6300383e88ad89908321c644817003390be82f5c2d6976a2f705d9cbd41768⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨449,0x6deb4d80e106d02e81600a9050026c122070,11,0x61a87d792a525983b0c7658eea324452a48018fa2⟩,
⟨107,0x24b0708354130057,55,0x3dec36881a112d6070480188132f500b0cbb405ad16fa1ce45eb807e32120b802168ab40ae263fc21895b115ae64047690fa232103ba861c190e32441298c890f121e8837d40358f451e925aa8b55963b1b1236d81b48e63067217d08f193911b0a36506c996ad⟩,
⟨126,0x674449612808003c81e00e006d032418209002c815c052019,31,0x647c3008131c620c8ac916531e0056686dc0db71bee17182e38db6067217d08f193911aee3b5077399103226365478a0d8532286448c871908⟩,
⟨126,0x1bd7ce8892c2000f006a8324182098048015c052019,29,0x83201023c0000d0db70ec21d40189007e067217d08f193911b0a35dcc8296ad2d6201acbb517911dce6440c898d9532286448c871908⟩,
⟨417,0x33a224b08c04001e20e006a832417405902b8100052019,25,0x7d0ece00645a60f8631c65780acd0df70b8c171c6db03390be8478c9c88d932d5a2dc4c8819131b2a6448c871908⟩,
⟨449,0xd7a6b1c3f00f907883541920c1,2,0xaf01647⟩,
⟨126,0xdd5e74449610006a8324150098048015c080019,78,0x4e396b828a258e8a1e11042e20580c75107bf1cfe39b47978f6e00a829fc544018710dc37dc6c681c130ec638cc6e989416ae2d54aab85300a6627544ed807c02583aec7c3801a1b7036dc3b087500ece0c480d08f0d00fc21648f193911aee3650c828d932d5a01acbb51791301e649c5b88ed41dce3c50b588d8532286448c87190805be0ce42fa059b10246440c898d95⟩,
⟨602,0x19d112584001e00e006a832412205902b8100052019,27,0x2b500970b3d00363c00b29959a2d6436dc6fb85c60b8e36d89c88d77320a364cb5696b116e26440c898d9532286448c871908⟩,
⟨666,0x19d112584602000f906a832412205802b8100052019,21,0x15702ca42d544ea812c003658f0acd19051b265ab4b588b713220644c6ca859b0ece0c4819c85f4⟩,
⟨630,0x6eaf3a224b08003e01e00da04881600ae04802000a4032005,62,0x961967a1f4e3db89239506204e09d8462882c156a18807a9967b208a3ec8103983d2008620cc3f98d11f2e1c605aa95570f7e254829989d513b6015003f808000f804b007f001d2722364cbc8980f320e2dc461b02df0b361d9c189176a324e0ce42fa086f1dce6440c898d9532246438c840d85⟩,
⟨602,0x1babce8892c2000f006a82601220570240100052019,36,0x48e36dc4ea8ad60eb2555cc7f001b003409d814d031204b4478c9c88d851aee64146c996ad00d65da8c938b71322030d8c898d9532286448c87190805be0ce42fa059b⟩,
⟨417,0x19d112584602000f1070035419205902b8100052019,23,0x6210c718b682b3407049d413a71bee36e00d085c60b8e4e446bb8d932d5a2dc4c8819131b2a6448c871908⟩,
⟨630,0x12584001e20d806a83241820b70580280122040,6,0x8388f9716aa555cb5696b1⟩,
⟨126,0x6eaf3a224b080035415009802b8120080019,39,0x182c2fd022f31fc135c26f801a00000994096051613aa09d86c6876705340c480d0825a00fc166c16f83390be8478c9c899051b2601acbb5179e324e20485b89910186c6420c898d95⟩,
⟨417,0x11804001f20f407903601920b8,3,0x563cb2918e3⟩,
⟨559,0xce8892c22010007c83c01c00d806a8324170087034815c0740300148080022008,26,0x1c70cfb04b00944b180d37220857fc65b189201986384720958f10e03ae06c28ee73220644c6ca9912321c642000c96b2⟩,
⟨602,0x1bd7ce8e5d84cc24b07c83801b00d5064830417409004381c40d005701d00c0052020,22,0xad011042ca657fc6db8cb60938128824c8d37089c35dcc8819131b2a5ab4b58991432246438c84042d⟩,
⟨630,0x1b7ed64674449611008003e41e00e006c03541920b804381c00740300148080022008,26,0x1c70cfb04b00944b180d3722086248aff98e1196c563c06616551c823b247800ee73220644cc8a9912321c642000c96b2⟩,
⟨602,0xdebe7472ec24b08003e41e00e006c03541920ba048021c0ae04001d00c0052008,26,0x4ed825a107209d8154822f0ece2d300d0959a2d644e446c996ad1e285ac46c2975d2f222dc4c8819131b2a058000c842d⟩,
⟨630,0x1bd7ce8e5d81f00f0070026012005701d00c0052005,20,0x89c127022f0ebe1c82035c06c886f1b0a6414bc88ee73220644c6ca991532246438c84042d⟩,
⟨602,0x1bd7ce8e5d849610007803541920ba04c024010e05702000e8060029,11,0x968b1e027600d601d8c8119053220644c6ca8019⟩,
⟨666,0xd646a6c49611007883441920300148080022005,4,0x196c032cb190d37⟩,
⟨706,0xce8892c22010007c83c41aa0c905d021c0ae04001800a4022008,33,0x25019f60264a8d0cb62dfa57fcb01910405341d9cc6a989216986384c6f81a12bc05938b1e159a2d644e446c996ad2d622dc4c8819131b2a6438c840019⟩,
⟨873,0x10007903c41d00d806803341920c405d02c0114087,8,0x2dfa4734a8c98d631266240c479104⟩,
⟨602,0xdebe74449610006a8324150098048015c080018,43,0x3c4006b96511d700da4aff8cb60534033022f0e4101b23634161025a085a151003b11e31b0a364cb58806b2eba5e447738812322a6448c8719080a7017d09c8856f320415b4c8280190ac26440c898d95⟩,
⟨1077,0x69bb3a210007c83541920ba0580280136040,8,0x16980684b1e159a2d645ab4b588b71⟩,
⟨1443,0x6b1c1f00f007001c00b2057,5,0xda11df23c006c28d77⟩,
⟨1458,0x68fc4961c008003041700a004c015c080018,7,0x15b85ad8b5e3220644c6ca8d93⟩,
⟨1480,0x6f5f5919d108003e01b40c905d02c014009b048821c0e206802000e8052008,29,0x8b01116245c3d187bc1ce8057c65b12be1a6e3ec85548842154a2a8814e02bf05525e44c010b71321c64200b00019200820b0c881913⟩,
⟨1482,0x1bd7d3767441f007803881a009a03a01b80a4018005,11,0xdc45780cd002be222c73a016d0eda5e440b0082c⟩,
⟨1483,0xdeb83300e206803081640a004d02200c005a005,6,0x48c0da311600628be41802⟩,
⟨2904,0xa703380bc050027811805e027,3,0xf1c1ef07ae⟩,
⟨1483,0x37afa6ece8892c1f00e006703300f007603881a00bc059028013c09a04602200e8060005,14,0x6680e74122e1e7046c8b581116172c6fb97cf30046448c871908⟩,
⟨1483,0x1babda867444961c107c03801b40c906082e814009104381c40d005902b8110074029,45,0xe9420d81db4a83155513b623149618b581edc05a44878a75108436842e58cfb196c4afc95f0d371f6461fc9c88d771b265e44be7980f324e641cc89190e32102ad40b00019200835d06050d7610586440c898d95⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3100,0x6eaf3a224b08003c01b00d5064826012205902b8100052018,58,0x65b1294116015ac1b893f013142314445850202da567c5528b1813aa16c85af0aaa0b9601e003685c81058168c2970d762d5a01acbc8979e324e6424c838ed41e285ac455a85380be8058000c856110de10d42b40b710ada64146c993911dce6440c898d9532246438c840d85⟩,
⟨1480,0xdebeb233a210007c03c01b40c905d02c014009b048821c0e404001d00c0052008,14,0x77c88420b900aa4bc88160003221bc773991032266448c871908⟩,
⟨3143,0xce885c01f007803881a00a004d01800bc052027,5,0xcd01ce8245c3d187ae⟩,
⟨3143,0xd3769033a22290b803e01820b7058024410e07803881a00a004d01d00c0052027,11,0x3bdc92509172a0c409c45808c51116311c3df9907⟩,
⟨1482,0xdd5e9033a224b08003e01a20c9050024410e07803881a00ae04001d00c005200c,41,0x12c31edc3dd47788d7e122e24643ce0d0b180c39d00af8aa202d2311cc410aa92aae3d4c4ea89db0b944e446c997913004649c5b899103226058000c8d37196c4af8b3d8cfb257e3654c871908⟩,
⟨1482,0x3757a40ce8892c2000f807003681a20c9050024410e07103401600ae04001d00c005200c,32,0x1b6e39b46cc0a7f0eda1ef84ed92c31edc05a44878a751084172867d92bf1a6e36146bb9791301e649c773991032263654c8a1912321c64200b00019⟩,
⟨1480,0xdd5e74449610007803601aa0c904c02440e205702000c0052018,57,0x14de2e1a57a494a13da0ad63db89f8037611702314445816d2b3e27547fb98ef319816c85af0aaa1f6a3ec82e516b100d65e44c849907156a0580802086f1dce6448c871908183801b42e404350ad02dc42b685380be86414c9396ad1b2636149c880190ac26440c898d95⟩,
⟨1482,0x6f5f69db2113381e40d005801800a404e024,8,0x1cf229fc3b687be13b65e44c078842⟩,
⟨1480,0x6eaf3a224b08003c01b00d5064826012205702000c0052018,53,0x14d2117054303d00b5e15543ec896185ca1eea3db87288e5014f805a44210e411df23b2478005c81aee5ab478a16b100d65e44c079927322a14e02fa0160003240102b0886f086a15a05b8856d320a364c9c88ee73220644c6ca9912321c64206c28c1c⟩,
⟨1482,0x1bd7da769033a224b08003fc1fa0d1064828012208703c81a00b005702000e8062029,38,0x92510de204e3bdc462879c1198301873c988205f229fcab20aa92aae0abc515155513b633ec96192bf2722364cbc8980f320e2dc4c8819131b2a6454c89190e3210058000c8842⟩,
⟨1480,0x37579d112584001e00d806a832413009102b8100052018,57,0xe7e279c29fc2b594d214544fd8a8609d531de2d785550fb51f6417287ba8f6e1ca2394053e08421c823be47648f001058172060e086f1aee5ab478a16b11b0a01acc0799271dce6454c89190e32102ad429c05f42008158421a856816e215b4c828d933220644c6ca9391⟩,
⟨126,0x37579d112584001aa0a804c015c090040,26,0x7da92c120e217206c68435200815a012d056d0ac201f861b0b71102464209c899053220644c6ca8d932d5a5ac40359927⟩,
⟨1480,0x1a9bce8099849611007c83801aa0c906082400e205702880c0040019,28,0x2b404410b2995ff1b6e32d824e043e052c35dc6ca96ad2d6256c47c398fe23c64e4416e042d31fe640419c85f432286448b1e0d37⟩,
⟨1482,0x6eaf3a024b0e004001820b804801840ae019,18,0x9f9068c03a809b06c9976a324e03f800d18fe23c64e4416e042d31fe640419c85f4⟩,
⟨1480,0xce8099849611007c83801aa0c906082a012007102b80a0040019,17,0x2950b90122055a95b13220644c6ca8ad705b810b4c7f9901067217d0c870814⟩,
⟨3100,0x37afac8d4d83541920c50120064022005,4,0x196c02d0aff8bfa⟩,
⟨3143,0x37579d012584001f20e006a83241880c105c02a012005702000d8040019,66,0x4c993262a0c1a3046283cf07c0092c04c8cfb196c0a54b1a16321a6e438488218921e0063842e415742ca636dc2e50b5531080684b1e16b21aee364cb56975d156a56c456b8f8705b810b440989db0fa43b503f899103226365478a16b11b0a6450c89190e102801f4bb51927003463f8c7f990123c64e4419c85f4⟩,
⟨3143,0x375624b0800354150098048015c090040,72,0x290859dc8e610e121c032d84e415e92d6619a06f08f6e31d6630cc4893f306b0025c05e853331086200c40987f0d1818e013205ca04d817186fb8d8d188e3070c890c36321c1f4840a05a80b5c2a943c48a9605b801f4046042d16761d8819c85f43220644c6ca8d932d6201acbb51777324e56c47c380fe003463f8c7f91e3272215c4c80807e⟩,
⟨3152,0xd91e7f02500f006002a00d40570148064014005,7,0x2284380f001b0a6440c898d95⟩,
⟨3456,0x19d012583c41b00d506482c0140091,2,0x94d12c1⟩,
⟨3460,0xd91892c25010007c83c01aa0c905d02a012205702000a4032005,18,0x774008116e425a059e8f002ca64e4419c85f41b0a6440c898d952d5a5ac4b59163c⟩,
⟨3471,0xce8092c2000f907a03c81b00c906082c0122040,3,0x6845a1959a⟩,
⟨3460,0x1bd7ce8092c2000f907003541920a8048815c080019,35,0x36106c00db70b2e1d9cc8a007d3224204cc871909155a2dc86c7963c2d640ce42fa0d773220644c6ca8d932d5a5ac4bb5179115ae56c400d18fe31fe64048f19391⟩,
⟨4754,0x6eaf6fdac712583e01e00e006d03241820ba048821c0c005701d00a4032005,38,0x7d912c32822555c7ba8f6e11083c144ed8a75103804c003f812c1e000aa843e85c71c8237dc9c88d932f22603c55a99103226365480202df0b3605803b3807d2ed4649c19c85f4⟩,
⟨4762,0x6c874d812807c02a00e40710148064014005,4,0x10025a84348ee9⟩,
⟨5070,0x1babdbf674049610007c03c01c00da064830415009102b8100052019,43,0x447845c0b56204a19d044609da0d1818e003f812c008c21d02e38ebe25343ba4c871912252436146c9979115ae56c48020f8705be166c3b38e450b2e01f4bb51927003463f8c7f990123c64e4419c85f4⟩,
⟨5070,0x37579d012584001c00d806a832415009102b8100052019,35,0x3904c890c50321c64247740aad16e44f386c005970ece01f419c85f43220644c6ca8d932d5a3c50b588d852ed45e4456b95b1003463f8c7f990123c64e446c21927⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5492,0x6eaf64624b068832415009103c81c40b005701d00e0060028,31,0x1f083d608b00f38245c6858c061cda29fc51509db2586243c67d8cb6257e4af869b9802321c20507b70a751d4c1fc4c8819131b2a3614c079927⟩,
⟨6440,0x37afa4012587002000bc05402800f206802b8100050019,21,0x98c1510141c51505160fa4555c58c140d16bc364cbcf180f16e464244099910322636542d705c7⟩,
⟨6441,0x37afb23ce8092c1f00f006601e40d4057028013c09a037018808403200c,30,0x30606380a20180c60303871cda01e04af0a7f04ca28c851505160be85da8be4180f01fc0068c7f18ff3202478c9c885ae0b8e3a987800d85⟩,
⟨6442,0x3757b23133092c1fa0d106482440f207103501a00b0038,7,0x2a147ba8f0625864af8b3d92bf⟩,
⟨5492,0xdd5e74049610006a832415009804881800ae040,56,0x325204744ed992a19f632d8aba12bf257c34dc7d919282b883db853a8ea607483c002e385ae1c8237dc6c296ad2ed4603c55a95b115ae00688020f8731fc63fc8f193910fe26448c8708141b004a7c5b9190910264f38c8819131b2a36346c205713202649c0358d93⟩,
⟨6440,0x3757a9b133092c4600f207403801b40d8064824410e07103081600ae020,18,0x9618f751edc393437f86f81a0a32d867d92be1a6e41c07fb8d952fd6649c8021894⟩,
⟨6443,0x1babd4d89984960e0068832412207103081600ae020,13,0xf75258639347b707000dfe341467d92bf1a6e3654bf59927⟩,
⟨6444,0x24b0e0040016e0a8050015c080028,13,0x80d29de5418a068b5e1b26555c5b9190910266440c898d95⟩,
⟨3460,0x6eaf3a024b08003541920a804c02440ae040,52,0xc7019a008886fd0b5c341477c8cfb196c64ac95f92be1a6e3ec8c9607d213b604702cb85c62ae8360094f991216e46438c84881410264f386c68d8420083614c8819131b2a364cb56806b2ed45facc9395b10ae200687c398fe31fe64048f19391⟩,
⟨5070,0x6c8f4d99d012584602000f907883801aa09102b8100052019,61,0x122729ec47e8a93151c259c59e4ad1902316c060f4c1718562e02620cc40187f27e6409433a157a2aee2d58346063813b4276c023012c2d5436d8acb98e931ae62e859e8b3f16865c8cacd16b21b28364cb568f142d62361400d0f8731fc63fcc8091e327220b7c19c85f40b364a7c5b695b1⟩,
⟨126,0x1bab12584001aa0a804c015c090040,70,0xb3c900a20da6158964911e31746208c3f899011704fcc812867416aa2d583df88c811181a3031c09da00a801fc023012c10dc171c6fb93ce1e0005147208597253e01f42cd82df32242ad05b688141dd230e061b0d84188e3e1c00d18fe0ae263fcad88ad7320201f819c85f423c64e446c28d94322636546c996ad00d65da8bc89927⟩,
⟨1414,0x37afb23ce8892c1e0098048015c052019,19,0x683b080800b0c20c84380f00067217d08f193911b0a6414bc88ee73220644c6ca859b⟩,
⟨3143,0x3645ac712584601aa098048015c052019,14,0x18907500bb239046df03390be835dcc82991032263654b56806b⟩,
⟨3460,0x6eaf3a224b0808354182098048015c052019,22,0x2e38a741d9e3dd47b715ef2be257c02c3191f188e166cbb5180f324e3b9cc8819131b2a6448c871908⟩,
⟨5492,0xdebec8f3a20f004001f40ae03a01800a4022005,19,0x3a2073689240f461eb8445829c01c221c07800d852f2260087739910322636540378160⟩,
⟨6445,0x6f5f4dd9d103e81c40c203a018007c022005,5,0x88b0188038424e175d⟩,
⟨5492,0xdd5e74449610107c83541920c104c02400ae029,51,0xe3867d825804a258c069b90c92caa3b24c968cb60a6a150406600bd0ea03904aba0f6e2c7857c8af796b21e285ac46c2806b2eba5ddcc938f7b1dce6454c89190e321014e02fa13910a8801bc216856f3204641400c85611b086440c898d95⟩,
⟨6445,0xcbb092c4421c00ce04401f40d506683041700b0050027412006102000c0040008,13,0x15550940472812b122907582d6490311e3272210b49e813d5⟩,
⟨6445,0x67472ec24b08804041e20e806c03541a00c906082e813a09004381840ae04c02000c0040008,38,0x926102e21be5348b2e14f32e4e32846521222284064b4ad0989b31c86254c4218552dfa6240c4798942d60567c88210c927226440c898d932d5a5ac4aff93d5196c3654c871908⟩,
⟨630,0x6eaf3a224b08083541920a804c02400ae040,47,0x3b3c06b96511d7064b42a080bd05343db806607502be0390413b00d91b1a55d00378019085a15102b0856f0a703610c8a991210b264384090ee7321017d09c88d8532046414035975d2ed45ddcbc8992716766440c898d95⟩,
⟨1480,0x1babce8099849610107c83801aa0c906082a01200570140080032014,26,0x31c00bd04d839047800f6e0b9057c8af7975d2ed45ddcc93801a31fc478c9c882dc085a63fcc8083390be86448c870814⟩,
⟨630,0x375624b08083541920a804c02400ae040,48,0x1dfe57c024e0f6e0c1002f4297863804c809b02e30f111bee1720c89190e13b6205016e04a6003416a02d7059b09c210b4c7f06ea0ae263fc3b1190104ec0ce42fa11e327223614035976a2eee5facc938f7b16766440c898d95⟩,
⟨630,0x1bab1258354150098048015c090040,16,0xae201f43b1190110280070c840c3604ec0ce42fa19131b2a5da8c93807e⟩,
⟨302,0x37afb23ce8838010007f03e81c40d0057014806c032005,21,0x61f0f780acc73680fb13122ae002a012e01fc05806c2979130463b9cc8819131b2a0b7c19c859b⟩,
⟨302,0xdebec8f3a224b078038015008003f81f40ae019,20,0x1cda1e1015d82a912c0006409708701e003614bc88ee705be0ce42fa059b10246440c898d95⟩,
⟨1480,0x1babce8892c2020f906a83241820a804c02440ae019,50,0x96115a31fee5948c72183e30723dbc4ed812c1f0e006821518fe0eb21d583b383120bb239046df012e1edc3dd4b1e15f22bde57cc19c85f423c64e446bb99051b265ab4b58806b2ed4649c7bd84a532246438c84059b10246440c898d95⟩,
⟨3460,0x6b1c49610107c038018206a030015c070019,4,0x14e6171c6fb8e41⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨3546,0x1babce884041f00f007003040c2057014806c032005,48,0xf78347073a0dda01f63db8afa0f751a342c1469484b20c3418804c48ab801063af802a013010de3614bc897eb3004608c7bd8ee73220644c6ca991532246438c8402df02c003f8298052f00f80ce44ed812c0b8c5da8c93859b⟩,
⟨1480,0xdd5e74449610106a83241820a804c02440ae019,37,0xfb520e24b046ed0f87003410a8c7f07590eac1d9c18905c61b0836342e4059b067217d08f19391320a364cb5696b100d65da8c9384a51dce2048c8819131b2a6448c871908⟩,
⟨5492,0x6f5f6479d103e81c40d005701d00e0052005,17,0x7a31cda222c3bf037600f001b43b582a91b0a5e44773816010586440c898d95⟩,
⟨5492,0xdebec8f3a224b07f03f01f20f006a83241740a0048822010e07f03e815c074029,23,0x4b08ad18ff731c860f8c1c8f6f13b620e4aba08701e00594c6c28d932d5a5ac477399103226365400c963c⟩,
⟨6445,0x6b23536170068832412208003f81f40e2030,6,0x4840d0d19f632d895f92be⟩,
⟨6446,0x1a6ece883e41aa0d006482e81600a004d8244110087,6,0x7fb96521f6a5ab4b58963c⟩,
⟨5492,0x1babce8892c2020f906a8324182098048815c052018,83,0x59e483e98b630ac447c84506740d1414d43058af61cf23b24746881c15c254188138189116222b445c08c5111623486bb155513b61bec65e8f72199633ecb3d8cb6257e4af869b992e1af03904aba0f6e1eea57c8af795f31b28364cb568f142d62361403597eb3038608cc938f7b320e3b9cc8a9912321c64202b88568156a14e02fa056d085415bcc81190523c64e4425280190ac26440c898d95⟩,
⟨1483,0x3757b7ece8892c2020f807003681920c105d0280122087030015c074029,42,0xa0785cb1630555c03c0af813aa0aa874e076e10583dd478015f42be03db87368f2b1d1829dc4370a73108437dc7208d851b265e44c079823324e3dec76a0ee73220644c6ca9912321c64200b00019⟩,
⟨6447,0x6f5f3a20f803e81c40d005701d00e0052005,17,0x7a31ce8222c3bf037600f001b453a82a90ed65e44c07816010586440c898d95⟩,
⟨6447,0x37af9d112584041f00f007003601aa0c905d028012208804381f40e206102b8100074029,41,0x154a16b22638ae790e2211c5bd08b598f8312261d07d9183c307660e4aff92be208a32d854e0839154a64bc7b993911b265ab4c0e0f7b320e2dc400c886f32246438c840ee73220644c6ca8d85⟩,
⟨6448,0x3591a9b07c03c01b00d506482c01500a0048822010e04e,23,0x493cb8b1658290857fcb01916b1fee630cc4898a0312a60f8c1d983920524afc883105c19f633f8b5696b1⟩,
⟨1483,0x1babce8892c2020f807803801b00d506482e8140091044021c0e20570278100074029,21,0x15f41edc2444c97882c324e3dec2e58b711e285ac4b56886f32246438c840ee73220644c6ca8d85⟩,
⟨1483,0x6eaf3a224b08083e01e00e006c03541920ba0540280122088043815c08003a,26,0x53e08420b463af87648f000b9664c04378d771b263c50b588d85301e649c7bd8ee710246440c898d95322a6448c871908⟩,
⟨1480,0x1babce8892c1aa0a804c015c090040,32,0x1f6a41c496085cb1b1a55d021505680ada15842b785380b9030d85b88812321017d08f1939132046414c8819131b2a364cb5696b100d601f82528276⟩,
⟨1483,0x6b23536170068832412208003f81f40e2068,8,0x1a3834346690cfb196c4afc95f0d37⟩,
⟨5492,0x33a024b07403601aa0d006482c0140091,12,0x1fee3ef0b5696b11f0e63f821511e327221294c7f9901⟩,
⟨6447,0x1a9bce8092c2e00f907803801aa0c9050024410007f03e81800ae029,12,0x1062172cc9695741e00594c72099121b2a364cb58963c⟩,
⟨6449,0x1bd7d3667404960e006c03541920a804882000fe07d038815c052019,27,0x34344840cfd19704afc95f15741d700200720896a028a364cbc898020ece165c03e801a31fc63fcc8091e327225da819c85f4⟩,
⟨6447,0x1bd7ce8092c1fc0f907803541920c1054026012208003f81f40ae029,75,0x59e483e98b630ac447c84506740d1818e013389f01a1839e40dd80952a0c409c05008b811902230469012c2aaa276c7b90cfd2cf632e095f92be2ae859547208ec91e0064c4c848ab41dd26438c97963c085436506c996ad1e285ac46c298023046129456b95b11f0e03f816f859b02c01d9c722859700fa0068c7f18ff23c64e44bb503390be815c4c80806b⟩,
⟨6447,0x1babce8092c2020f906a8304150098048815c090029,30,0xa28f001c82644861c0c36325e3db87ba95f22bde57ccc898d9500d65e447bd859700fa0068c7f18ff23c64e44bb51927067217d02b89901⟩,
⟨6447,0x375624b07c835415009802b8120080029,37,0xc501b003904b1e1912186c6438c848ee8155a2dc8c979910322636546c9806b2f2201f813b0ad72b621d9c2cb807d003463f8c7f91e327225da8c9383390be815c4c8085c8⟩,
⟨4754,0x6eaf3a024b07c03801b00d50648304150091040015c052019,33,0x13010e8171c75f129a1dd26438c8912921b00364cb568f142d623614bc88ad72b623e1c3b38e450b2e01f400d18fe31fe64048f193912ed4649c19c85f4⟩,
⟨4754,0x6eaf3a024b08083e01c00d806a830415009102b8120052019,22,0x6c219121dd230e061b1292322636547bd859b0b2e01f400d18fe31fe64048f193912ed4649c19c85f4⟩,
⟨137,0x1bab125835415009802b8120080029,36,0x1123600c890c36321c64247740aad16e44a486c6992f0ece01f419c85f43220644c6ca8d9300d65da8c938f7b00fc09d856b95b10ae20068c7f18ff320217208f19391⟩,
⟨1483,0x37afb23ce8092c1fc0f907803801aa0c9054028012208003f81f40ae028,54,0xb3c907d316c615888f908a0ce8409c45c068c0c7023143e1069f11942c604f8155513b63dc84ad8cfb2cf6172cc9692bf257c55d078016531b28364cb5696b13004608c55a8ad73220644c6ca95b11f0e63f8409990e102810a88f19391094a63fcc80963c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1483,0x37579d012584041f20e006a83241820a8048815c050019,38,0x81892fb1bc234dc65b064e0e081bfc37c065d1af0165c2ec8e411b7c172c7b70f752be457bcaf98d771b2a364cb5697eb324e3dec7c398fe31fe64048f193913224643840a129f⟩,
⟨3460,0x358e24b08083e01c00c103501800ae019,3,0x16b86fb8d84⟩,
⟨126,0xdd5892c1aa0a804c015c090040,52,0x95a36f875c0ebe1e0055d06810d370e0034142cb85c61b0864c06c00d8d0b96645494f842a32242dc861b190e321220503f88813011203f87c3801a31fc15c4c7f99010b90129413b0f7b00fc478c9c88d773220644c6ca8d932d5a01acbf59927⟩,
⟨137,0x37af9d112584001f20d506082601200570248100052019,42,0x69b91ce037e04e0c3f97230b0c213c38c0c4710b2478c9c88f142d623614bdd8c7f0a5a01f02cd8ee716aa275409a80191f2e5668c8819131b2a5ab46c98767062416f0bb503390be86448c871908⟩,
⟨630,0x6f5f3a224b08003e41c00d506082440d00570248100052019,73,0x15e92cde59dcad18cb919fc3460abb16790a4441f492393922394534890d921d203e60f4c25185613944004c41988030fe61d87d9071816ae34dc3df870f17d806fc02a008005a004e08f193911b285e44bdd8c7f2d640b844ed85330a5a01f02cd9908317463a4c778b5513aa04d400c8f972b346440c898d952d5a364c3b383120b785da819c85f4⟩,
⟨137,0x1babce8892c2000f906a83041300570248100052019,62,0x7298b051edc18683100b600aea5c047ba976e2aee55e872093b3081039a8acb958f109e2150426084d10a03ae013b04a50112638cc890b55321c27547739908272236146bb8d943220644c6ca96b100d6608cb5901350a6014bc03e00191f2e1d9c189159a2d5a364c19c85f40b3616f0bb51927⟩,
⟨325,0x1bd7d91892c3f81fa0db04001f20e006a83041740a803881900ae04c02480e8052019,52,0x1cfe59dc76a15bc2cde571076c15a31394221064b0c480f7e207067f01bf00a801fc04001381b1621500a28f142d623614bc897bb18fe5ac817089db026a14cc296807c00323e5c3b383122b345ab46c983390be8166c2de176a156a6440c898d95⟩,
⟨325,0x1bd7d91e74049610007c83801aa0c105402440c80570248100052019,42,0xb8096762e345498a8f92c7196c565cc871720279c3c000a28d952d625ac856b98d731c663a4c778b43009418e0023059b02c000647cb82e130ec2d5cad88d930ece0c482de176a067217d0acd16ad⟩,
⟨137,0xdd5892c2000f906a830415009802b8100052019,76,0x2cee56f0b3795a3197233f868c1247238848748fd12c52cf255d84e509a72016449c811983d30ac1da4c41987f27e62d584ed190e197064487208145037061d8812804a005063bcc7498ba16ae1a3031c03a402622d0c3b115b1011214cc4ed804600f804d40b000fe00323e5c3b383120b3616f08f193911b28364cb56806b2ed4649cb5902e100fc0ce42fa159a⟩,
⟨325,0x6f5f64624b08003e41e00d506082601200570248100052018,87,0x3288b2e967d2cf2485092388b820465c549f98674118a222cc1718562ae062e8c4f8ea20d1414d41ef03ef310061fc5aa0b4c1cda093412607180ece06e00508bfa089c0b3c6050db6092603b87800d941b265ab478a16b11b0a01acbae97bb2d64566855a856d320e0afc29c13910f7e0a7065b003609c20aa44280ee732241510bc882e1067217d0216856f320464140b000190ac26440c898d95321c6420c808571⟩,
⟨325,0x37ae24b08003e41e00d506082601200570248100052018,30,0x510256189a12483a80e41028a2140035975d2f760b8419c85f4003215847739912321c64202a219010ae210b42b79902320a6440c898d95⟩,
⟨1414,0x364624b08003e41e20e806a83341820b705002600d00570248100030008,26,0x308d371b6c4738ab8187f169816c88f193911b265ab4b58959a0ada641400c85611dce6440c898d953212641cc808571⟩,
⟨1480,0xd6467472ec110078834419a09001d00c0040008,11,0xe3867d825804ac599c69b991032266438c84042d⟩,
⟨1483,0x6f5f6a1b2307883b419a07d0340124048005,4,0x1cfe0574b3b0ef2⟩,
⟨325,0x375624b08003e41aa0c104c02400c00570248100052018,67,0x568cabd0cb92b2e33f8c7018e401a06350c690db62a4c545c2e58f6e2a2a17203b38586196c00d84ed84e1057e0c74154884f1bd839046c996ad00d65d74bc88f4c2d640b8419c959a0a7017d09c8856d02c000642b08ed41dce3c50b588d8532246438c840544320215c4216856f32046414c8819131b2a3c340a29927⟩,
⟨325,0x1bab12584001f20d506082601200570248100052018,28,0x188222c29a8098012e09582490750028a10b42a2175d324e0b8419c85380be84e442b79902320a64042b880190ac26440c898d95⟩,
⟨1414,0x3647a9bd2067f444221d0f705382000f907a03c01b40d106683041740b7058028013609104381a80d0057024810004e008,25,0x167a248e54188139718118a3cec5aa0b3d16b030286ba0db619f601849628d371b2836547a6001931c02d5cacd07bf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1414,0x3757b2312584001f20f006a83041300570248100052018,85,0x166f195e3bc87b7165d2cf20dc41bb100a248e2fe82b588a12394534801409ca243648741d61001200e407c7d90586152c13843df82bf05520a7018f0cb61058017c78011e31b2801acbc897bb2f9e649cb5902e10672642855a85380be8058000c8561310061d85ab989f317463445a6056d2d5a364c9c8985630fe60f4c4185b20ad00514c82959a3212641c4280ee73220644c6ca9912321c6420c808571⟩,
⟨1483,0x353614806882440d005802b8124010005,9,0x12c519f632d85fe81b6037e0b4c69b8d95⟩,
⟨2137,0xdd5e74436c0f9078030414c09603881840ae04901d00a4014005,24,0x1c9a3dd448c89ca02e80afc18f0c4210583614bc897bb3004649c17088501dce6440c898d9532246438c840c4d⟩,
⟨1414,0x1bab12584001f20f006a83041300570248100052018,77,0x15e92cee59bcad18c4413b60ac074997012a20543892393f00ad6534890d921d19f632d861f0c3c00cc3b1042c90012016401c80f8fb20b963134720858610a035dcb58806b2f225eecc9396b205c20ce429c05f41dce058000c8561322a6448c87190830fe61d85ab98e931de2d302b696ad1b264e44c1e98830b6415a00a299053220644c6ca959a3212641cc808571⟩,
⟨2137,0x1b23ce888c043a1900a404001e40f107402e81600a0048822810e05802b8124052008,24,0x2a1e33eca690c3b245c32d880f95272a4c47380308185109e0064c8719081da83b9cc8819131b2a3c506c298d7⟩,
⟨4754,0x3536148078834412205802b8124010005,9,0x2ce17fa06d867d8cb625924b1c69b8d95⟩,
⟨137,0x6eac49610007c83541820a804c015c080029,67,0x4f406661701244e0e1c61e01b607585c689170ef2196c407ca939526239c4a4872088591b6c5660af217200b0c60f4c1718ef31ae6380c41988030fe2d305ab85b20ad00514c89190e32126420c838019320215b42b08571011256688f19391320a6440c898d951b265ab4b58806b2f765f20c9396b205c201f819c85f4⟩,
⟨137,0x375624b08003e41aa0a804c015c080029,70,0xa2889c6287861e4c6a18d727de54983df88c82cec015003f8e7f196c0614b91884f18a006e05fd004a2ab0390404a868c0c7027642999912026205801d200460266040cc8705bc00323b502d80aad0ae23e84c848ee82b622b5cc808b3b16e42dc404482e1067217d0c8819131b2a364c78a16b11b0a01acbb517912f76649c03f16b2⟩,
⟨325,0xd9183c00d405802b8124022005,2,0x770f00⟩,
⟨1414,0x1babce8092c2000f907a037019a0c105b82400c20570248080032005,30,0xb3b95e92aea63acc700f6e31006204c3f8eb8017a172822097772f76566821698ff320214b431c051304c85da8c9380fe0b780b8019c85f4⟩,
⟨2137,0x24b08003d01d80e807283701b40c405c02a013e09c04b02400ae04c02000d805c028,27,0x51509f9143f3100264c65510de117023143e10d930fe82ad456b95b1102432d8c87081427e61f485b9190910266440c898d95⟩,
⟨1414,0x375624b08003e41aa0a804c02400ae040,78,0xc42143f27e45138a7787ca11482164b3b0dec028a39fc0770e410b0c06e05fd0de100500d6004b86740d1818e065b05130a662a5801b031004c81ba8216876223c64e446c996ad00d65ddc7a616b21da81fc478a16b11b0a63fc07f1912321c205017003390be816f0c850ab515ae56c43e9013500321fd02b8990110245da8c93807e2b342dc8c84881301126440c898d95⟩,
⟨2137,0xd91ea6c4961fc0fd070436c14808003e41e00d506082e816e0a0048821c0d405802b812406c008,33,0x16772aec57a4b3789c92b4647284e5121d2016401c65b0c48203e3ec802f80610b9631a878011e3272236146ca8d932d5a5ac800c89db30fe6200c1e9883⟩,
⟨4762,0xdd5ea6f3a024b10e87f036c19008003e41c00d506082dc122087030815c092019,35,0x59dcaf4966f1edc19747ba95762af4269c8938cb627e64094025052f0d1818e0188026404d8165c6ca8d932fd65ac807f013500325da8c9382e0067217d02de129f⟩,
⟨137,0x1bab12584001f20d505402600ae040,65,0x16100501f280db122e075832d8a93101f239c4a48b9008591c824a68c1e9876310661fcc7798e931ae2d5cc960b43253e1618acd07d2321416f0170191216e404d407f0ab50ae26438c8480192b622b5cc8088140fe2204c3fa081201120ce42fa11e327226440c898d951b265ab4b58806b2ed45eecc93807e⟩,
⟨391,0x6eac49610006a82a013009002b8100052019,44,0x2bc23db8c77818716aa3c006fb8c4713aa20c8c89013502700200c87001a18fc64203a807610ec42cec8f19391320a6440c898d951b265ab40359791301e31fc044859b0ece0c482de007e2ed4649c19c85f4⟩,
⟨1414,0x6f5f3a224b08003e01b40c104881a00ae04902000a4032005,56,0x2dda5bb8b8d09a72482491c9c911ca29a4486c90e901f200260f4c25185630ec63747d91883310061fc5ab8f9716aa1c60aab87bf0e1e14cc4ea80540270172c0400103026a478c9c89910322636546c997912f7631fc170859b0ece0c482de176a067217d0c871908⟩,
⟨1414,0x6f5f3a224b08003e01aa0c105402601220570248100052019,28,0x50c37dc4ea87592aae63f800d801a0b0c6448c870c7e3210478c9c899053220644c6ca8d932d5a01ac17083120b785da819c85f4⟩,
⟨2137,0x6eaf53624b08003e01c00d806a83101820ba030015c09804902000a4032005,36,0x25fc4b8c5af98ec2cde5784ae20f6e1e003cac7978957027a06fc6cc885502ee39046fb8cb632243654bc897bb301e1d9c18903390be814c029681032ed4649c2de059b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3143,0x6b1f4d9a3e12584a02000f807003681820ba050024410e070030015c09204001b00a4032005,20,0x13201efc4640d3700a801fc780006110aa39046fb93911b28364c17083390be816f02cd8ee9⟩,
⟨1414,0x6eac49610006a830415009802b8100052019,80,0xfe232042b0990258e3b4c75f0f101e563db8b3784c225c42634aa692fd1382402c8938cb8188e60f4c3b188331002d5c5ab155713b42ad00440ee9321c21648128602036c2fe834606380a6600a00230103026a058007f0f87003463f872298ff0b2e0e90ad88ad7320216188f193911b0a36506c996ad2d625e446c6808900d60b842cd8767062416f003f176a324e0ce42fa0187⟩,
⟨391,0x375624b080035415009802b8100052019,68,0x2d70544c291124831b261d4b36966f1edc4fbc79587bf11903a8809e8054027001fc8128e7f1cda314042a8a680d1814c04ec8e411bee011808181353224006476a190e1f42642477405980eae2dc85b88586030e0c482cd85bc1b286440c898d951b263c50b588d852ed45e44c07992718fe3634044806b05c201f819c85f4⟩,
⟨1414,0x6f5c4960f8070026012006802b8124052018,30,0x318ed3189a12487888df702ee10b42a20d852f225eec17083390be815bcc81190500321584773991032263654c8a9912321c6420c808571⟩,
⟨2137,0x6f5c0f206802b81240880380120030010005,8,0x15101394606002805a05eecc078c4e⟩,
⟨2137,0x1babce8892c2000f807003541740a003401800ae04902000e8052005,45,0xb602cde555c7b709d51e560ac43d38cb61cfe39b40db01b810b20e8444587ab1d8820b002a191e02ee31384210e411bee5e44c07992705c20ce42fa0b7102c03b5077399103226365478a16b11b0a6448c871908⟩,
⟨3143,0xa401a00c20580268124010005,3,0xb4c61e01b6⟩,
⟨4762,0x37afb7ece883e01e006802c015c09203a01b80a404800a,16,0x55e3af8764882c063a5e44c0782e11dce6440c898d95322a6448c871908⟩,
⟨5070,0x12584001f00da068033413009102b810006c018,44,0x2d705bb8b8d09a720fa491c2b591ca29a4486c90e901f2002402c803983d30ac61d87d91883310061fcc6e8b5715542d54aab89d523c636506c985380be84e442b0856d0ad02dc4c808571320a6440c898d95⟩,
⟨3472,0xdebe7441f0078034015c09203a01b80a4014005,11,0x3b4c6c80f111b0a3b9cc8819131b2a6448c871908⟩,
⟨6447,0x1bab08003c41aa0cd06082c015e0a604702040f2061,9,0x124a31da5430a8995e11eea3db87288e50⟩,
⟨391,0x1bab12584001aa0a804c015c080029,53,0xa28325e364081388c50f561efc02a129a063a20e49e70cb6188e172c62688590ad01618c87016016e231f8c841907156a0064c80856d0ac214e02b8818705c24e4419c85f4320a6440c898d951b265ab478a16b11b0a01acbc897bb301e649c03f0089⟩,
⟨1414,0xdd5ea6f3a024b08003e01b00d506082e0130090035015c092005,45,0x166d1bc23db873f188005ae0d6005e80971da6172824906381e2237dc65b05130a5a16b854b003606200990375042d0ec4478c9c88d851b2a01acbb517772f76649cc7f80fe05c00ce42fa05bc0ae26404c8a9912⟩,
⟨317,0x6eaf4da24b0fe04001f00e006a83040d406002b8124032005,24,0x2b7859dcb3795c41edc39fc7958e8c1e5e04e009e8c700b5c39046fb992718fe3b5078a16b11b0a6448c8705bc⟩,
⟨2137,0x8c043a10007c03c819a0ba05802a012208a03901a80d2049,4,0x239c4b1c6388eb8⟩,
⟨137,0xdd5892c2000d505402600ae040,74,0xa91150f101839f875f0cfb243a06e06210c3e203e0b4009185cb10b232d80250ed30a5a18e0788831004c809b00a18597027a60f4c41987f31de635cc960b43253e1618aab99150fa416f0170191216e404d407f0571321c642400c95b1320220503f888130fe820480c38d8d01120ce42fa11e327223614c8819131b2a364cb58806b2ed45eecc93807e⟩,
⟨391,0x37af9d112583c01c00a804001fc0fa05702480a4032005,20,0x37e310c29689db1c82040c09a812e0b3616f0bb517bb10a03b9cc8819131b2a6448c871908⟩,
⟨1414,0x1bd7d91e7444960f004001fc0fa05702480e8052005,22,0x48c8c461d38276c736831d038a20b078003390be83614bc8980210a03b9cc8819131b2a6448c871908⟩,
⟨2137,0x6f5f6fd9d107802000fe07d030815c09203a01b80a4014005,23,0x57473c88a71d92222c41608c900b00c7441c979130460b844280ee73220644c6ca991532246438c840160⟩,
⟨391,0x37af9d112583c01aa0a804c02000fe07d02b8124052005,37,0x9181058376c7620d1a00c4018c62189db10b235e06268e410b0c14e00c39391320a3c50b588d8500d65eecbf5980205c20ce42fa08501dce6440c898d95322a6448c871908⟩,
⟨302,0x37579d112583e41aa0a804c015c080029,37,0xe410eb209f8097059b0b7863f811405610034000000c81871edc3dd4c8915f22bde57ccc870b713210478c9c899053220644c6ca806b2ed4649c7bd808905c201f819c85f4⟩,
⟨391,0x6dfb6420f003501a4092029,3,0x3b2442a0856⟩,
⟨1414,0x13f86dc17c0b0057829814009f04b023810e04f,8,0x20143460c2d0fa6249461e0c3b967b⟩,
⟨391,0xdd5edf849610107c83801b40c105d027c12208703201800b8057026012408003a0148064020005,68,0x1a30402892398561f6461fc5ac954a13821618b3d842319725f4c4640f5d2f442ad06f18677163064383de07b8322439e47208ec91e0034dc3df8137037e01fc02a01871ba03db87ba959a2be457bcaf993911b265e44bdd98231ef60118170876706240ce42fa0e450a6614c0296852f0206276c099859b0b785da8c939025⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨302,0x1bab12583e41aa0a804c015c080029,85,0x18d220c45490a87967b19723d809f78de311901efc7ba87bc00fe0150b3b12c72e425cc873f8e6d109e31407208cb632243b50c8709d932123ba02cc0b72030e06e0301804a00501a3031c09db0a5e14c03b100fe02c00e9007300460266040c09883121f0e00682cd85bc31fc15c4c7f95b115ae640409711e327226440c898d951b265ab478a16b11b0a01acbb517913046649c7bd808905c201f819c85f4⟩,
⟨391,0x1babce8892c2020f807003040d005702480a4032005,25,0xc431eea3db80df95f12be014b44ed8dda020604d46c2059b0b7817d0bb517bb324e3b9cc8819131b2a6448c871908⟩,
⟨2137,0x6b1c49610107c038018206a030015c092029,5,0xa73189c21087208df7⟩,
⟨3152,0x37afb7ed9083e01e008003801a80d005802480a4048008,5,0x2b71d7c3b24bc8980f⟩,
⟨3185,0x6f5f3a208003881a00c205702480e8052005,12,0x2e82464621082c1b0a5eecc010ee73220644c6ca8c4d⟩,
⟨391,0x1babce8892c2020f806a830413006802b8124052005,39,0x310c03189db1da636407880c511eea3db8af895f018a031c429c018702c04e44c828f142d623614bdd980f324e3dec17083390be86454626885932246438c840ee73220644c6ca806b⟩,
⟨391,0x1babce8892c1aa0a804c015c080029,29,0x759062463f82b0801a0032061c6268859322464385b88c7e1dce642019c85f423c64e44c82991032263654035976a324e01f8044812e⟩,
⟨2137,0x6eaf64210107c03c81820720348170092029,9,0x15f01ba03c087698f1010aa215042b0f7b⟩,
⟨2137,0x375624b08083e01e40e006082e815009f047021c0c806002e015c09804901d00a4032005,56,0x31b65ae092505222a1e1618b3d8cfe19723d5c7ba8f6e1d443748af895f01cf2229c9f988c81d7c3b4c44609da15680220774990e322437dc78807bf026001fc040005410b236146ca0d932f223dec170876706240ce42fa0e450a66040c4ed81330b3616f0bb51927⟩,
⟨302,0xdd5892c1aa0a804c015c080029,45,0x13010aa37dcc89190e0b3021640dc10250c060128014068c0c7003f80b00762074801180988f8700340c482cd85bc31fc15c4c7f95b115ae64040c3812e05c20ce42fa11e327225ac4035976a324e01f87bd8089⟩,
⟨391,0xd9189984960f003f81f40d405802b8124010005,5,0x61188c31a87800d85⟩,
⟨391,0x1babd63e74049610107c838018206a02b8124032005,18,0x37d0c430b2e39040c38f6e1eea57c8af795f305c00ce42fa05bc13b604d4bb51927⟩,
⟨126,0x6eac4960d505402600ae040,47,0x57c07b70eff0ce2310838206080a5e18e0788026404d8050c2cb8d84030e64542de02e032242dc807f0571321c642400c990110281fc440987f4102404b87bd808900fc0ce42fa0d853220644c6ca96b100d65da8bf59927⟩,
⟨137,0x23010007c83801aa0c0030015c0900410148064014005,7,0x30d8b1e0598027401f4c898d95⟩,
⟨302,0xce8892c1f20f106a8324174098043815c082021,11,0x64b896090040e561d9c9c899053220644c6ca8d93⟩,
⟨2137,0xdebe9b849612604c01b00cc04101e00e00600270120080030005,16,0x6e2027429a888b03da1eb436317aa17ae007429c05f427226414c808571⟩,
⟨3152,0x6eaf64624b08003e41e20d50648260120066032815c082030014809c030005,55,0x49bc9e4054130c2615479e00a311de55c0aac03de0f5a54803d008a111160a68069042d1b265ab4035975d17ae21047a616b20ade6408c850ab50a7017d09c89905321c6420b1e1653025c15840bf976a324e3a5076a0ee7320215c4c8819131b2a3c50b588d85⟩,
⟨3152,0x1babd91ebd049610007c835413006902b81200820300148060010005,43,0x549cb5a18d631c46360c49988f2a403efc960900418a03a5060f029b055036506c99791324e21047a616b202c0158476a0f1432246438b1e1653186c6420b58886a10e03b9cc8085713220644c6ca8d85⟩,
⟨3152,0xdd5ec8f5e824b08003e41aa098034815c09004101800a4030005,41,0x14d229ce544cb5a152731ac6388c6c1893311e4b047df8076060831404380d94320464146c996b202fe5da8c9385611da83b9cc880f141b0a6448c87163c2ca630d8c8419010ae2644c6ca96b1⟩,
⟨3472,0x37afb23ce8834419209103881a00ae04101d00c0052005,25,0xe8902be245c73687ae0f46222c1bc0cb6257c34dc6c298021dce6440c898d95321c64203b5806d05520580bc88841⟩,
⟨3546,0x1babd91ebd049610007c835419209803881a00ae04101800a4030005,47,0x3a503b7171c13aa3dd4b639573177463882a118930ece3fe4c970d901b265ea80bf976a0a7017d09c885611da83b9c78a0d8532246438c8419010ae258f0b2996b1060801d815481602f22649c4209902320a6440c898d95⟩,
⟨137,0xdd5892c2000f906a82a013006002b8120052005,57,0x37111563bc83d015262ae66358c71189325823efc7800dda00ec01b4182076b05523140b298e412c78644876a0c36321c3b9cc8409313202158429c0571011236e09c883390be835dcc8119053220644c6ca8d932d5a3c50b588d8500d65da8bc8992717ae210403f0160⟩,
⟨559,0xdd5e7472ec24b08003e41e00e006a82e810e07e03e01c00d205702401040740300148090040008,53,0x42a19a808bcb328c982ab0276c3d0029f11702314a69167b2a245a18c49146731c26378b63971c22103a3c3df8e93183c0a6c15411e327223614bae9791324e21047a60ab5320e58f061b0f6e1eea645475c0ec41dce6440c898d9532246438c8416b1⟩,
⟨3152,0x6d3b59024b0a604702000ff07e83e41aa0d1064826012206903081700a00440208060018005,29,0x160325c4637c73f13da25f6563c74105412ab00e1c0a61555196c4b0c95f1902320a6440c8996b22c786454c89190e321064042b88eb8⟩,
⟨3546,0xd6387201e00e806c03541a00c9044021c0e4070,5,0xefb2c0644208821171⟩,
⟨3152,0x1b4e125853028011e08e04001fe0fd07c83541a20c904c02440d206102b81100820380180060018005,29,0x88b115613b8363051c0d3c14d433409db19f632d862812c3257e4af869b875717ae14e02fa1391320a6440c898d95321c6420c808571⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨559,0x6eac49610007c83c01aa09803481840ae04802080c0052005,73,0x13981f464b88a7b943b25d6580c77d971c25fc514cb63958a31c4624cc48188f306460f86ed0ff7325c314003b007800da0c101178ec423c636146c996ad2d6201acbbb977e2f905ac80bf81600a7017d09c8856f320464142b08ee717566448c87163c186c64207b70bad1eea2eb82a117aa0eae2f5c42099010ae21674bb519273220644c6ca8eb8⟩,
⟨666,0x353624b08804001e20e806c03541920ba04381840ae0300148080022005,10,0x1b495ff196c033014d11e3272236546c996b1⟩,
⟨3152,0x8003fc1fa0f907883a01c80d50680324160087,19,0x56f8b08172e2208549cc4798d42df85bf8a9018ed2d8e5664ac798e12a525ac4b59163c⟩,
⟨559,0x375624b08003e41aa09803481840ae04802080c0052005,48,0x312650f88b717102c063140a29958f31c254a4960842a085a0a681178eb823c64e446c996b12eba5ac80bf856f320464142b0990e2c7830d8c840f6e175a3dd45d705422f541d5c5eb8841320215c42ce976a324e6440c898d95⟩,
⟨4006,0x69bb3a22670a0030008203a01800a404e020,8,0x11561b1844587b60f4455544ed8841⟩,
⟨4762,0x19d109404001fe0f907803541a00c9044021c0e006802b80c0052024,26,0x3b68e9313aa5c70aac16c72b146388c499890311e3768b2a8ec41b0a5ab4b588ee73220644c6ca963c322a6448c871908⟩,
⟨137,0x6eac49610007c835415009802b8120052005,54,0xc49943e28a645b8b88158b2c06638462815292c9c4a689618fa600ec0c103b582a9045e3dd47b7163c175c2eb45d58c360a84642049899010ac214e02b8859d0eae02240b005f427226408c829910322636546c996b12ed45e44bd5192717ae210403f16b2⟩,
⟨137,0x375624b08003e41aa0a804c015c090029,31,0x64044ea98ff2ae0590cb2918fe045c30d84a705611f0c006800800000038006404483390be8478c9c8991032263654b5696b12ed45e44c93807e⟩,
⟨559,0x11808003801b005702080a4032005,2,0x9d059d⟩,
⟨4762,0x6f5f64624b06c035419209803c81c40ae04101800a4030005,47,0xbe88b58ff73128580c7da8e6d1cfe1d9c746054217202ee06c80d932d5a5ea8c07817f2ed414e02fa05611da83c50b58842d085403608f193910ade6408c8282a90ed621b877399010ae26440c898d951b0a2104bc88160⟩,
⟨4762,0x375624b07c03601aa0c904c01800ae04101800a4030005,52,0x1eea2f00a95054231ac1d9cc498fb51f7e4b048388f001d764a687b70a65085410b443700d81c8237dc6dc11e3272235dc6c996ad00d65ea8c07884102fe5da8c93856f320464142b08ed41dce6440c898d951e285ac46c29912321c6420c808571⟩,
⟨6447,0x4001fe0f1074039c1b00d006482c0110087,6,0xc6b18932a4e45c4b8c9108⟩,
⟨559,0x375624b080035415009802b8120052005,59,0x6358c49952622dc5c40b019707325e4b04215042d053459447ba8f6e1d7c3c405d70bad17562eb02a1075725346454c890c36321c3b9cc840931320215842b785380ae208bc0bf85f423c64e446c29902320a6440c898d951b265ac4bae976a2f54649c5eb884100fc3634044806b⟩,
⟨137,0x1bab12584001aa0a804c015c090029,21,0xdf70b8e64482ce8312321c1584008001c003208bc04483390be86440c898d9500d65da8c93807e⟩,
⟨559,0x8c03e41c00d5060015c0900410148064014005,9,0x163c186c15f02cc057f00fa1674c898d95⟩,
⟨302,0x375624b07c835415009802b8120052005,41,0xd9010e064b87800e41200804b8c8907210e561d9c61b190e0a843b9cc8409313202158429c0571045e05fc9c883390be83614c829910322636546c9806b2ed45ea8c938bd7108201f87bd8089⟩,
⟨383,0x49614008c02a013008002b8104052004,14,0x27106c7061825382b0801000320ce42fa1910322636545eb8841⟩,
⟨559,0x11807003600ae0410148064014005,4,0xafe15f003e859d⟩,
⟨137,0xdd5892c1aa0a804c015c090029,28,0x25341c8461b0542321024c4c8085380ae208bc6c6812e02fe3dec0449391067217d0c82991032263654035976a2f54649c420807e⟩,
⟨302,0x375624b07c835415009802b80a4032005,65,0x18e031a8565ca93157a2e6459d87ba8e7f160a06e031005cb02700b4038609310e1a3c0042781701bd83904c890ed42ab014bc2968530321c3b9c4ea8591020605000be01350b1816f02ce99053220644c6ca8d931e285ac46c2806b2ed45eecc118bd7108231fc17083390be83d30b59017e2f22649c044807e⟩,
⟨312,0xdebe7472ec266125838013009003d01600ae04902080c0040005,5,0xcfe01a032582168b77⟩,
⟨383,0x36a1b2108003fc1fa0f907883a01b00d506802c00cc064,15,0x634ca1d95262c205c40a8a0e7528a65664a90158f2d646384a9496b1⟩,
⟨302,0x1bab12583e41aa0a804c015c052005,78,0x42c8ef2115656f03d015992af2565cb8e0e752a30583cb55017f31da6384a94929202702abc7ba8f6e175c2eb47d305420da431343ab88501c826454c099786322439a8427084c1d703b50c87029b055005c02ac0ee7321024c4c80856f0a7015c40970160272235dcc8119053220644c6ca8d931e285ac46c2806b2f225ea8bdd992717ae210403f02e101120ce42fa16b2⟩,
⟨312,0x92c23009802b8124082004,7,0x16342b0801000326440c898d95⟩,
⟨137,0x6eac4960d505402600ae029,20,0xab031f8c808571045e3634097013801120ce42fa191032263654035976a2f22649c5eb807e⟩,
⟨302,0x92c2000fd07c83701aa0cd06482a013e091044015c06c028,41,0x12e12cf4633897e954a2af44418884124c139027184db820221bc203090e93a022303ef0c3c983e03424e446c996b12b62204800e80192d6458f084510250fe855603e9191032263654aff92be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨302,0x6eac4960f906a82a0130057,81,0xfa72cf4623c92498ce040637684e4165521bc3b104628b1812d01ae837386c72e8e5cc47bd812e257c57fc6f08cb62ab04094845030e0298199018787d20d1818e02e306e5029c16dcb1e16b2067217d06c28d932d6201acbbb97aa10261fc455a8ad7003a1ba88f19391060801442d815b117ae00643fa19153224643861b058d0ae2640439c881232205da8c93807e10280224c898d95⟩,
⟨312,0x1b21d79e74049614008003e01e40e006d03601a00cd064831010e06a030815c082038018008003a017,14,0xb2883691e202e885d586620a3a478c9c88d851aee364cc8095b1⟩,
⟨368,0xd6385e01fa0f807803801b80d806a834019a0c904401d80e006a02d0160082038,15,0x45dcb3b8e7e1d703a306cc8a8c1d882e8875f16ad2d626450c8a96b3⟩,
⟨312,0x6b1f3a024b0bc05002000fd07c03801b80d806a834019a0c9054022010e06a03081600ae04101c008003a017,27,0x14ac5d60dbe1e203aecb288eb806d205c04b4013823c64e446c28d773220644c6ca8d932d5a5ac45eb95b13228645429815ff⟩,
⟨126,0x375624b06a82a0130057,79,0x5c7c0fb924c2e6659e083890de02e0231458c09680d741b9c3638f7b02704af8aff8de1196c14c0812908a061c0530332030f094e1f4834606380b8c1b940a705b71b1a04b861b03040dd403f82c69912003a01442d80ab50ae2643800c87392b622b5cc8088140fe2204c3fa081201122f5c03f180f2f545ddcbb51927067217d08f193911aee6440c898d951b265ab4b58806b⟩,
⟨137,0xdbe6c8758c24b07c83541920c105802a01300400148084032005,38,0x7b681592f1a5e4448602bd12d432e0af915f31ef6220877f92be1a6e2cf46c015740ec41d9c9c896ad02c0166c16f83390be85ac8c8e963c15ae56c4c8416551da63ba4c871912⟩,
⟨302,0xdbe6c8758c24b09404402000f907a03c81b00c906082c01500400148080032005,34,0x24b8cb819fa4734b428e932a4e220869b812b31aa0350229048d31c26378216958f1b1e478c9c8859b31fe640455a15b115ae6420b2a8ed31dd26438c89159a⟩,
⟨137,0x12583e41aa0a804c01800ae04802000a4032005,32,0x10021f04b50ded025c5d68bc7176700fa022470b0ed32b6258f0774990818706438c890e411c8a0ce42fa0d9300d66480789807e1b0a5ac47a616b2⟩,
⟨302,0x6ea74dd9d1133092c1fc0fc068832412207103400a4032005,12,0x1005e444160f610c403d4c96103390be84af8b3d92bf⟩,
⟨302,0x1b7c12583e41aa098030815c0900400148084032005,45,0x176b0aea5d904f6812c13b604b84410eff2be457bcaf98f7b325c645421a900432243e1c7698c36321c63f877399080eae1d643ab05970ea01d903b385f423c64e446c28d77320a6440c898d951b2601ac2cd85c6⟩,
⟨312,0xdeb6ea75919fece887f02c010007a03c41c00d106483040c205e02c008001a005,13,0x8a129f457a40500de11eda32d837e86ff2c6434dcc871908⟩,
⟨312,0x1baace8892c2000f907003601aa0c9030815c0800300148080032005,84,0x764144c1ef0b180d1423145b413f22a22570ca9391cd2a2e04e0c850ab515ac63fc682842d19f6008c161151a17ea3a3c4408e931cd40a6c040012b320a05802cd82df01fc1718bb517652ef05d90bc7175a2ece5f9cbb3007d067217d0c838ed31dce3c4cc8a8f151b0a3e188f198de167a2d38c4201a12d62364cb569391319063acc6f98d531c2563cb2a1912321c6420b59159a16e26440c898d95⟩,
⟨368,0xdeb6a6c49616008003e41e20e807003601aa0d1064830415006102c015c080020,39,0x4b7097d954627244744a2493f216d857a8af495c41bc23db437e86ff1a0a33ecb1a0d3723c63654b568f1532243614c278b4e31080684b5893911b266390c6f18eb31be563cb59159a⟩,
⟨312,0x19d112584001f20d505402600ae04802000a4032005,79,0xec8356851307c02c607ba0403082c2da0a90009e01320e84ae18cb62e0a008caff960317f44410a8b81701df820c809c189231902cf421a98e131be2d38ac78f863108595078a991503423638c89159a186c64385b8990823c64e44c829910322636546c996ad00d664800b002df01fc5ac82e3176a2eca5de0bb217952ece5f9cbb3007d025c0224789807e1b0a5ac419c85f4⟩,
⟨559,0x67404960e004801c40c20570148080032005,34,0x37e864407b4393031c091d012e02980648256087c12702360d771aae166c16f85c62ec85f70bb2978e2ffe5d68bb397e72ecc01f419c85f415ae10b4c7f9901⟩,
⟨706,0x6eab5379d012584001f20e006c03541920c105401840ae0400148080032005,40,0x13232d801195ff17f444100b80efc045e6248c70842d2b1e363cacd0d851b2a364cb58816005be03f8b5905c62ed45d94bf3976600fa0ce42fa0f8731fc63fcc8091e327226454b2a1912⟩,
⟨138,0x1b7cda76c874dd9fc09403c01800a80148064014005,3,0x2284410eff⟩,
⟨1746,0x8003e41e80f1074039c1b00d606482c0122087,12,0x2a4e5ad0c6b18e231b0624cc4791352a40442080212c1⟩,
⟨706,0x1a6d12584001f20d505402600ae04802000a4032005,57,0x1513238c5ad0a73152731ac6388c6c18913126623c88216032e0a1b48960808a1da664247740b3b16e40b08b2a19151b1c644861b190e1b286440c898d951b265ab403599202d645e38bb3807d025c0224789807e1b0a5ac419c85f42b623e1cc7f18ff320204e08f19391⟩,
⟨2137,0x1baad36674049610007c83801aa0c905401840ae0400148080032005,56,0x764144c3d50d780c700e3c04c0f74007a008ca900bf51d2639a869b829b010004acb2a8efc08a41234253022f085a49f46c7963c1b2605802cd82df01fc5ac8bb517652f0a5de0bb2178e2eb45d9c03e83390be863fcc808aad15682b5cad88ed31dd23c4c6c296b1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3472,0x1b7cd90e9b049612807802a0052019,10,0x15e896a11043bfc2cd82df067217d07698ee9⟩,
⟨4762,0x6d3b537a6cce8092c2000f907a03c41b40d805401840ae0400148080032005,33,0x168519f63a4ca93849a1a6e04acc6a8452091a6384216958f167a4e446ca8d932f1c5d68bb3807d067217d0c7f9901156856685568ad72b625c88c8a9912⟩,
⟨6449,0x69b33a024b05401840ae0290100064022005,35,0xec835605130f5418e01c78098007a008c5fa8e6a053602000958452091a36140b0059b05be03f8bb297852ef05d90bc7175a2ece01f419c85f41dd22ad056b95b1⟩,
⟨6450,0x11287f02000fd07c83d01e20e806e03041740b00540280128040,11,0x550496c955e30fe51105ad14fa2bd22d80ae2159a⟩,
⟨6451,0x6a6c2c00f1070034412207d03081600ae020,6,0x6828cfb0dfe4b2469b8d95⟩,
⟨312,0x12584001f20d505402600ae04802000a4032005,67,0x32f47298d7819f63dd0a87951329a632d8a7b16762e0a5c68a93152732663db4c990f4031de635c5ab8b43253e10b4c9896aa26024a68b910d901e2a6454c890c3810b256687698aad1dd20b08c7f95b115ae640409c0d951b265ab40358f4c2d641718bb5178e2ece5f9cbb3007d025c0224789807e1b0a5ac419c85f4⟩,
⟨706,0x37adbaadbe674449617e0b004a02020f907001840ae0400148090040019,34,0x69487be0dfe188030f0d7810583db47ba029e057a3c54c8a88811dfc6448af915ef2be63b4cc870b711dce64206c29910322636542cd82df067217d02e30f7b⟩,
⟨2137,0x1bd6dd4e74049616008083e41d00e006a832418209103081600ae020,11,0x1bfc69b8d782ae83db47ba129f2be457cc6c9963c⟩,
⟨138,0x1baad63892c2020f907803801aa0c905401840ae0400148080032005,30,0x450ed332123ba05b90859045e3bf8c8819131b2a171816117e72ecc5e38bb3981d2ec85da803e83390be8058078996b1322a3c546c29654⟩,
⟨138,0xd36892c1f20d505402600ae04802000a4032005,52,0x219232d832706f80cba35e09608f741eda2cecb9917312bde0228b2a0f152c78644861b190e3220644c6ca96b20b8c3dec7c398fe31fe640416101382fce5d98bc71767303a5d90bb5007d067217d0097008902c03c4c6c296b100fc01ac8f19391⟩,
⟨2137,0x6b182c00e0068832412208003081600ae020,5,0xd0519fa1c0095f8d37⟩,
⟨137,0x92c1f20d505402600ae04802000a4032005,47,0x59487de157410b210a8b1e0c383224645494f8d90085a57bcc988aad01143e1cc7f18ff2b622b5cc8082c21ef604e0bf3978e303a5d98bb397642ed401f409705c601120ce42fa11e32722364c0358f1300fc3614b588160⟩,
⟨138,0x36f9b21d36092c2000f90780368150098043815c0920400148084032005,53,0xf74026e27286a8100b097e3ec80dc060216ac34dc01785330c7025ec4ed0063074801f002301332f725da0bc7178f2f165e4477f8d902722355c0b0059b05be0ce42fa00fe1e9816f0c8e88561da63ba43b1187616ae1d9c6c9959a155a2b5cad89908⟩,
⟨302,0xda76c8758c1f008003c41d00b0048812408a005,7,0x54989639676197039f80db01b8⟩,
⟨312,0x6d3b643a6c12582600d0058014806401a005,13,0x88c074201fc15e978e2ece0e902cd82df067217d056b9908⟩,
⟨138,0x1b7cd90e9b049610007c83c01b40a804c021c0ae04902000a4032005,7,0x5da003e978f0114364019c85f4⟩,
⟨706,0x369db21d63092c2000f107402e01600910248114080005,9,0x18d7025c2d0c5568ad72b626420c871912⟩,
⟨138,0x12584001f20d505402600c005702000a4032005,44,0x2565e382469767085a02303b102c22e4402286f501b8005e04e0acd0856155a63fc76995b115ae64047749908321c64486fd8e411c8a364cb56806b32403c4c03f0d852d6205802cd82df067217d02de0089⟩,
⟨630,0x1baad63892c2000f906a82600d006102b81400920400148084032005,56,0x1ee8272858081f60f7e1868310029e0aea5e40bb5981d2f0a14bc298053313aa5ee8bda987600f804cc0318b5700c83b4c2d082761dce1d5c3ab05970ea01d9cc829910322636546c9806b1e265ac46df19201aee5ab400e81600b360b7c19c85f40b78645478a8d85⟩,
⟨559,0x1ac712584001f20f006a82a013005702000a4032005,49,0x9582af457107ba0f6d253e55547268e4c045e01884b40d1b1dce3b60bdc17ff01000190bb3812304e401f413b0c421d6c3bfc6bb991032263654b56806b32403c4c03f16b10b360b7c19c85f401fc31fc2de00890114645478a8d85⟩,
⟨630,0xdd56a6c49610007c83c41aa098030815c0920400148084032005,35,0x5c14b8d1676196c549ca930c3c1a6e635c13b17221e802d304298ed32b343b9c3ab87560b2e1d9c9c899053220644c6ca8d932d5a3c4c6c296b11e985ac8c8a9912⟩,
⟨691,0x1baad4de74449612808003e41e20d5030815c0920400148080032005,55,0x142c3560513056617d873c835a17ba06e07b6802f2a2a0e844550cb6082c34dc623807f057a5c8803200ef10a63b4c5b88ee71aee6440c898d951b263c4cb5881600b360b7c07f05bc322a3c54c890d851e1a5da8bb597642ee45d94bdc17952ece01f419c85f4⟩,
⟨706,0x6eab58e11903501840b005702480a4022005,4,0x1de214c6c28d77⟩,
⟨4762,0x1a9b0a703380dc06102b8140094049,5,0xbfb1a0a2ff467d8d95⟩,
⟨6452,0x19d012585802380e003e81840b00570280080022005,4,0xd5818e037f80bd⟩,
⟨6453,0x1baad6383e41e20e9,3,0x5c14b871717⟩,
⟨706,0x6eab5379d012584642000f107403801aa0c103081600ae0490148080022005,24,0x2cce545494d00eb1eda322876b0ed532680b082490d951b263c54c890d852ed45f24bb217722f865d94bf39766⟩,
⟨706,0x1baad4de74049611908003e41e20e006a830415006102c015c0920400148080010005,44,0x396214c6658c47187832d8b3b17051eda5c68c9915272a4c5aa89808b571e8063bcc6b8b3d25244a7c5a1842d058456689c88d951b265ab47a616b21e2a3614bb517c32eca5ee0bb395b131fe6404c9a9912⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨559,0xd4d892c2000f906a82a013005702000a4032005,84,0x1ee23dd06a70c442a0e130c4ec89db31c8493002c18d231ae399ca9381b82a1e00bc67d9027114a0e8461f07bf11901058032029e00fe0af44298ed3252412947740b3b16e40b08c9a8f8731fc63fcad88ad732020accbca97b82ece5d94bb2176a04e401f413b0f0d045e3c54c8a991223c64e446bb8d573220644c6ca8d932d5a01ac789807e1b0a5ac40b0059b05be0ce42fa00fe1e9816f0044808a⟩,
⟨138,0x92c2000f906a82a013005702000a4032005,64,0x2b4626987b98fb21a9c2d5862204c313b4276c02c0e67037000bc45283a130ec34dc464088c16ae63a4032007f01004a7c5a1978e109c566821697672eca5d9055a0aad31fe64c409885972b622b5cc808fa21dd26420c87022f01144e446c28d771aae364cb5681600b360b7c19c85f401fc3d302de0089⟩,
⟨311,0x375424b08083e41e40e005401800ae04902000a4032005,30,0x9b97b92ed03db47ba178f2f2236406f695f22bde57cc42b0aad1da656c456b8ee932106438c89191d1c823914c900f131b0a166c7a605bc⟩,
⟨559,0xdbe6b1c4960fe07e02a010007103401840ae0490148084032005,29,0x5750c3c5dacc0e852f0a603db47ba17b500f835fc03180641da63b9c2cb8d773220644c6ca859b05be0ce42fa05bc322a3c546c28c42⟩,
⟨630,0x23208003881a00b00570280124010005,6,0x68d97ff00c85d9c6c28d77⟩,
⟨559,0x6eab6f9ac712584041f20f005402600c205702480a4032005,19,0x8bcaf915f30eae01f413b0c421d6c3bfcc8819131b2a0b7c19c85f418fe16f07bd9915⟩,
⟨691,0x6b1c4960f906a82a013005702000a4032005,58,0x1d9069f0a46276c0f005f6188619746bc0c3e2fce5dacba897781eda3dd014f007f00c8214cbb317642ed409c82528ee802622b5c3ab8b3b16e42dc4b9917312bde08bc78a8d773220644c6ca96ad1e26361400e81600b360b7c19c85f401fc16f009b808a011201f803596b1⟩,
⟨137,0x4960f906a82a013005702000a4032005,50,0x28787be0a462f746218d78005e3db47ba03a132482230765829e00fe020004400642f1c2138af915ef2be65da4bb397652ed42ab409895b115ae3ba4c84190e32240acc09b808a0b7802246c28d772d6201ac03f01600b360b7c19c85f4⟩,
⟨138,0x6c874d824b08003c01aa0c9054026010e05702000a4032005,48,0x1ee84b0c7828fb21b322d58215053013b4276c3b1076701cc01f0096007d30185da053b178e2f1e5e4443a0d901dfe0ce42fa11e32722364cb568f141e263614b58859b323a171c7a2007e01123ba4c7f9901155a2b5cad89908⟩,
⟨311,0x19d012583c41b00d506482c0130021,3,0x36003b10767⟩,
⟨691,0x12584001aa0a804c01800ae04802000a4032005,33,0xd80253e10b403d178e2ece01f409b808a155a63fcad88ad73202642061c190e32243d106fd8e411c8a0ce42fa0d9332403c4c03f0d852d623634044806b⟩,
⟨706,0x6a6c49610007c03c01aa0a804c01840ae0480148084032005,68,0x1906320468e03c10a5a07d80ef007c02580a7803f8d1a2ed05fa4bff978e2f785d44be497851a0a3408c06980c301264c053e10041f2e3b4c61b05a11dce64203ab85970b0010f03a80767320a6440c898d951b263c4c6c296b11b7c64806bb96ad003a05802cd82df067217d06c6806b0b8c21e47258efe1e886454c89007e⟩,
⟨706,0x353624b08003e01e00d505402600c205702400a4032005,34,0xfa8ed3145029f0c069785053c5da0bb2027200fa0b0872588791e883bf8c8a99121aee5ab403599201e2601f86c296b1003a05802cd82df067217d007f05c6⟩,
⟨3203,0x6eab6f80f807801a80d2029,5,0xf4610fc3b2c764086b⟩,
⟨138,0x12584001e00d505402600ae04802000a4032005,71,0x4b989ed12fb223c62105af150c2d663dd05fd0f6d1ca20094c920a71204e0e8445c0ecb1d90176c464088c106824c803f808019064a7cc06978e085410b4bb417672ed42ad055698ff094c04c4ad88ad7320202287d10ee9321030e0c8702c223c64e446bb8d932d5a3c4c03f0d852d6205802cd82df067217d007f0d8d011201ac2e302b3⟩,
⟨706,0x4960f106c0354192098030815c042019,21,0xfb520e23e1c21518fe25821d643ab059708781d403b391e327226414c8819131b2a364cb5696b1⟩,
⟨3455,0x6f5b755af4d63e74449617809404001f00f207883240c205702000a4048019,33,0xb692ac858e87ba0e511ca827544ed8a7c055e16844340ed316e23b9c6bb9910322636546c999200b360b7c19c85f40b8c3c3478a8f442ca23c4c6c29915⟩,
⟨6454,0x19d012583c41b00d50648304160091,2,0x6c0129f⟩,
⟨2234,0x1bd6dd56def58f9d012585f02f016009f04782380fc07c035413007a03601840b005702000e006202e0100044010005,24,0x76414c01e986381518348845d1934144e02f47968dd11eec3db472a00502d6201ac78a8d851e886454c808ad7⟩,
⟨664,0x6df35362110a705302000ff07e83d01e20cc06481ac0c2057028010004802000a0044010005,11,0xa605fd0de1004a072c04c8cb61b2a3c34bad1795⟩,
⟨6455,0x10007e83c41d00d506683241820b0,2,0xa8a9632⟩,
⟨664,0x1bd6dd56a6f3a024b10888302fc17c0bc053829813e08f04702000f807883601aa0c906082600c205802b81000700290100050010005,44,0x1bc435e06c30e511ee80a6024c0cb6326e5acc45d0e971db03b5474d832b08cc119414d042d326c0ce42fa0d951b26058078a8f442ca23c4c6c296b1322a6448bad17e715ae56c47c398fe31fe64048f19391⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨664,0x1a9b12584001aa0c905402600ae04802000a4032005,83,0x489c90c836922302fe88138127117007cc464032b053c01fc1579832307c21a0769900420e24b046c00ee816762dc814c0f8731fc63fcad88ad7320235fcc0697c3302e5dc8bcf97782f926074bc297662ed05d9cbb297642ed409c803e82c22ca2478c9c89910322636546c98f131b0a5ac46df19201aee5ab400e81600b360b7c19c85f401fc363403585c605663c340450f44322a644803f0089⟩,
⟨664,0xd4d892c2000d505402600ae04802000a4032005,57,0x12cf1ee826404ed8e511ca80abc53e129f0f7e2320c06842d053c01fcbb4176a32622ad0556811731fe04c42cb95b115ae640443b0fa21dd2642061c8c3605303d1078a991532244e446c28d771b28644c6ca8d932d5a648003f01600b360b7c19c85f401121718159808a⟩,
⟨138,0x92c2000d505402600ae04802000a4032005,19,0x64d82168aad31fe64c4ad88ad732020b08c840c38321c0a6004502b31b263634044806b⟩,
⟨664,0x12584001e00d505402600c005702000a4032005,44,0x108859bc3b10767197001f40db1768004604e0556805c2f1e5e3076995b115ae02207749908321c644877f991d1c823914c9001600b360b7c19c85f401fc363403585bc0de431fc04500891e2601f86c296b1⟩,
⟨691,0x1baad7a6b1c1f00f003401840ae0490148064014005,15,0x5ee0c0601bf0a5614b403e02761c9631087a20efe322a166c16f85bc⟩,
⟨664,0x92c2000f006a82a013005702000a4032005,50,0x65d09db1eda3dd000f19241ca0394444609321d96299c67f007f0100310861f0c3c301a5e3814497682ece5da80988ad71dd26420c87191205660a603790f131b0a5ac46df192000fc35dcb56859b05be0ce42fa00fe011231fc2de008a⟩,
⟨691,0x34d824b08c04001f00f107303941b40cd04c021c0ae04902000a4032005,36,0x2ddc5ae0a91100a134e6158c3b18dd31ae3ec8c3f8b5727e62d545ab1557258e1a304ed07620ece0118099807d272236506c9859b05be0ce42fa05bc155a2b5cad89908⟩,
⟨122,0x92c2000d505402600c005702000a4032005,58,0x4c8129f0f7e232021682b1053c01fc03d0d372f1c0a24bb382b31d4432e073f0dea036c06e0017813815682ab4c7f8ed32b622b5cc808ee93210643842a99121e8837ec7208e45272235dc6ca0d932d5a01acc900f1300fc3614b5881600b360b7c19c85f4011216f00450298⟩,
⟨691,0x369db22d6388340f206803081600ae04901c0084010005,7,0x1cfc0318a7c2f6e602c6bb9915⟩,
⟨691,0x1baad4de74449610007c03c41aa098030815c0920400148084032005,47,0x32d862395e12f720170bc78177082c234c45505752eda5e5015998ef16981d5821e0767272264146c9859b05be0ce42fa05bc1e1a3c542d08dbe324035dcb5688551e886454c890b711da63b9cc8819131b2a3c4c6c296b1⟩,
⟨691,0xdd56a6f3a224b08003e01e20d504c01840ae04902000a4032005,41,0xf741974276c7288e5419fc0abc53e0c3e1878603403217682ed409c803e82b31da63b9c6bb991032263654b56806b32403c4cb5881600b360b7c19c85f401fc16f078a8d8510aa3d10c8a9912⟩,
⟨1441,0x36f9b22d6384a02320e003e01e40d406102c015c09203a01c00a4010005,22,0x64b0aaf19fc276c7288c3e055e29f00320ed31b0a35dc0b0191530205d90c069768188e5ee0bb38855⟩,
⟨691,0x6eab53624b08003e01e20d504c01840ae04902000a4032005,64,0x16d05590aab98841ee85554c778e5101e45784ae20a28082c2dc80fa8ee91db022d477405a11eda32d82ed8c47301a5e54bdc1785053c01fc04017682ece5d90bb501170262165c56b9901056621547a20f15322a6448c8819131b2a364c03599201e263614b58801d02c0166c16f83390be831fc2de0f0d⟩,
⟨122,0x49610006a82a013005702000a4032005,49,0x990003c1efc464088c1a6e0a7803f8064253e5e38433842d2ece5d94c988ab4155a63fc09885972b622b5cc808fa21dd26420c8702b300f43c3414c05bc18fe02289c88d851aee36506c996ad00fc05802cd82df067217d007f0089⟩,
⟨138,0x36fdb7cd90e9b0496101078030415007902b80a4032005,15,0x3dd06b995f4301829d8bc701301b2021d077f859b1ef664742e38ee9⟩,
⟨664,0x92c1aa0a804c01800ae04802000a4032005,32,0xa004dcaf895f001142ab4ad88ad73202642061c190e32243d10c8e8e411c8a364c78a19201e2601f86c296b10b360b7c19c85f41b1a0224035807a⟩,
⟨691,0x6eab58f9d108083e01e40e003881840ae040014806c032005,45,0x15f41eda3dd07968afa097a14bc30d09891570076c03e012c010601fcbb4178e301a6030c050a911da23b4c5b88ee71aee6440c898d9532403c4c00e81600b360b7c19c80fe1e2a361409808791e8864542e30f7b⟩,
⟨691,0x3755ac712584041f00f207001c40c205702000a4032005,31,0x7d41958a2c10386034bc2829e00fe0200bb317682ec8045c098859715ae640415988791aee648000e81600b360b7c19c85f41ef617187a21915⟩,
⟨133,0xdd56b1f3a224b08083e01b00d504c01840ae04802000a4032005,30,0x428f2d00fa3db409802c22be021a07688ed3186c2dc47739908067217d0c8819131b2a3c4c7bd85c61e2a3d1077e02b300d65ac4c8a8d85⟩,
⟨1441,0xdd56df358e17804001e40e006a0308168070029,4,0x152221a07699920⟩,
⟨133,0x6eab58e24b08083e01b00d504c01840ae04802000a4032005,28,0xb402dc876c0ed61dd01684c06981d2ed05d90bb50131010a0acc7a20f15322a35dcc8819131b2a01ac7898d852d62166c7bd85c6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨133,0x4960d505402600ae04802000a4032005,44,0x1d9029c441a09320100320cc9b180d2f1c10b4bb4176732622ad055698ff0262165cad88ad732023ba4c840c38321c644804285c605300ce42fa0d771b265ab4789807e1b0a5ac42cd8d8d011201ac7bd807a⟩,
⟨138,0x4960d505402600c005702000a4032005,49,0x8a509862230c050f2d00fe04ac2cf82b11eda01706f515f00056022809c0aad1da23b4cad88ad71dd26420098190e10aa64487a2191d1c82391478a006b32403c4c03f0d852d6205802cd82df067217d007f00891ef601e82de0085⟩,
⟨312,0x6f5b755b7cd63e74420207903801840ae040014806c032005,28,0xfa15d430f0d781b0c5da0bb5981d1ee83db4c0698092be257c02d08b711dce0ce46bb9910322636542cd8f7b1e2a3bf0c8a8d85⟩,
⟨312,0x3755ac712584041f00f207001840ae04902000a4032005,29,0x1f31450313cc069785053c01fcbb41764022e04c42cb9901027004c042a8f44056664547898d85003a05802cd82df067217d07bd85bc⟩,
⟨30,0x24b06a82a013005702000a4032005,58,0x7a48f61189e325862201f313b60078af895f019fc22305338c3e188e0a7803f808800c86034bdc178e109c5e14bb417672eca5d90bb50aad026256c456b8ee932106438c890138011416f063f80851ef601e804480fe05be166c19c85f41aee01ac789807e1b0a5ac400e8160⟩,
⟨122,0x6eab69da6e12583c013009003080e00600290100060022005,25,0xc4111614d404c009704ac5d6cbc782a90938220477f01600a7017d09c8856f32246438c8419010ae201d8c811905⟩,
⟨122,0x375424b08003e41aa0c904c015c08003801800a4030005,76,0x23a259904ea89db076a57fc58c12e516d00f3c9cc12fb27a014d42a08cfb2cf600f4a8d0bf52e0a0aa4747978d2ef00a94bac97582eae0a6803d05f423c605802b08ed31dce3c4c6c28e4100d664803b383fd086a364cc4201a12d6201d859e96ad272215b4c81190531be6388c7218de31aa6384ac7965432246438c8416b22c7856685b899010ae26440c898d95⟩,
⟨133,0xdeb6ea438010006082e016e0b004081c40c2040,7,0x2da0ab215c41ee83db47268e4c⟩,
⟨136,0x1a6ece8e5d822009002800e80600270100044010005,5,0x88b07bc02600528256⟩,
⟨137,0xd3767472ec09004001c40d005001d00d80600270100044010005,8,0x123207d8c0017852eb65d5c044001d⟩,
⟨138,0x6f5b755ba9da769bb3a39760e004001e00b805802400c204001d00d80600290100044010005,22,0x44583e20130246405282562ffc5d6cbc6978f05380224042849c11023bf80b00b7132246438c8409d5⟩,
⟨312,0x4962050e004702000b805b828413005c02b810007802e00c0050022005,26,0x9cb854116d00d60a830098118a0ca419c99021b262ad42b685380be84e44c8299071dce2dc4c8085713220644c6ca8767⟩,
⟨312,0x92c40a1c008e04001700b7050826010206102c815c08003c00c0050022005,25,0x3b2079a1a2858c13f216d0226c45201381b4614b86ba0d930a7017d09c8990516e264042b89910322636543b39778⟩,
⟨664,0x6b2353620d06a832418a02400a0044010005,5,0x99196c0090aff8bfa⟩,
⟨122,0x92c2000f906a832415009802b8100052005,75,0x4be02a092e50cd0378438101381ae832d80b816321a6e441014c17e82ee45d68bac97582eae0a6804509d510722a58270807a31246388c70807604b462102a703fd0ece563c59e81a1086a5950b1e0d932d5a058029c05f4272215bcc8105610ada64147698ee71e265ac478a8d851c826448c87190800d6648003f16b22b342dc4c808571003c6440c898d95⟩,
⟨138,0xda767440e2068030815c09203a01c00a4010005,15,0x5e40bdd02a900c620b06211910322636540b0191532246438c840c4d⟩,
⟨312,0x6d3b5361f008003f01e20e805802bc12206c03401980b00570248090010005,11,0x172ca93877d0370544473c8e93322a3c54c890d85⟩,
⟨312,0xda7674449623010e84a02000fc07c83dc1e20d506082e812208703401600ae04901d00e0052005,41,0x16642cf64738a8792ce20c4568ca83157a13aa276c02c0138114e231444587ab0f7e0a7815491e32722364cb5696b102c02ad4c8819131b2a641c17083390be85c88c8a9912321c6420c6b98e9⟩,
⟨312,0x12584a02000f906a82a013005702000e0052005,57,0x193202705aa89808f4031de61fc59e8b57169816c82a2054e0552364cb5681600ac215b4c8499071e985ac8acd0b71189a5c8877f008a10a60b8419c8c3600f4390403599200a7017d09c89905322a6448c8719081da63b9cc808571003c6440c898d951e2601f86c296b1⟩,
⟨312,0x92c2000f906a82a013005702000e0052005,56,0x239c61fc5a605b20ad010b42490d37196c018c62397b92f1e04e0b910efe0114478c6c996ad0a704e442b799020ada6414c8499071da63c4c6c296b1322a56685b882e1067217d04298ee73220313461b007a322636547209912321c6420c808571003c01acc90007e⟩,
⟨602,0x1b4ece884001f20d505b82c00e2068030815c09204001d00a4010005,36,0x2d5457a4af398eb31c055e8c4018811ee83db40428e4d1ddc3bc848c891730005ee4bdd817600c620b062119151e2a6448c8719081b0a5ac8acd0b713220644c6ca8c4d⟩,
⟨664,0x67444cc24b08003e41e20d505d02dc15009804381a00ae0490200084010005,65,0xccb071006d8be197bc1eda0eb065b0ef22f6c5ed4bdd901f239c549803192ce1888568cc99157a307a5aa89808f4031de63a4c6b988330fe2cf45ab8b4c0e301d403b391e3272235dcc828d932d5a3c547a616b22b342dc46268e4100d66480b91191532246438c840ed31dce6440c898d951e2601f86c296b1⟩,
⟨136,0x1b4e12584a013009003401840ae0490148080030005,26,0xbdb975900c60220249016b085a151029c13910ade6408c82991032263654c8a9912321c6420c80857105c20ce42fa0c4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨691,0x26612584001f20f106a82dc15009804881a00ae0490200060010005,70,0x6658388036c5f0cbde0f6d075832d877917b62f6a5eec80f91ce2a4c018c9670c442b4655e8c1e99321e8063bcc7498d7310661fcb55130116ae2d302d90b3d0ad0478c9c88d771b265ab42b0856d320a6424c838f151e985ac8acd0b71189a390403599202e446454c89190e32103b4c77399010ae26440c898d951e2601f86c296b1⟩,
⟨122,0x49610007c835415009802b8100052005,48,0x2f72018cbc78492011010b415982981dfc09684ea89db107204e0626885305c230d803d03391b2614e02fa13910ade64082b0856d320a3b4c7739910322636547898d852d6264547209912321c6420c808571003c01acc90007e⟩,
⟨136,0x92c1f00f006a830415009802b80a4030005,56,0x116439e44458d0b11b2246448c0d02326015a061b0304085a05dc15480de2ffe5e38c060a7c1058392c77f0d9302c014e02fa13910ade6408c8285611c8236346d099201aee01ac42108761e886454c89190e32103b4c789807e1b0a5ac477399010ae26440c898d95⟩,
⟨312,0x24b08003c41d00d806a832413009003401840ae0380148060010005,20,0x2eb65e3c14d02a9085a1d402a201600ade64082b0856d320a6440c898d95321c6420c808571⟩,
⟨602,0x4960f106c03541920c104c02440ae018,17,0xfb5258241c480205682722364cb5696b10ac215b4c82991032263654c808571⟩,
⟨312,0xdbe092c2000f106c03541920c104c01a00c205701c00a4030005,15,0x4e003b025a2ca26408c82991032263654c8a9912321c6420c808571⟩,
⟨664,0x1b4e125826012006803081600ae04901c00a4030005,23,0x5ee4031978f09240aa4216854402c015bcc8119053220644c6ca991532246438c8419010ae20b8419c85f4⟩,
⟨691,0x6d3b6459d10a484a02000f105802bc14009b048821c0f206803081600ae04001d00a4048008,24,0x310441b455495571ee8275472882af15226034bdc97bb1aee2dc4c8819131b2a645478a9912321c64206c28842⟩,
⟨691,0x6d3b64424b09404001f00f106d02600f206803081600ae04902000a4030005,38,0x73c80581d184f384218cb60b96311c15988c50f560a781548d9302c0158455a856d0a704e44c83991532246438c8402e1067217d02b4029810842dc4c808571320a6440c898d95⟩,
⟨92,0x24b080035415009802b8100052005,60,0x25c64bf8b058b5f31d839f8af0966f1d1832d802d8c472b885accc0617b900b85e38bc7978b056615a014c02e1186c04e00440876108436847a20d8d00f40ce42fa0d772d5a15b4c828b711da63b9cc8819131b2a3c4cb5899151e2a36147209912321c6420c808571003c01acc90007e⟩,
⟨122,0x92c1f20d50648304130071030815c0a2018,19,0x64b82b4042a085a127069b91e32722364c2b799020ac215b4c82991032263654c808571⟩,
⟨312,0x6ea769db2109483f81f808003881a00a0030,6,0x48d97fe1eda3dd0bc69791⟩,
⟨664,0x369c24b07f03f01f20d5064830413008003881a00c205701c00a4030005,44,0x70e332c66917c31eda5ff4c0109191a1a243067d8cb6257e4af8c97056800ec01e00368304055204e003d19021b2605802b0856d322a3c54c89190e3210361441605380be84e44c82991032263654c808571⟩,
⟨138,0x1b4e12583f81f80f906a830413008003881a00c205701c00a4030005,15,0x2281708c3605300ce429c05f427226414c8819131b2a6420c808571⟩,
⟨137,0x1a6ece8e5d849609804802000e20680308140074036018009c010005,4,0x11210b43a81905⟩,
⟨664,0x26612583f81f80f906a832418209804882000e206802b8140060018,30,0xc0109191ec234347a9890c19f659ec65b12c2257e4af8c9710040ad04e446c985610ada6414c8819131b2a3c54c89190e321064042b88d85⟩,
⟨122,0x1b4e12583f81f80f906a832418209804001c40d006102b80a4030005,28,0x538022403b0298027001e80b0056f3204645478a9912321c64206c2882c0a7017d09c899053220644c6ca99010ae2276c41c808a⟩,
⟨122,0x6ea849610107c835418209802b80a4030005,42,0xc00091b2f723db47ba006318e2310862682e1186c01e841608811dfc57c8af795f3067214e02fa1391320a3b4c77399103226365478996b1322a3c546c28e4132246438c8419010ae201acc900f7b⟩,
⟨137,0x34dc24b094026012006801c00a4030005,8,0x55201d82a21902320a0580c808571⟩,
⟨30,0x125835415009802b8100052005,61,0x8a702f4222c4ed87ab18860a78031817705c230d812d00891e5a5ee0bc70f6d1ee86030c078a7c2be257c043b08421b4202207a20d8d00f43dec02e0ed11c823c54c8a99121da664385b88ee73210640429c0571003c05809c883390be835dcc8299103226365403599201e2601f86c296b1⟩,
⟨92,0xdd56d3b58fa6ece8892c2500f001d00e0052008,5,0x2bd1058220477f1915⟩,
⟨122,0xdd5092c2900f9078835418206102b80a4032004,36,0x88208ec429842c186c006c0e095ef32006408c828d9300000ce42fa0eda3220644c6ca98df1f046448c87001c0b446404c7f98fe0034478c9c88dbe324035dcb568019⟩,
⟨30,0x92c1aa0a804c015c080029,59,0x10b000d846a1ef60af453e087f1e8801e802e180d2f705e382d117682ece6404c8a831215ac1d64c7f99120b8c166c7698b7231fc0850c870dfb0ac23b687d0801a0000007000c801e067217d08f1939132006408c829910322636546c9806b1e263614b588dbe324001f86bb96ad⟩,
⟨122,0x28012809304681800710308168082029010006c032005,14,0xf685f60db00a6c2bd061205682eac4170841003a058016f8339⟩,
⟨136,0x42820907003000d206102a01040760380120080036014,7,0x3a105c504c00c26262455c17a8⟩,
⟨138,0x37adba9133092c1f20f1074039c1b00c905802040c2041,6,0xa90163a1ee83db45d70bad⟩,
⟨136,0x1bd6dd56b1f3a224b10a08242500f907883801aa0a8034815c0820290120080028008,35,0xcc03d686f00db002287d30e9305360aa049880882c7830d842983390be8355c6c98bd710823c5472099202f506420b9119151da63b9cc8819131b2a3c4c6c296b1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨136,0x3755ac7ce8892c1f20e006a82a00ae0410148080032005,69,0xc50258230d8623839000463a3c7ba0f6d17ee2e285d70bad1ef61300309860613120cc040d883008d624c44a7007f01000220b9113911aae364c0b019151e2a5da8ba697652f705d9c77f007a2f505da0bb597852ec816702ec8dbe04e45ab442082df067203f8720992017ae35dc2fa19081da63b9cc8819131b2a3c4c6c296b1⟩,
⟨136,0x1baad63e7444960e006a82a00ae0410148080032005,24,0x14f821d85d60f4401103b4c7739910322636547898d852d622104c8a980d2ed016702ec8dbe1aee5ab47209920⟩,
⟨664,0x32ec24b0b0057028011a08804381c009003e01840b005702481040740380180080010005,13,0x6fd0d58191024905f60db410b402485f423c64e446bb8d57⟩,
⟨664,0x37adbaad63e7404961600ae0520280128093046822010e08003e41e20e807003540d605802b81240820300148080010005,57,0x167b1e9e4428b3c146720d8472cade18d22b32549cacb97192e385c14a8c18ed31c2583cb55152902fe4a4814c0f741eda2eb85d688e203ea1efc14d8d9332463c4cb588841003a0580c8a8f151b0a3904c900ad71f0e63f8c7f990123c64e44b590e871d363b60c870ee9⟩,
⟨691,0x6f5b755ba9da86b1c2000f907883a01aa0d0058024411408704081ac0c2041,33,0x167b22143d3c87f967820d8472cade18d431a45664a9395972e325c70b82951831da6384b0796aa2a5205fc7ba0f6d175c2eb4b5899152d643a1c74d8ed8⟩,
⟨1077,0x19d012585f02c014008d038010007d03d01b00c205a02c0124082020,11,0x33f83470c960bec276c6658671142a37442fa0ad7⟩,
⟨1348,0x41217e04001fc0e806b030815c08203a01c00c4048014,6,0x49b04c3160028046bc0ed6⟩,
⟨664,0xdd56b1c49610007c83801aa0a803581a40ae0410148080032005,95,0x59ec8850f4f21fe59e083611cb2b786350c6915992a4e565cb8c971c2e0a5460c7698e12c1e5aa8a94817f1ee815107b68d53086a0acc949092f0530355cc8819131b2a364cc918f132d620580c8a8f151b0a5da8c0e97512fb8605cbb297b82eb45f9cbb30efe15ae3e1cc7f18ff320202208f193911d705ac876a8ed8183e3a6c03d17a82ed05dacbc2976404e4210416f833901fc2f5c2fa0e871e985fbcbb3859c0bb236f86bb96ad1c826480c870ee9⟩,
⟨664,0x6eab58e24b07c83801aa0a803581a40ae0410148080032005,42,0x7b684352e623dec14c0c1f1db03b5474d8e871e2a3614bb518172eca5fbcbb397e72ecc3bf803d17a82ed05dacbc297640b3817646df02722d5a210416f833901fc3904c900bd71aee17d00440f4c⟩,
⟨1348,0x19d0125882440a140094044015009804802040d406102b81040700300138064010005,23,0xec8356051307bc17d81980ae800922b6819c85f41aee1c84c82991032263654bbc17512ed62b5cc7f9901⟩,
⟨1440,0x8003fc1fa0f907883a01c80d506482c0122087,2,0x62812c1⟩,
⟨1441,0x1a6c133882425006a03281040600290100064014005,6,0x198012904de276c16f80fe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfa168403e007b00f201e003b807600ea01d0039807200e201c0037806e00da01b0949006a0b9601a4034006700cc0194032006300c409d80308c4700c0017c02f005d00b6016802c805800ae015802a805400a601480288050009e0138026804c0096012802480480a88011c02300450088010c0210041 else 0x18002fc05f00bd017802ec05d00b9017002dc05b00b5183802d005980b2016202c00579931015c02b405600ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b010e0218042008301040204040007f)) else (if page<4 then 0x1fa03f007d80fa01f203e007b80f601ea03d007980f201e203c0077814501dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a464d006880d0019e033814d00cd0198032c06500c90190031c06300c50188030c06100c1 else (if page<5 then 0x27604e809c8136026a04d00998132026204c0117812f025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b811601100a6008a8114022604480888110021e0438086810c021601e80850109011204200838106020a041008181020202040007f80fe else 0x30206000bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e050c0a101410280061c09e813c))) else (if page<9 then (if page<7 then 0x384362c0e001bf037c06f40de01bb037406e409701b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40186030a06100c18182 else (if page<8 then 0x404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3 else 0x48609081208240047e08f811e823c047608e811c8238046e08d811a8234046608c81188230045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c08141020203)) else (if page<10 then 0x50a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12c825804ae095812a825404a609481288250049e0938126824c049609281248248048e09181228244 else (if page<11 then 0x58e0b1816282c40586017016082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05320a5c14b05c8052a0a50149829205220a40147828e051a0a30145828a05120a201438286 else 0x60e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8)))) else (if page<18 then (if page<15 then (if page<13 then 0x68e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308 else (if page<14 then 0x70e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4036706cc64a41b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348 else 0x78e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388)) else (if page<16 then 0x80e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8 else (if page<17 then 0x890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408 else 0x910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c2250449))) else (if page<21 then (if page<19 then 0x98e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125859704950928124c24904910920123c247048d0918122c2450489 else (if page<20 then 0xa0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8 else 0xa90151c2a305450a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a1614282848508)) else (if page<23 then (if page<22 then 0x1b1816142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab409682ac85580aae15582aa85540aa615482a885500b64153c2a7054d0a98152c2a50549 else 0xb8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da8c1b0b6816cc2d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d28d900b48167c2cf059d0b38166c2cd05990b30165c2cb05950b280b082c985920b2216402c7858e253616342c6058b0b1416242c40587) else (if page<24 then 0xc10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b9817242e50d84 else 0xc90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c3050609))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xd101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c3250649 else (if page<27 then 0xd8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad87d306b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c3450689 else 0xe062164c99992b32501c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de610d40b806f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36886d00d9e1b3836686cc0d961b2836486c8)) else (if page<29 then 0xe861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c183828704 else (if page<30 then 0xf041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b201370ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a28744 else 0xf821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae16b01eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c20783))) else (if page<34 then (if page<32 then 0x10001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef192c0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c2 else (if page<33 then 0x108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c4010801 else 0x110021fc43f087d10f821ec43d0879190621e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b0215c09f085610aa2150429885210a22140427884e109a2130425884a109221204238846108a00784210841)) else (if page<35 then 0x1182230045f88be117a22f045d88b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881 else (if page<36 then 0x1202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c2 else 0x127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e2498492992d1248248c49109211240247c48f091d123804e048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a24104818902)))) else (if page<43 then (if page<40 then (if page<38 then 0x12fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940 else (if page<39 then 0x138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c90991131e26384c6898c131626284c48988130e26184c28984130626084c08980 else 0x140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1)) else (if page<41 then 0x148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01 else (if page<42 then 0x150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41 else 0x15802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a18542992a15082a0c5410a81))) else (if page<46 then (if page<44 then 0x16002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac1 else (if page<45 then 0x16822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2d16582cac5950b2916502c9c5930b2516482c8c591008516422c8058f8b1e163a2c7058d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b01 else 0x17002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b443264363c5a18b42)) else (if page<48 then (if page<47 then 0x177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf01142eb85d68bac17560acc5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b81 else 0x17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf) else (if page<49 then 0x187e30f861e8c3c18764a6861d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff else 0x1902320063f8c7e18fa31f063d8c7a027e31e463c0c7718ec31d463a0c7318e431c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a2313c6270c4d1898312c6250c49189031186228c44188631086208c40)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c82 else (if page<52 then 0x1a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a0673993019cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3 else 0x1a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c2c30d0e1a1a34306858d0a1a1234206838d061a0a34106818d02)) else (if page<54 then 0x1b0235f86be8d7c1af635e86bc8d781aee35d82d18d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d41 else (if page<55 then 0x1b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d9100d636386c6807e1b1436246c40d871b0c36146c18d82 else 0x1c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc5))) else (if page<59 then (if page<57 then 0x1c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e06 else (if page<58 then 0x1d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e7502fe39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e46 else 0x1d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb81d723adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e85)) else (if page<60 then 0x1e063c087808f001dfe3bf877e8efc1df63be86ed0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec5 else (if page<61 then 0x1e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f04 else 0x1f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f44)))) else (if page<68 then (if page<65 then (if page<63 then 0x1f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d8992e1f603ebc7d70fad1f583eac7d50fa91f503e9c7d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f84 else (if page<64 then 0x200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb4c978fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc4 else 0x2082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a20320da480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003)) else (if page<66 then 0x20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc1b482d0106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c8231045208805108219042 else (if page<67 then 0x217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f else 0x21fa43f087d90fa21f243e087b90f621ea43d087990f221e22c6c87810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf))) else (if page<71 then (if page<69 then 0x227644e80a31139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c881110118a0440087f90fe else (if page<70 then 0x22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c else 0x237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c)) else (if page<73 then (if page<72 then 0x23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc else 0x247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc) else (if page<74 then 0x24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c else 0x25764ae895c92b8256e4ad895a92b425664ac8958993625604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25383600aba129925304a5c94b129525284a4c9489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then 0x25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc else (if page<77 then 0x26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc else 0x26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c)) else (if page<79 then 0x27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c else (if page<80 then 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc else 0x287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd))) else (if page<84 then (if page<82 then 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d else (if page<83 then 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d else 0x29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd)) else (if page<86 then (if page<85 then 0x2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a99372a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd else 0x2af855ecabd15792af055dcabb15752ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c) else (if page<87 then 0x2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe81a1 else 0x2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc457840e095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc)))) else (if page<94 then (if page<91 then (if page<89 then 0x2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb else (if page<90 then 0x2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b else 0x2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b)) else (if page<92 then 0x2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb else (if page<93 then 0x2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b919722326a5c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb else 0x2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a))) else (if page<97 then (if page<95 then 0x2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a else (if page<96 then 0x2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba else 0x307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa)) else (if page<99 then (if page<98 then 0x30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a else 0x317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a) else (if page<100 then 0x31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba else 0xc939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 46, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6446) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6440, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank46508) j)) : ∀ i<6446, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
