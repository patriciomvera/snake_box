import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x18732ff38019f09110e0821090402e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704041802951c0341531d040309042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,529) else (if page<2 then (0x1c12e020530855e01e101be0524110709070f0b0201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070232d35720030732d367104039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040701990f09030735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c0300f031e050230a102bb01801f10410603318a018040200404318a01800206018802ff31a4020460411f1809032d02a530e62f100839600804019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d031507022f85420401c518186810080f17090a160908090e120301c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c1904032f9902891f09030520100f0a27130425100c100230e002cb20510f07290903050a00,574) else (0x33af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060334901901a137040436e609110e29050401c11621030401c11f180304019c2f8503a3470a2e0907080301e118060303338d03d8380319010408080231881f1c04455729070302bd019d2f8602cf645709011708070b0201872d02a52d32a8045c35080303c0042510040331863b040801991c0c070301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c0502380102202002021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a1930180704019d31a93001873711060410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f05050700,546))) else (if page<4 then (0x33cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070334b30186020635b207120305018732ff01d70910010e070301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040301e333c620205009112e080331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d0803041806022f8501eb443c631c090107300a0336e609110e0821060336ff010806190504019d5b30e672020c2f180f0a100b032d30d002bb2f10080199070530d002bb100f0910030c0f33260a270d0533b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c440c0c050600,614) else (if page<5 then (0x1e0130c032d05022008781f04033384502047091728070201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e12022f8502b301b7092f050336d7071110012e06032e01b530fc02ca08094810370a0e200c032d33fb01b73018050333ac097603020211070301c0011f010e050301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060330a103a3282916070218080301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030401e301f62f8602eb0b2d51070601e330fc02d2190b2d3d021216180b0432f004b7020504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040401c02117030436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0218020c5a4f100719180905020c0236ff20180303011407012f9002f8041f14240f1a080230a302a301900828300f1113090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410050300,595) else (0x32f003a641071424060331b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090202a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309040536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f040301e401f72f8502ca08191f5713090402be30a24f01fc08180b14570a090e0c033001cf12120c3014050800,594)))) else (if page<9 then (if page<7 then (0x1e12d33f25a1c090f070201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802022d5b31d601f00f09381f4809031c01030c01030404020234851011020240060136e3080403040333d9770d0204012107022d33d801c9070508041001130a0203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f050303da2f8602cf64081001280e083c0b01432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2006021f014028301824050800,620) else (if page<8 then (0x2eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306010291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050233a34c030c1018060201b52d33d0040194090f44050900,579) else (0x1c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423100806010181060b00,366))) else (if page<10 then (0x1b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806032f8501ad0186191e20211236201f0b0310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060102e9702d30a901a807050c0c04031b0a072276100201d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b027f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f02080800,635) else (if page<11 then (0x35a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a7082108071107025c018759019d2f8602a33801b6020f0a0230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e090333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d201806022eea1b02bb166a1f41070301f75b30e61f20043d560a100a02019e2f8502bb681840200808090235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e1011080900,584) else (0x379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f071208071928080900,415))))) else (if page<18 then (if page<15 then (if page<13 then (0x36c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f070a0900,450) else (if page<14 then (0x18060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0102e9019d2fb0042501fb04050c01210c11030f03230903150f0716170203d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060101b402d32f8502d30824530f13070102160610080d110133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331861f1c04019c21060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c0700,567) else (0x18060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d09380c0900,407))) else (if page<16 then (0x30a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0e0800,415) else (if page<17 then (0x33ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908090232f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11100800,539) else (0x33980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e01b501f72f8501db30480801852a210b022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f3003061b0c110800,466)))) else (if page<21 then (if page<19 then (0x39a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c7071148060360019b042216210603328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b0701018901e0702d30a901b7092e020807223e0d025b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b4020110600,504) else (if page<20 then (0x4331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437041410140600,455) else (0x30a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a0130a303a3170861100601019d2f86028b01a8183f090810080a013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f0121160e00,441))) else (if page<23 then (if page<22 then (0x2f85028b01c0013e11100708016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df020230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060102da19030c0829073a3f090101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b05022ff4018b01c03f0918084117280a0102f0435d230401019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f301019180700,529) else (0x20010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f040233864906020186050434b3770f131605022f8602b327090e0a2711070a2f010e08280f0132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c46819791505015b01b530a102a338487f070233ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b4004020838020202da19030c31370a3608022f850104432eac048a03032eef03bb4f030320200202201808030101cc2f853a02c920181f0948090235b2082848171216070301c1010501c0010e08210502348859104e21200602338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f111007190a00,498)) else (if page<24 then (0x180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050101fb04080911050203db2f85018b01c03f09282f0a090230fc02ca09181f570a093e190a00,423) else (0x31ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e021b0400,445)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x2fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c030638070234885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a242060810060608701c0a00,513) else (if page<27 then (0x180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701019d2eea02a701807f070a0702070a01308501f601f1182711070504200a000180010132e102cc01850e4c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f1e0700,516) else (0x1cb2f8501eb01800f020649080532e601800f0838111f070432bb6f110f40141c0704029030b51b02eb0f0838200805029030b51b1b02be0a0806020f380a161009013711010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6009010708020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac018047083005022f8501cf1c20263a6003030e0b07020f0821100102bb30d001eb6007080908080304080819470901172013010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b2003060810200900,639))) else (if page<29 then (0x200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f03032020200301019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438200800,377) else (if page<30 then (0x40402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c001300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c84802022f8502da19030c19187708012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800838210400,466) else (0x32a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c0102380804250400,354)))) else (if page<34 then (if page<32 then (0x33c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f20510502018b01c0490f08491718080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c66e0c0204280600,501) else (if page<33 then (0x33cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366280800,459) else (0x2be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f0701039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c1718080102f62d1041171706014001020810290300,414))) else (if page<35 then (0x1f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420020208182003011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d7018740290600,414) else (if page<36 then (0x1b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e0109382e0600,515) else (0x34a2093769040334ac3505051748171008012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e7804012d32ab019f08381101020c410a0101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070235a3010d01071d060301f00f0903180419300800,524))))) else (if page<43 then (if page<40 then (if page<38 then (0x3da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c2410310900,437) else (if page<39 then (0x1941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df0403330400,576) else (0x3485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060231b601f509060c070960360900,502))) else (if page<41 then (0x35ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a160a370800,537) else (if page<42 then (0x35a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080101e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f10204781831370700,530) else (0x1fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490710055b080231e037091808510602019d30911801e70a070709050a0a47060d01019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f20380800,494)))) else (if page<46 then (if page<44 then (0x1fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f050101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc03111304190601019e2f854601c518186810084f050b0136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209093b0b00,515) else (if page<45 then (0x2e338f0803032f8502cb030902020f05100b1107180d0230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c02019d31d12b0c0f0a070916030a02019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282006022d33e901c03f0901072f1010210b0133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c1020060102ea09033d41170601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810203e0700,599) else (0x33ef070f030432cf018006027010061008032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0203d930d90180030531a8310801990e050201f708061b07050204862f8603b308390a0408080133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f06030815060202d0071909080f060702019d2fa002b12620020810055b0a0133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012901fc03040503090c1b070a08080c540f012f8502cb0705021a0f081109032f851a02b13f09081f0702019d3091180e01b20e110807111851400d00,566))) else (if page<48 then (if page<47 then (0x31d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d8067703032d32c31b02d20809010f0f192f200c02021e0202041c020208180202101002022c0159018933c70708091305201f070306160a20120101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c0707181108410800,565) else (0x180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438410400,361)) else (if page<49 then (0x200103100206030120010310040202020204030132cd0180600d0a07060149090032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b32030331c402d60202022e2e0702338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100808030101800103200103100404030110100202100e0202180103080802470400,417) else (0x1f00e020201fc02014b040001800101019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c040310100202100103080808490400,368))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x41c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301701002020c02024b0400,504) else (if page<52 then (0x700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc061104161006052d33a30818030c1908080f0901390d01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802601c044d0400,442) else (0x5b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e02021010024f0400,342))) else (if page<54 then (0x31d908285f120501080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e010233cf081070170502180802020602020101f80106030401f9020411100502019c2f85038b2827100901570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef0402540400,384) else (if page<55 then (0x1c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030332e002f62d1041050107010441010310311f03022eef02b33d43081722070106022003011c010135aa2020480e140601411f0f13570500,394) else (0x1f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0803030d0f0702030c0d0209110502080a0f021f050c010e0a170111070a025b319702c80e113806041f050202081606081f090308130a10050a0901270c0134c20103135a020231ba1f0504083f070426090135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060101fe01090b0d5e06000180010104021e0301040802020206180301181b02d1018d040204100202020e100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a5b0600,464)))) else (if page<59 then (if page<57 then (0x34c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b0708210702030319090305141c080206070a0705040818180902010e09070908011f080302cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c240802031c090305032d070301e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070230f61f0502020f0f0a10050a0b0208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010f0907090308130a10162a0b011f0302043807030e2809011801c80f090709030c29090307110709030507111809031807050408071907091927600c00,594) else (if page<58 then (0xc010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e04022f34a10102040809100305204a0c0231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b0804020206020204041803012801020712160302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea600300,349) else (0x18833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030335aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e04650900,405))) else (if page<60 then (0x2d34e102022d34df02025b010334b301025b34b1020201e333d70180030132eb0e122049080601018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af020180066a0600,384) else (if page<61 then (0x1b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c40080134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b08050202060202040408710400,450) else (0x39b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180780400,467))))) else (if page<68 then (if page<65 then (if page<63 then (0x2d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a200406019d2fa002d703090287010901ff010901e70109018d01b60a160407019d31d82405070f0a1008050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050102cb26190908101a070103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0401860300,530) else (if page<64 then (0x80802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a0502110101870e00,515) else (0x31d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f070307110604100f3803051220060106050301d70a1a04040302d90804200c04060402ca460307110505019401c0042c010303070302b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f070302d90107028908300708050507010401010e010910080304050a0a260b0231e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b02090709030c1907031c090202c9100f11080710070333c907210f110117070f09027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c040238010318080201870400,485))) else (if page<66 then (0x29e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050207050309010f020d08040102040809040f0c191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c001370304018801b60a300807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040501913f0a03060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0606090e0a1603070709050a0a02510291100f30050301af121f17080a01870700,529) else (if page<67 then (0x1cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130f01870900,440) else (0x2c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208070504110707020b041907032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c02052e2d34b9100305071108090331c401b60a1f120504070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df1907101201870700,508)))) else (if page<71 then (if page<69 then (0x2e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b07010102040809040f050719290b0102b6010702af050901211728070101b70a040c040b202201870900,527) else (if page<70 then (0x2004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504030e01880a00,560) else (0x328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b00080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c020100807050140040401890400,434))) else (if page<73 then (if page<72 then (0x1c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e02040289100807190503028918070514071f018a0800,456) else (0x1c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608018c0700,389)) else (if page<74 then (0x1e0100f0306050201e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2021040401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f050408018e0700,424) else (0x20200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d06022f8502da1903062f8502cb1f09030c08111f090140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101003012f8502da19030c05042f8502e31003050719100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f070232900104101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c01900700,421)))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then (0x3801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd402001910400,397) else (if page<77 then (0x1e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001950200,417) else (0x2b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010333ef010401b53393020402af1801100402020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e030809012f8502d208190f1811070801400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11090502070101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e3001980800,435))) else (if page<79 then (0x6d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f014001990600,399) else (if page<80 then (0x2100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c042908021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d0316050307010202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c0500,431) else (0x2b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b350501201030019f0400,455)))) else (if page<84 then (if page<82 then (0x801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5080403212001a40700,342) else (if page<83 then (0x31d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f8110106091706032f8502ce0b1118081107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a80700104001a70300,452) else (0x1c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f01a90900,412))) else (if page<86 then (if page<85 then (0x2060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c0702030c0913080408110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c01ae0400,437) else (0x2a5071f04020b110701328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d070132ab01f807070a10060201f906051309050231d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c030110083801b10400,455)) else (if page<87 then (0x1ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b00711030502b007070a0707041e080101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f1101b80800,513) else (0x20010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c06012d31cf01ff081c050301ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc030908102001bc0700,431))))) else (if page<94 then (if page<91 then (if page<89 then (0x1b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f008040301c50500,315) else (if page<90 then (0x1f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050132d401f807031e0f060120010308020e030120010308040c01c90400,346) else (0x60201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040306010201f60205050507100201d60a00080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b101ce0200,326))) else (if page<92 then (0x20602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080201d70400,369) else (if page<93 then (0x5b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c01e10400,311) else (0x1e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018933d401f30300,293)))) else (if page<97 then (if page<95 then (0x1cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed029f0200,278) else (if page<96 then (0x1990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf02c90200,280) else (0x18b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d02ef0200,280))) else (if page<99 then (if page<98 then (0x7a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f03910200,257) else (0x4901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf0200,216)) else (if page<100 then (0x2f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005103df0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca0200,215)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6446 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6446, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6446,0x358e24b08003e41aa0a804c02040d205701800a4032005,79,0x446c817100a28d46110c6c18dd2a564b4c03f0c3520da011c1d200222e3c5c845fb0e8a0f7a3a381528294054236380b0191b2ed65d80bb68efa021c5eb8bb717712f165da8136884005ae0cc40800bd80bd63e0cc821905320e046c8f393951d683b3878796b610a2046838e990b322c64646c80f69175a3dc05d70f111b045dc02cb85d01b7235dcb590e3b1b1664986c40842⟩,
⟨6447,0x8140d404101d00c405200a,3,0xc8440d081c⟩,
⟨6448,0x19d0125850027c12604001980820300138080032006,8,0xcde1ea80f506b90afe1b3c5ec0ad6⟩,
⟨282,0x6b1c4960f906a82a013006902b80a4032005,37,0x192e1eee64c014a02a1325e046800e816004da210016b83310bd60400bc597a52ed45eb8bb705970ba036e46bb96b215ac046c38e8e3b324c642cc8b19191b2021086c40d8b⟩,
⟨6446,0x33a024b0a004f825012604001980820300148080032005,8,0x32600a50420001d02c00b5c19885eb⟩,
⟨282,0x358e24b06a82a013006902b80a4032005,78,0xc6e18992a54441cb8a96082e143fa49629001125e64b8b9c8f701ed235e85da8e921da63b447680c3510c8214c4330bac108a3d006c4811a1d683638b5b191b1e223608bb818232f4a6074bb58efa021c5eb8bb717712f165da82cb85d01b7209b4b59084005ae0cc40800bd81aee17ac56b0f8332086414c83811b0e3a38ecc93190b322c64646c808421b10362c8f39395⟩,
⟨2986,0xdeb6eab58e24b10483e41e20d5048821c10206b030815c082038018809c048014,22,0x3d912d3096a3dc07b48baa171224dc5d70bad1eee479c9ca8d561b1c64a478796b61e2236087411727⟩,
⟨6448,0x674049617c0a002000fa07a0360184082037,2,0x50a0dcc⟩,
⟨6449,0x1b50d9083fc1fa0f907883a01aa0c905802440cc064,4,0x1cde4b14b209738⟩,
⟨2986,0xdeb6eab58fa6dce8092c41217e0a405001f20f106a82440d606803081600ae04101c00dc0620270120050010005,50,0xb90959c2e145674a8e18d82b8063ccc739614256c59f4b3a152d1cde32cc0358060186a64c47b499302e703dc05000baa2e4e5adcc8c8d901b1c64a478796b632363c446c1181d1f066410c82990723ce4e54c8a0e821d2c3b407688ed3⟩,
⟨270,0x1ac7125835415009802b80a4032005,51,0x2eb05018f40175407c8c97892f00a80204043011a15ac046c77d010e30265eb8bdf177130465e2c136976e2eda5dacbb517700e3a165c71d85d03236642cc8b19191b20362c6dc99261b1035dcb590bd81080210800e816005ae0cc42f58100⟩,
⟨282,0x37adb7c133092c2000f907803a01c80d8064824411008703f01f00e006a,13,0x18e8313259108ba9721258e3dc07b4910b32545c3c7630ec3⟩,
⟨126,0x24b07c835415009802b80a4032005,70,0x817113822366254c221701258a41c8837011a0844011c5d70bad015816bcb2096b723ce4e546c78d8e2d64362c7878d882d6c3e78c8299072ee05da87bb81252ec05eb8bb70c3705763a2803f029410803ad043083a400442fd804317942eda0a944140ad6321c3b906c102d702c00400bb5807f0b266450c8c010e17b0210819885eb⟩,
⟨71,0x125835415009802b80a4032005,59,0x3fa4962970f08442ec00238ecd093c16bc43b8f421e80362403f08621d680a500430e8a186e5eb8bb01794054a3ddc15d976e2eda5dacbb5177010500494c82807f15ac641c2c98f9e1dc86438c8a1918021c0b5c19885eb23ce4e546c70d8b1e1e36206c116b617b021004210160⟩,
⟨126,0x6d3b3a397612584a01f20f107403601aa0c905d021c10206102b81040740300148080010005,27,0x1ab4bd70baf2ec25d8c066842520dc3a3814a02a11b1e6458c8c8d901b1c2f60420016032363c44c8c1914321c3608b5b8f77⟩,
⟨172,0x6eab4dd9d108003e41e20e806c03581aa0c905d02c0122087,19,0x5354a8b16b929d254acc6e18e831bc6264c4a91072c105c28962906e32306450c8716b7⟩,
⟨120,0x1baace8e5d84960f906a82e813008704081a40ae04101d00c0052005,33,0x17612f2a033403f042500f002b07bb8d8f3210363838e8e3b1b16642c75a08801d9c3c3c6c116b61b1430d44288ee2322c64646c819262d646460c8a190e⟩,
⟨126,0xdd567472ec24b08804001f20f107403601aa0c905d021c0c205701800a4040005,10,0x21280cd0158363cc8b19191b203638c8a190e⟩,
⟨205,0x10483e41e20d806a826010007d03801a40cc06102b8120082018,27,0x4328b1b8539196619a05c38ba71cfe39f460e8d823210642c2ad0ee2322c64507a416b71d6830d4c8719070ad464646c8181d⟩,
⟨120,0xdd5092c1f20d504c01a40ae04101800a4030005,63,0x14b41a9069d00de01cc58082a11d2635f80668d781ee03da4b9c173700fc5d80bc9977830465eb4bd617ab2f545ec029d00781b1430d443d885111003ad0b59084002c014c02f593950ad064202ad05661d9c3b8878796b632363c446c1071d1c766460c8a190e320e15a86c5992632166458c8c8d90⟩,
⟨172,0x49612807c8354150098040815c052005,42,0x6c500ac186a042c2a80d8f1b1c5ac85ec08400ab4159803c09310a6017ac9ca990b1eee5ca077d0bab108438ec6c5992632366460c8a190e1d9c3b88c83856a008e6458c8c8d901e1e36206c116b6⟩,
⟨205,0x24b0a0044021c10007f83f41e80f10740354130090030815c0820300148060010005,29,0x18f32b8054b4b3e829027ba4f506598539019601242128d8e2d6c210029805eb272a15a0c841914321c641c2b5071d32166458c8c8d90⟩,
⟨126,0x37559d1cbb092c22010007c83c41aa0c905d026010e05701800a4040005,19,0x1f86c516b21c76362cc93172832366460c8a190e1d9c3b88c8b19191b203c3c6c116b6⟩,
⟨205,0xda7092c29014008804382000ff07e83e41e20d504c01e80d006102b81240820300148060010005,24,0x2af855f4aac8c9331ce33f0a968c3e00d6019003000cd1b1c5ad86c596b72e50646cc8c1914321c641c2b50c4c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨172,0x24b07c8354150098040815c052005,55,0xb640668c3500fc2ab8bd617612f7e6058bab8f701ed25e4cbca97912f2e02b077d0bae175a2eac7bb83311aee15a0c84055a0acc3b387710f0f2d6c3c446c1071d1c766460c8a190e1b16649803c09310a6017ac9ca990b322c64646c819070ad4011c4210d88⟩,
⟨205,0x6b233a2170068832412208003881a0074030,14,0x44508d7115e33e46598917122c4b0c9610d36322c6464c8a190e⟩,
⟨270,0x8342e008003901c40d40680308134060027,5,0x7ba1cc6245c4840cbe⟩,
⟨270,0x6d3849620d0b805382940f907403601aa0c904c024411008003881a00c2057018009c030006,43,0x34245fe0d031a003a3867c910b182408000ff932a204615908650c7f196604387fa0fac019a36086bb8d8e2d645ad829805eb272a15682b3190b1dc46458c8c8d9032366460c8a190e320e15a8b5b87bd⟩,
⟨120,0x12583e41aa0a804c015c052005,88,0x75414981f386f0223632cc34e9226219414b429c8d7806a43dc07b498441f585ce0b9b9072258a01f877d010e2cb23628037807305f830d43b4010b05441540bf79760300a5e4cbbc17c22efc5f3cbd717ad2f585eacbd517b00a7402b003c16b71b1c5ac85ec0840003a05802b419080ab4159849885300bd64e547670ee21e1e5ad87888d820e3a38ecc8c1914321c641c2b500471b1664986c4084232166458c8c8d90⟩,
⟨71,0x92c1aa0a804c015c052005,37,0x18112f5829ec29d0874175836707a000780e3a38ecc8d99181d9c6450771190e1262641c298056a008e17ac9ca8d7732166458c8c8d901b1664987878d881b045ad84200842⟩,
⟨71,0x4960d505402600ae029,61,0x785052813c41178f2d13a85b30aba0d8a186a214443f0eb41eee0ad42c017ae2f285e78c83991b2edc5db4bb519053230166076718e53208089410899141bea25382ad0ed51f043df800d00100000007000c80471080210819885eb23ce4e54c8b19191b205ac86c599261e1e36206c116b6⟩,
⟨120,0x92c1f20f006a82a0130081034815c080030,48,0xdb81f40bb60b202ebe5d8c14782d431141094ac00b421b1434a47588efa066217ac8f393951b1c5ac878796b6320a3c446c105921c766460c8a08131b1664986c4056a320e2044b5b959e16e26458c8c8d90321e20480238f77⟩,
⟨126,0x12584001f20d506482a0130070034815c080038,34,0xbb797f701121f945a10d8a18fa0cc42f58d8e2d645ad800c87f30b2438ecc8c19141026362cc930d880ad4641c4088f482d6e2dc4c8b19191b20643c4090047⟩,
⟨126,0x92c1f20d5054026010206902b8100070030,69,0x151610163dc0a7c8e4d2e143da4b8f8b432a5654a8b57930516ae3cf0c7a98dd00da2cec9510b41031c5ef8bb6176d2ee0014416c0c3500fc4e5419885eb1b1c1fc0ada80190fe63c446c105d01b7235dcb5905921c766460c8a08131b1664986c4056a320e20447a416b72b3c2dc4c8b19191b20643c40900471eee3ad07848078⟩,
⟨172,0x92c1f20d506482a0130081034815c080030,50,0x1a800941a4418bc14782672ec45df0bb782d42fee10943f28b421b1431f419885eb1b1c5ac8b5b1905020000643f985921c766460c8a08131b1664986c4056a320e20447a416b716e26458c8c8d90321e20480238f771e1201e054b007e⟩,
⟨267,0x49610007c83c41d00e006082dc15009003081600ae04901e00c0050019,41,0x156227ea3da46ed835303a05de012800940cd65d78bb186830c5e0a3c13384892ed810940c70d8e0fe06414c83810000321fcc78899183228204c6c1059210226458c8c8d902b3c0b6019885eb⟩,
⟨120,0x4960f906a82a0130081034815c080030,70,0xa891680101659a491911d22a544074a9312d230865c28ad39889310a2d0cabd157d2d5e4c143ee0b571e7863d4c7798dd16764a885a0810b186a02b03e809da0b402a5803f00781d68479c9ca8d8e2d6c1fccada85d01b7235dcb59056a320e204471d99183228204c6c599261b103d20b5b959e16e26458c8c8d90321e20480238f77⟩,
⟨126,0x92c1f20d506482a0130081038815c080030,45,0x6dc0fa05db0590175f2ec60a3c16a188a084a56005a10d8a066217ac8f393951b1c5ac8b5b19051e2236082c9056a320e2044b5b959e16e26458c8c8d90321e20487bb8d291c766460c8a0813008e362cc930d88⟩,
⟨126,0x4960f90780354150098040815c080030,76,0x135a520cb89187c2b3657b85ab98f531d263306ed957d25442d0437a85270a561f400c717ee04be04ec7b48f702f7a5ef8032812900c80b6061a807e1c8e34a47230efa066217ac6c715b51d9c1fc078796b6020000643f9991b1e2236082e80db91aee5ac82c90e3b323064504098d8b324c36202b5190710225adcacf0b71322c64646c8190f1024011c7bb8078⟩,
⟨172,0x125872023210007c83c41d00e006c03541920a803081600ae04001800a0040008,28,0x2c0832cc88384900dd20a3cbf697602ed85db4bb807f33228204c2128b422d6e2dc4c8788122d6c3638c82990710226458c8c8d90⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨172,0x92c2000f907883541920a804c015c080030,63,0x202c86f94f213244fd49fb06830a561f40133825f0db802b016a189831141094c739580168457946c503310bd6479c9ca8d8e2b6a641408000190fe617406dc8d772d64164871d8d8b324c15a8c8388112d6e56785b8990f10245ca0c8d99183228204c76707f0008e6458c8c8d901e1e36206c116b6⟩,
⟨267,0x369db21ce8092c12006a03401840b005702480c0010005,7,0x19024497bd084a0638c829907⟩,
⟨270,0x3591a9b0f804641f80f107402c010207203501a00c205a02c0124010005,13,0x168c1ee033e4a958e4d187c34d87b480652ee03c44c8c0f77⟩,
⟨120,0x24b07c8354150098040815c080030,79,0x48ac91911d22a54407496918433068569cc449886310a19acabe87dc0c5e1f404ed0267027604385a196af260a2d5c79e18f531de637459d92a21682042c16c0c3501585ca003f0078066217ac8f393951b1c56d476707f01e1e3608b5b010000321fccc8d85d01b7235dcb59056a320e204471d99183228204c6c599261b103d20b5b959e16e26458c8c8d90321e20480238f77⟩,
⟨126,0x49610007c83541920a804c02440ae040,19,0x2d086c50d8e2d645ad8c930d8810226460c8a08132d6e2dc4c8b19191b20643c4090047⟩,
⟨267,0x24b07c835415009804081c40ae040,55,0x55f44ac07d02b9004ec7b80f6900ca04a416c0c3500fc4a88212847312b8391c6948e46066217ac3f800190fe66414c880ab42b6a2b587888d820ba036e46bb96b20b2438ecc8c19141026362cc930d880ad4641c4088b71322c64646c8190f1024011c7bb8078⟩,
⟨270,0x24b11884602000b805402600c205802b8100050008,30,0x40590df29e426489fa93f60d0614ac3e8026704be1b708f393951b1c56d408000190fe616482b5190710222dc4c8b19191b20643c409188a⟩,
⟨282,0x24b07c83541920a804c02040ae040,63,0x8804b0166196639e4b02160817f6441c37497ed2ed85dacbb8010e05a8626021298e72b0001f8af28d8a066217acc82810000321fcc2e80db91aee5ac82c90e3b1b1664982b5190710225adcacf0b71321e20487bb97281df4042cc8d99183228204c76707f0008e6458c8c8d901e1e36206c116b6⟩,
⟨283,0x4960f906c0354150098040815c080011,66,0x96d12ff272c4fd4af315c81ed20348bf697782ed85dacbb818f1021c6228c2a98e531d2564c9ca8d8e2b6a00643f98f110ba036e46bb96b20b245adcacf0b71321e20487bb97281df4042cc8d8ece0fe03c3c6c116b605b015a8c838811322c0cc42f58489186a0468c8c8d901c766460c8a0813008e362cc930d88⟩,
⟨293,0x49611807c8354150098040815c080011,70,0x65b15a72d005798a900cb30cbe5c28128157a2afa025079e18f531de637431787d013b42a580870267027609ac6c715b5020000643f985d01b7235dcb5905921e905adcacf0b71321e20487bb97281df4042cc8d8ece0fe03c3c6c116b605b015a8c838811322c0cc42f58489186a0468c8c8d901c766460c8a0813008e362cc930d88⟩,
⟨549,0xce8092c38011908003041780b803e01a80bc05d02b81240800310100064022005,24,0x5206c81ec03850c760ea82858652162e1a0c5b393f51aee35586c70ad602000b6019885eb2efc5da8bf1176b⟩,
⟨283,0x24b07c8354150098040815c080011,69,0x144c287457b8aa298f12ac46218c439885044a1bd46bc15c816463da406917ed30585de0bb6176e2ed65dc009296af02361224ada80190fe63c442e80db91aee5ac82c90e3b1b1664982b5190710223d20b5b959e16e2643c4090f7700f05ca077d010b32366460c8a0ece0fe064587878d881b045ad861a811a1026011cc8c8d90⟩,
⟨120,0x12583e41aa0a804c02040ae040,87,0x33f068b967e2cd2401c8e9185c2b4e3eb8c4293f62afa1f70a9586830fa02768036826702762d0cbde976c2d5e4c145ab8f3c31ea63bcc6e98c02f342cec9510b41080c109408d82d8186a0468b940efa021601e07bb83310bd6479c9ca8d8f1b1c56d476707f01e1e3608b5b1905020000643f9991b0ba036e46bb96b20ad4641c4088e3b323064504098d8b324c36207a416b72b3c2dc4c8b19191b20643c4090047⟩,
⟨172,0x92c2000f906a8324150098048015c080030,39,0x125077d028f01581648bb0176d021c56006c516b72d6c0b502129905066217acacf0b71321e204871d85d0323064504098db91aee5ac8c930d881b1615a8c838811322c64646c80047⟩,
⟨172,0x49610007c83541920a804c02400ae040,65,0x22012c05986598e792c0858205fd91070dd23be823f80ac2fda6260bb6176b2ee0639c08715932b0059646c50ece0fe03c3c6c116b6156856d456b010000321fccc8d85d01b7235dcb5905921c766460c8a08131b1664986c416b72b3c2dc4c87881205a81094c82856a320e204402399163232364019885eb⟩,
⟨267,0x125838015009004001840b005702480c0050019,24,0xdf0149cbf7025f2ec05db0147818e0fe0040000c87f30b240b5019885eb09121094c82990710226458c8c8d90⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨270,0x49611808003e41aa0a804c02400ae040,76,0x2b7c3da41a986682ef00940bf617f12e145abc04a06f82af455d079e18f50c5e149c3e80a96021c099c12f813b04d6040000c87f31e2216487a416b72b3c2dc4c87881205a80cc42f584892e503be823f810b186a02b003c0e3b0ba036e46bb96b2324c15a86c58ab42b6a2b582129905320e2044c8d99183228204c76707f0008e6458c8c8d901e1e36206c116b6⟩,
⟨172,0x24b08003e41aa0a804c02400ae040,72,0x2ac455649fa8c930cbe572067e0aae0d0618bc7b48d031af01a8c6ed80d20df01bccbf69778302c5db0bb5976a2ee00438b940efa08fe042c2448c35015810946c700190fe63b383f80f0f2d6c641455a15b515ac646c7888d820ba036e46bb96b20b2438ecc8c19141026362cc930d880ad4641c408959e16e26458c8c8d90321e20480238078⟩,
⟨267,0xdd56df358e0f0070032015008003501600ae0490100064010005,19,0x1be0bf705272f7c097c032006518843ac477d0d821aee64646c80ece0200646c71d9926⟩,
⟨270,0x12584602000f907b83c41d00d505402440c20570248100050019,53,0x122b24644748a9511fe25a4610cc1a15a731126218c4290230cd655f43ee06830c5e1f404ed02670276479cb5b010000321fccc6e98ef05b00cc42f58b43260a5abc59d939531ea2d045ab959e2d644a885b8990f102456d4408991632323640b5b8d8e⟩,
⟨126,0x12584001f20d505402600ae040,76,0x8432cc3e4167b29f25c28b8f952b2a541bf4bf68f692ed85db4bb8010e16865abc9828b3b1e785ca008582d8186a2d5cc7a98dd00fc4a885a080ac272a0cc42f58d8e1d9c1fc078796b6020000643f99910156856d456b191b1e2236082e80db91aee5ac82c90e3b323064504098d8b324c36202b5190710223d20b5b959e16e26458c8c8d90321e20480238078⟩,
⟨172,0x92c1f80e005402400e206102c015c050019,32,0x1a45fb8bbc0f692ec05d78bb1828f092811cc16a0425066217ac00c87f3320a641cc880ab42b6a2b5878899183228204c6c1059210226458c8c8d90⟩,
⟨270,0x24b07c83541920a804c015c080008,53,0x26b15385db0c0e8f692fda5fb0bf886f81a0633e465992c3258434d894e96591b14363808000190fe63c446c1059200f04a880560efa2be857dc03f0e3b0ba06460c8a08131b7235dcb5919261b1015a8c838d8b16e2643c4090811008e6458c8c8d90⟩,
⟨267,0x12583e41aa0a804c015c080008,34,0x858c35021c3c3c6c116b60fe000643f985d01b7235dcb5905921c766460c8a08131b1664986c4056a320e204403c15f400fc2dc4c8b19191b20643c4090047⟩,
⟨120,0x92c1f20d505402600ae040,56,0x6fe332066797c91ed25fb0bf886f81a0633e465992c3258434d894e96591b1430d403a807a00de042c95100ac1df457dcafa007e00f02dc46c700190fe6643c4090f111b0417406dc8d772d64164871d99183228204c6c599261b1015a8c838811008e6458c8c8d90⟩,
⟨126,0x12583e41aa0a804c0240102057,70,0xa8b93dd220634d85788645186a0a3c56c8049031c5eb8bb017571ee03da4136976c2edc5db4bb5177005a82e74212892f066217ac8f393951b1c2b58c82810000321fcc78885d01b7235dcb5905920b4a15a8c8388111eee2eb45d717281df42eac03c0e3b1b166498c8d99183228204c76707f0008e6458c8c8d901e1e36206c116b6⟩,
⟨172,0x1bd612583e41aa0c90540260102057,40,0x31b86264a9511072e2a582083692c51b143638b5907f31eee5ca077d0bab32363b383f819163232364078796b600fc3da45d68f701e2236085d700781c766460c8a0813008e362cc930d88⟩,
⟨267,0x6eab69dac8d4d85202000ff07e83e41e20d806a83401600580280124010005,17,0xcb32ce806c8a8b82ca2b3a5c2874715932a485adcc73952d2d6c5ca0c8d9918⟩,
⟨267,0x6eab69dac8d4d85202000ff07e83e41e20d506802c011408702c0140092008,26,0x8e7910131b46360ace8c122a56566c167971e2e4239e4b85151c2c285abc08580192d6e639cc79952d2d6c5ca0c8d9918⟩,
⟨267,0x12583e41aa0a804c02040ae008,59,0x55f0abe9559196e33f061f0c3c0216639ca96806d186a02b0bdf0f701ed25db4bb8005123ce4e546c700190fe63c442e80db91aee5ac82c905a50ad4641c4088f77175a2eb8b940efa175601e071d8d8b324c646cc8c191410263b383f80047322c64646c80f0f1b103608b5b007e⟩,
⟨126,0x92c1f20d50540260102057,54,0xa60cb30c5e405808b16082efa5dc0b8500ac258a41b86c50c3500ea042c03f17281df42eac7bb91e7272a363c6c715b500321fcc76707f01e1e3608b5b191b0ba036e46bb96b20ad4641c40899163232364071d99183228204c0238d8b324c3620b5b8078⟩,
⟨172,0x92c1f20d50540260120057,52,0xd1417b419406cf00922b64bd717602ee25d5c136976e2eda5dacbb502d4173a109449783310bd6479c9ca87f015ac641408000190fe617406dc8d772d64164871d99183228204c6c599261b102f602d280780ad4641c4088047322c64646c8007e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨267,0x464180080035016808203a0180080036019,13,0x68a065017b435f85730d9e0cc42d2976b2ee25da8bd7176e⟩,
⟨270,0x8c838010006102c015c09a04101d0080036005,11,0x1a8c2f686f0029835dcbb8976a2ef05dacbf6976c⟩,
⟨282,0x92c2000f107403541a00cd06482a0130057,20,0x202c58106c511e7272a3638b5916b6324c36203f995b510226458c8c8d90323064504098047⟩,
⟨283,0x1a4008c83d01e20d806a83341800a804882000fa06102c015c08203a014006c032008,43,0x41b07b807d027aa1a7425106450bda2fec1a900290732230c3e006b20dbc2ba84091907020000643f98f11323064504098d820b4a5dc0bb8976a2ef05dacbd7176e0216164840887f0322c64646c80d77⟩,
⟨293,0x690023210007c83c41d00d806a83341800b0054024410006102c015c08203a014006c032008,19,0x5674ae0159331e26398c6c98da2cfa59d095b0f6902363c44c8c191410263608b5b9770⟩,
⟨549,0x24b08c838015008003e81840b00570248104050019,38,0x6ec04bb0e00128835185ed0dd40d48453039902c21f003590aea020000643f985a52ee25da8bbc181d2ed65eb8bb717ed2ed8042c5ec059215ac20443f81916323236406bb85eb⟩,
⟨293,0x12584001f20d505402600ae008,68,0x748008865081b402cc628473c98d92a3859f495b0f69044a5850b578125186a04686c70ab42b6a040078896b72ee05dacb94191b1d9c3c3c6c116b6259632cc08705d01b725ac80560efa12d0042c02880190fe6169403f05921c76362cc93056a320e2b5840887f01aee17acc8b19191b202f6003c0d88323064504098047⟩,
⟨283,0x92c1f20d505402600ae008,48,0x186a5904112811b1ed25cdc0928cb3021c3be84b4010b2ee001442f587f000321fcc55a15b515ac3c446c105d01b7235dcb5905921c766460c8a08131b1664986c416b717b0169403c056a320e204402399163232364003f00ac⟩,
⟨293,0x24b07002a013008003c01c40c205802b8104050009,51,0x237055707c01a5001e449185ff1d0835346a903522fde601425d9778302c5eb8bd697ab2f54196c28a852713b418bc24f86dc022c042c49605eb23ce4e546bb8d560fe02b58080059217b016942b51907102201bc03b00190fe66458c8c8d90⟩,
⟨549,0x12584602000f906a82a0130057,60,0x31b653a4b8518e7245641b8ac9811a1b1e5adcb2c98380cd618bcaae07d00db816488f393952236408c3418116258a61108390efa024a01f803c0f481c7617406dc8d771b163628c930d8832306450b5b16b2015830d403a856a320e204400c88130fe6011cc8b19191b200bf008d8d8e⟩,
⟨1709,0xdebeb202020f107403601aa0c905f02e816e0b0054025812208e04401840b0041014007403200a,33,0x172d195c62589280200220e437cb02080b1966376c0ac014c060c5df4c8399141026007400c85921022169432d911b258a611083916b62d641fccc8b1919⟩,
⟨549,0x92c2300f906a82a0130057,65,0x17f02ef819501a90f701ed21ab4b9c1737044a4e9081185270a561f40341862f093e1b7008b03310bd6479c9ca95b502003c446c105920b4a0bf00379659253c3be8092807e00f03d2071d85d01b7235dc6c580ac1b1430d403a811b0ad4641c00c87f3324c3620b5919183228204c4088047322c64646c80d8e⟩,
⟨120,0x4960f906a82a0130057,52,0x1ed20d48b9b8645023443286599778021c5dacbb80225258a3be809296591b1430d403a806f023602b003f00782d6e3d202f58ad6020000643f98f111b0417406dc8d772d64164871d99183228204c6c599261b1015a8c838811008e6458c8c8d90⟩,
⟨126,0x4960f006a82a0130057,63,0x1b344b40b71254433902ff0d000e001be0293862f186a127c08a81460dc40224bd7976e2fde6050c098a7b1d44391477d03310bd63638c8788121d9c1fc07878d822d6c040000c87f30ba036e46bb96b20b2438ecc930d891b1616987a000781b10646cc8c1914102615a8c838811008e6458c8c8d90⟩,
⟨172,0x92c2300d506082a0130057,30,0x61a92b4028c022419885eb1b1c00643f985921c7664986c48d8b0b4c3d0003c0d8832366460c8a08130ad4641c4088047322c64646c8007e⟩,
⟨283,0x6df049611908003fc1fa0f106c03541920c105402400c20570140080028008,45,0x10e2312e4940c6d18dd2a625c5473c81b817f65458a87802911860f601f38247051e02582480cb32a3059586c7081200321fcc76707f0156856d456b191b3230645040997602eda1094c82990710226458c8c8d90⟩,
⟨293,0x6d3b64211903c81a80c205802b8124022005,4,0x1e231e46c10d77⟩,
⟨549,0x6df049611907c03c41b00d5064830415009004081e40c20570140080028008,12,0x2363dc07270e4b1eee646c78899183228204c6c11770⟩,
⟨655,0x24b08003541920a804c015c0a2011,19,0x32cc08d04901a6c364071d8d8b324c595803f0f0f1b103608b5b191b323064504098047⟩,
⟨283,0x12584001aa0c10540260120057,54,0x8d8f701ed235e006906f8051e3c44bb817782ed65fb4bb60225186a04942e80db91aee5ac876707f005a81094c8283310bd602b003f0f403236362403c05921c766460c8a08131b166498080056a320e204400c87f3322c64646c800471e1e36206c116b6⟩,
⟨283,0x92c1aa0c10540260120057,33,0x502bec57d408d82d4084a0cc42f580190fe664147888d820b2438ec6c599260b4c3d0003c0d8832366460c8a08130ad4641c4088047322c64646c8007e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨172,0x4960d506082a0130057,68,0x31b254bcb460f702ce459f4b3a0cf91c963ddc7b48e79196630f853d8f271d0e0180033806d18f2016c16c0c352568046cc0997be2edc5db4bb5177001580cc42f58d8e00321fcc76707f01e1e5ad87888d820ba036e46bb96b21c7664986c48d8b0b4c3d0003c0d8832366460c8a08130ad4641c4088047322c64646c8007e⟩,
⟨283,0x19a2125830015009804802000d405802b8104074020,11,0x42c5ce892f0bd6479c9ca8d77322c64646c8056a⟩,
⟨293,0x1c008003081780b004d020808003a005,4,0x2fe05df0378014c⟩,
⟨282,0x49611806a82a0130057,78,0xb98963024a026d80ff98de21be6254405910724420468b020cb3024a446c9d2187f3088408c94f1072258a5958293852b0d0618bc3e80128093e045437106dc23ce4e546c70f0f1b045ad8ada801d020000643f98d890b4c01f808d8bac1e8001e0c8d8b71321e204805605921c761740c8c1914102636e46bb96b2324c36206c5856a15ac641c40887f0008e6458c8c8d90⟩,
⟨549,0xdd56dec41217807c03c810007d03c81600ae04101d00e0048014,4,0x97628987948aea⟩,
⟨120,0x24b06a82a0130057,73,0x168a2e1432bca94117b2cfa59d0b5c0f69044a6370c4b9899220e4004b0212cb186a05946598a6c1d68604c0870b8e2edc5dacbb8011a02362eb05b880ac00fc16987a00d8900f016487660e3b0ba03c44c8d8100323015a8c8a0ece321e006456b190710261fc040907f31022011c6dc8f0f324c36202f58d821aee6458c8c8d901b1c5ac8b5b0d8b⟩,
⟨126,0x6c8f3a224b10e87403900fa07c83dc1e00e807003541a20cc064824011008704001fc0b205701d0050010005,31,0x23404450cfc013a59a401389d42ab20598abc8e7a17f645dc8b89109250032cc6d89914321c3b3c77119163232364078816b61b0460a4c969926⟩,
⟨126,0x1af412583e41e00d504c02400b20570200084032005,72,0x162e491457a102e211e4e58b3f0cf922e24f54b1a960400fc1854ad398292b0262b8c4c98ea31786140c2e192d30e661c4c39186e1ed43dc477e192621ea3f64afb95f81eee1740a5d0b2b3230402461a99141f062dc0c87075c05d61d743af07640bd6479c9ca8d8f32166458c8c8d901b1c5ac8b5b0d8b02005adca5580781b6235cc6bb05b4⟩,
⟨172,0x6c8c23010007c83d01e40da05802a411405902b8080032014,23,0x168013589c10bae401017e0c3522be436486f144d21de46d47c1187330fe5300a6919191b2052ac6d885b4⟩,
⟨172,0x92c23010007c83d01e40e006d02a40c005902b8080032014,18,0x55995b515ac5248ac014ba321c30dcc8a19181c7602b08f393951b1c52ac6d885b4⟩,
⟨282,0x6d4364626612584041f20f007003601aa0c906082dc1600a9048021c0ec05e,37,0xcdc196c3d6494016801bba442474b91772378582074795792af45604c57189930e661c8c3710ee21ea40248f393952d645adca558f7729a45ad877e1829325a3dc4afc1926⟩,
⟨283,0x6c8f3a224b08c03e41e00e006a83241820a904801800b20570100064028008,42,0x7ac84990934095823b1904082a3e0c08d09d413b4168013591e7272a36386d88efc2ec63b3c7711916323236407880d820c2a3da8afb85eb1aec3dc4afc0f7701585adcb5b16b21ae660a4c969926⟩,
⟨549,0x3647ac8ce8e5dc49621d0e807201f20f707803801aa0d1066032412008804382000fe07d03b017808800c,28,0x19f82bd07b7069613a855642f895790cc045dc1bf9109199e4a0065985eb272a642cc8b19191df85f38c14992d324c6450c870d36⟩,
⟨283,0x36479d112584601f20f007003541920a904801800b20570200080032005,76,0x1186493455a03d9162e59fc31303bf1a162bd0885902e278033e4871117127aa58d4b0202252b0262b8c4c98d330e661c0c38987230dc34d887710f5082a1094038007a00de0bf008d86151ed43dc4afb95f81d9e64505b80ee2321c64342f5939532166458c8c8d901b1c3c406c114ab1b6235cc6058d761eee02b0b5b81002d645348b5b0efc2faa60a4c969926⟩,
⟨655,0x6c8f3a024b08083e41e00e006a83241820a904801640ae03901b0080010005,44,0x9a569c23618ea110661b808d10ee01c43b3c7b50aa12bee57e07880d82295635cc6bb0efc2ec664b4c930ab42b6a6458c8c8d9015ac10944ed0d3621ea3e0cc821905320e479c9ca94d22d6c5ac86c70db1⟩,
⟨283,0x6c8c49611807c83c01aa0c904c02400c005902b8100032005,45,0x3c5112818bc04a8094014409482408b71051e34d887a8f8305da1680212990401126414c83811b066217ac8f39395322c64646c80d8e1b6202b003f0db31aee5adc0800d8b2d64534803c16b61df85d8cc969926⟩,
⟨283,0x364624b08c03e41e00d504c02400c005902b8100032005,42,0x24c8f53052201387b50f7113b41208afb95f805da16802128ab315580224c8295b515ac641cc870c3502365d8cc968efc324c0cc42f599191b2016d0056007e1b6635dcb5b810000f0362cb5b16b2⟩,
⟨126,0x24b08c03e41e00d504c02400c005902b8100032005,57,0xcdc19204a00b40110922ee46f0b0415792b4e2768ac098ae313263a84ec15f72bf01680c39987230dc2acc55600891fb456d456b190721ea4024a5d190e186e6450c8c0df51c76046c056007e066217ac8f393951b1c5ad86d98d8b1aee5ac808016b7295601e06d885b4⟩,
⟨283,0xd9184001f20f407903681b00ba05802a4114088,8,0x1f423e08c3998e52980564ca5594d2⟩,
⟨655,0x3757ac8ce887002020f907403601920b005482441140760388178080021,23,0x33e457a1054162e3df45ac0f7130dc1d60afc191416682dc0c8714ab305264b43b20712322c64648c48f77⟩,
⟨1709,0xdd589f84961c008083e41ee0e806603041600a90488220080021,12,0x14bc55644ed0f6e16b03da83ac15f729561d907b8974b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨655,0xd91892c1f20d806a832413009103b01c40c005e02b8118080021,58,0xa739120118c19ac1ec83e70c5e0efc3010d0b15e833e4c8a0e1016e21ab47b8974b2b0260d0c39986f201c40507c1968032084b0c9610d36320a4a74c83828f1eee046c38907640bd66458c8c8d902d64362cb5b94d22faa60a4c969926231246f4b5b11e7272a52ac6c70078⟩,
⟨1709,0x1b23d4d892c1f20f206d03601920c1054824410e08003f81f40ec07102f015c090040,31,0x2d6058b905725282bd0c1a185012a433e4c37986e12484b0c877101421ea3640a691808237a479c9ca94ab1b1c3b3c6ee1829325a64987880d82⟩,
⟨1769,0xfe07c83d01e40e806d03581920b00548228110086,7,0x45a0ac098df30de3e087bf14ab⟩,
⟨1709,0x364624b08083e41e80f206d03601920c105482440ec07102f015c090040,42,0x5ac0a5e20ae55644ed12a21edc6438ac098342d006450c39986f30dc4b0c96106ad21dc405087a86e91d9e37707b50f712bee57e06c78f101b045348c14992d324c46248de91e7272a52ac6c70f77⟩,
⟨655,0x6c8c49611807c83c01aa0c904c02440c005902b8100032014,56,0x2e3e59fc92588c60f960f641f383bf162e342c57a0cf931a63dc49618d3630dc6450ba590f5201c2ab08350f9d2b6a2b585b88b700d5a3ddc056028f23ce4e54c8b19191b203638b590d8b11045adca558db11ae6302c6bb05b429a401e0b5b0efc2faa60a4c969926⟩,
⟨655,0x364624b08c03e41e00d504c02440c005902b8100032014,69,0xcf12cba443481392c91d1e33e474b8ef215e82c049da0b1716b03ed47d50f6a1ee26220c21983431786298c4d8f77254457dcafc187030e261c8c37986e02362ab07ee90001d9e56d456b0f9e1dc8643861b8c35051e60a4c968efc29a464988f393951b1e64646c80d8e2d643c40b5b0d821b165adca5580781b6235cc6bb05b4⟩,
⟨126,0x12584601f20f006a82600c005902b8100032005,45,0xa5e2ab227685ac12c620ae569cc1a18ea20d44a88afb95f8167661bcc370ab3155841a0ada8ad6202843d48de94ba321c30dcc8a19181bea38ec147807e0b6836c48f393951b1c5ac8b5b0d8b02005adca558078⟩,
⟨655,0x10007c83d01e40d806482c015208a,8,0x21bc43bc8dc0f8230e65600a5594ba⟩,
⟨1789,0x364424b08c03e41e00d5064826012006002b8100032005,47,0x337064812802d004424a1d9177289e569cabc958131de62bcc4d09d913b461b8a4915f72bf004847ed0ab315581d78ada8ad6321c645087a9009323037d471d96b21b1652ac03f14ba051e5904b5b80782d6c36388f39395⟩,
⟨549,0x6c8f3a397712588743a01c807c83dc1e00e807003541a20c9048022010e08003f81f40bc05802b811002c00c,10,0x8981635182408942840d902c8264b4c930f2d⟩,
⟨549,0x6c8f3a224b10e874039011807c83dc1e00e807003541a20c9048022010e08003f81f40b005701b8084032005,36,0x1cf445dc56e91090bf217e867c85f11a08180c112842500e001e803782600a1c16802f593953216040077e1822325a6498c8a190e1d9e3b88c8b19191b203c40b5b0d82⟩,
⟨2012,0x36479d112583e41e00e006a83241820a9048021c0ae036,38,0x67c91091a0845dc08d157913a827687b895f8051e59048f39395324c4024c8a190e30dc6264c390f2d2b0261cc8770ecf1dc46458c8c8d901e2036086c716b22d6c52e8b5b94ab⟩,
⟨549,0x1b23ce8892c2300f907803801aa0c906082a412008702c015c032005,35,0x89409087dc2b0262b8c4c987330e461b88770ecf1dc46458c8c8d901e203608a558f771ee257e07b515f7051e5adcb5b11e7272a649880490f529745ac86c71641⟩,
⟨282,0x6c8c49611807c83c01aa0c9060826012008702c015c032005,52,0x8d809344418094023418bc293850b0a50097c76780e205a82768550842502422ad004499050ebc56d456b1907044a34d887a83310bd66458c8c8d902d643c406c10d8b020052e877e1763325a3da8afb828f2c825adc03c16b61b1c479c9ca9926⟩,
⟨282,0x364624b08c03e41e00d5064830413009002c015c032005,39,0x3d6424c849a04b211d84ed190702422b54c8282fc08481d74c8206e91f060468afc0d8f320c6420c85991632323640b5914ba051e5904b5b80782d6c36388f393951df85d8cc969926⟩,
⟨549,0x24b08c03e41e00d5064826012006002b8100032005,34,0x31780940a16094812f848105a834d821290f5320a3e743af190716e22dc008d1763325a3bf0c9306fd2974590419885eb322c64646c80d8e2d6401e0080007e⟩,
⟨1789,0x1d00be05e82e016e0b0054825810e036,6,0xc3d186e138a43c8aa710dd⟩,
⟨2114,0x37afb7ed90e9b04960f907803a01b00d506082c015209f04b021c09203c01b009004001d00a0044010005,41,0x9c0260261e8975186e236a43c0a278e791d8811dc04795a731d8271c6ed81b417f60d40013977d2ec6479c9ca96b22d6e3b9056b15b5321c276804a15f82bee4fd437e94ab13864fd886e89d9⟩,
⟨2340,0x1bd6d90e9b049610107f03f01e40c104801e00e40600248080010005,20,0x9c24602410c7609143b386f38f0f1ed23dc0c9699231dc82accada8ad6084a6414c83990e⟩,
⟨2114,0x1b21d63092c1f20f007403541820a904f8258120087030015c09204001e00d804802000e8050010005,46,0xa730ca721e0539cc3891b730fa61ecc6909b613885b60b578bfb196a21080138035124857dcafc0b5827ea1bf48f393952d643c40b5b0d821e9052acada866b01281094c829907321c270c9fb10dd1b1c2764c8a1918⟩,
⟨2114,0x1b2212584601f20f006a826012006002b8100032005,37,0x172c13902648c3f94d110844fd8341862f21ba142c2958a960610276412f80460ebc050c09d82d8321c30dcc8a19181bea38ec19885eb1b1c5ad803c0e3f1b16040003f0225⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2340,0x1b23ce8892c2300f907903c01c00c806082a412005802b8100032005,49,0x6fd27ea4fd8340850b0a56097c38a10e71eb24eb86498c471f06641467e09d413b4018402f0424084a06f809d82d818d003c061a8ee2321c0cc42f591e7272a3608c83190832166458c8c8d901b1c0400a5594d21df85f04c969926⟩,
⟨2499,0x364624b08003e41e80f206d03601820ba05802a413e087,10,0x9fa946531144020a60011b23ce4e54a5594d2⟩,
⟨2882,0x6c8c2000f907803a01820b0054827c10e07402c015c09204001e00d80400190088030010005,19,0x2640ae413f615ca25704ce0ed31da0093407800af09146458c8c8d901df85d8cc969926⟩,
⟨2882,0xd9184001f20f007403201820b0054827c12c08703a01600ae04001e00d80400190088030010005,9,0x9900dfa4fd84ec8c35168464646c814ab⟩,
⟨2882,0x6c8c49611807c83c01aa0c8060826012005802b8100032005,55,0x3d646ee829111b811dc4458c3501c403c07b50f71154257dcafc0f7716840250341862f0a4e142c294052b04be0b507c189da15442a58212990402420224c82875e15ac641c49203310bd6479c9ca99191b2036386c5810029a401e0b5b0efc2ec660a4c969926⟩,
⟨549,0x12584601f20f006a826012006002b8100032005,18,0x780c35084a2ab0c828ee32b6a2b58c838b7116e02d084210225322c64646c8007e⟩,
⟨2114,0x69b04960f907003541920b0054824410e040,36,0x14bc2d60aac89da20ae59a4ad398342d0063bcafb95f830de61b882a149220d40a3c8221068202846f4a5d164123ce4e54b5916b62d6e52ac55992a215582b58ada990e⟩,
⟨2882,0x34d80f907403541820ba05b82c01520a004d824410e040,26,0xa6196af2a98480c96f121e25fe4e58a2693f6239c2d60c4418e730ae6140c38986f30dc3f688f396b22d6e52ac8001052⟩,
⟨2986,0x1b2212584601f20e006a82a412206002b8100032005,28,0x2a1253605ac0fd8311461cca688b4220a4276009d8c3710844a885598aac2b6a2b58c871914200064606fa8e3b272a3638b5b14ab⟩,
⟨1709,0xd91892c1f20e006a83241820a904881c40ae040,31,0x28a835689da1a083db867c968032284b0c961084221ea3da83748f712bee57e014791892c8231f48f393951b1e36406c716b22d6e6498a6916b6⟩,
⟨2991,0x36fdb23ce8892c2300e806d03201820b8054824410e07102c015c032005,32,0x1f5a4a509d7184330a0311cc39186e00c201ac4ed0fdd18d004ec16c0ecf186a6450771190e272a0cc42f58d82322c64646c80d8e2f8264b4c931000⟩,
⟨894,0x33a024b0bf05302300f907403541900c104c024410e07f03e81c40b005702000dc032005,47,0x27bc1bf0cfc199e3db8659912a204c55645a1007a186e30d4130039c027614382d019191b200400c400f772bf02cd4c3816b2162e2d607da983430de610cc39186e20004a88c441871201c56d4b5b0d8e23ce4e54a558078⟩,
⟨3247,0xd37674046017e0b803041780a905002000fe071035814007c036,5,0xf2d12de2c1c4ce091c⟩,
⟨322,0x1babd36e74049610107c83801900c1035015c032005,6,0xa11918186a6450c8c8d90⟩,
⟨322,0x6c8c49611807c8354182098048821c0e205802b8100032005,50,0x4ec8b42028432bc1bf0b171ed43dc45ac0d362bee57e07bb8fb51f542cd4c441843306861ccc38187130e461bcc37100e254456d45d7900023ce4e54c8b19191b203638b590f101b0452aca6916b62f9c6020c14992d324c1ab403c0d8b⟩,
⟨322,0x364624b08c03e41aa0c104c02440e205802b8100032005,37,0xf931eb24a5064993ae19f8311c02f01be00c22768634013b05b0614c61a8ed51f003e780a106ad066217ac8f393951b046458c8c8d901b1c5ac86c594ab00f05f04c969926⟩,
⟨894,0xd1f674049614c08c03300fe07102c015c0a004d01f80dc032005,13,0x1870bf401e844a062f04c0233c34b01210a1c16802f58100⟩,
⟨894,0xdd5ea6f47d9d012584601f20f007403801aa0c906002a412207102c015c032005,44,0x23785820b981579258c27604ed037e15e834107b895e0196633e47bb974b1e5a4b0869b10712b00560487a96411b205ac8b5b97ce305264b4c371873313261c8c7f1871201c56d47ce94ab2d6c36388f39395⟩,
⟨126,0x92c2300f9078035413006002b8100032005,72,0x2b4e46ecabe9701136c2fec8868683059007e828585250a56097c8138764196633e46238fad21ba01780df006100d627604ed0c6802760b6061a837e308663a8c3d187230dc6450800100e15583e7477195b515ac2dc45b801422f8264b477e14d2324c2ea8112807e066217ac8f393951b046458c8c8d901b1c5ac8b5b0d8b003a0400a558078⟩,
⟨549,0x6c8849611807c835413006002b8100032005,42,0x37e93f527ec1a0c285852b04be439c05609d805a857d02d0042515662ab037099050ebc56d456b1907321c6450c8c0baa1bea38ec19885eb23ce4e546c716b22d6c362c08016b72956533803f0078⟩,
⟨894,0x4001f20d506482c015208a,4,0x51e5904b5b16b7⟩,
⟨2986,0x1fe0f907a03c81820b7054829812c036,3,0x61fc4e494a0⟩,
⟨2991,0xd9184001f20f407903a01b40d806082dc1600a90530258114036,7,0x26f48da987f31ca5300ac994ab⟩,
⟨3247,0x6c8c4620f907903a016e0b0054825810e036,7,0x5c20abd10f0138861cca5590dd⟩,
⟨2991,0x36479d112584601f20f106a830415208702b8100032005,47,0xfec02500351966471c5ab970628c855e8a6a0caf2c282ebc285852b0610097c38a0b4e21ce43744ea013b0b680b6061a9914321c0cc42f5990b322c64646c816b22d6c0400b5b94ab299c64b4c93037e2be836388f39395⟩,
⟨3300,0x6dfb647ac8d3683e41e80f207883201880c105802a412c08a043811406c02400a0044010005,20,0x29a855e8657899c1d9e39e8b8411c7196606d001a8c3532286458c8c94ab299c64b4c9315f4⟩,
⟨172,0x24b08c03e41aa0c104c024010e06002b8100032005,50,0x37e93f527ec621c4ec87d119c8585001389c301281a0c317850b0a56097c16a05a0084a0c2005606e1320a1d78ada9907175e0cc42f58d902d643c40b5b0d821b16220808016b729565338c969926044a0df8afa007e00f036388f39395⟩,
⟨172,0x12584601f20d5060826012006002b8100032005,27,0x2750c839164320a3de809d990430de60b861a8f821f063df87cf00ac06fc57d08f39395322c64646c80d8e2d6c533803f0078⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2499,0xdebeb235360f907883541920b705802a41140870120064022005,17,0x157923785604c37169b01660df88dc10d921ea5904b5916b62d6e52aca6710dd⟩,
⟨172,0x92c2300f906a826012006002b8100032005,54,0xb3d91bc1cf406d05fd8027012818bc2858cb304be00d42da0c351386276016a19140b401e182128ecf15581b84c828f9d1dc61d78ada8ad6320e2dc45b800ac066217ac8f39395322c64646c80d8e1e205ad86c101002d6e52aca67007e00f064b4c930225⟩,
⟨2499,0x364624b08c03e41e20d506082a412208702b8100032005,14,0xc380b57201c4a88ada8baf23ce4e546c716b22d6c52aca6715f4⟩,
⟨2499,0x1b2312584601f20f106a830415209102b8100032005,14,0x94a0b4e30a662187c98f801efc270cafa11e7272a3638b5914ab⟩,
⟨2991,0x7c83c41aa0c905802a4122087,5,0x10f5258a5904b5914ce⟩,
⟨126,0x49611807c835413006002b8100032005,57,0x167b23785840abc8cb3136c0128341862f0a16097c184076421ba3eb44ec006d027616d016c0c35175e610cc3d187230dc6450800100e15583e74ada8ad616e22dc04e180ac2f8264b4c930225299c01f8a5596b7066217ac8f39395322c64646c80d8e2d645ad803c0100⟩,
⟨172,0x6c8758c24b08c03e01e00e806a8324130090043815c032005,35,0x45c0884960419f632d42498d36086a01382410eb901600b502d304250dc21d7819885eb23ce4e548048ee4320a641cc4d1492156656d456b190e1b1c01e0c8a1918⟩,
⟨549,0x6c841fc0f807802000d405902b813c07c019,10,0x58118291a163dc4c968eb91e8035d86b985bf⟩,
⟨2499,0x19fc11086681e80d506082fc1780ba05c02dc16009b044021c06e028,8,0x25fe4e583fa13f6239c29688f396b2⟩,
⟨3300,0x37afb7ed9088741ec0f007402d810007f03501600ae04f01f00e006e016,15,0x51ac74707bd1d8830486850ef209e62bd028409ef14543410bd21829⟩,
⟨3300,0x1bd7dbf6bc843a0fe07c03d81e00e807002d810006a03001600ae04f01f00e006e016,12,0x1cfc37906ca0a8114523d0077c0f7119c860546c10e3f⟩,
⟨549,0x1af2cfe088443a1f607f03e01e80f007403801aa0c105f82f01740b8058026c11008704001a80c005702780dc050019,27,0x29f873f18111bc8609457c8af4145434107a00ef81ee064b46721556138614382d00d8f1e205ad86c1192330a0089458b8e3f⟩,
⟨172,0x6c8849611807803a01aa0c9060826010e06002b8100032005,57,0x121e241a4e58a26973027ec473896309d813b40894b5c16f92ba62d6067d8f771f6a3ea882d8b57254402b0c1a185031fe638cc38186f30dc5248c878fda156656d456b0ee4321c6450c8c0db21c7635dcb5908821c7e362c03f11bd202852a8b5b11e7272a36388048078⟩,
⟨549,0x1b23ce8892c2300e806a8324182098048021c0f207102b8100032005,34,0x34093f5022a0224ae407641ed42ca82e10b4e1d4229c877103310bd63608c85991632323640b5911bd2d6c479c9ca94aa1b1c402403c05a60b7e6054c969926⟩,
⟨549,0xd91892c2300e806a8324182098048021c0f207102b8100032005,7,0x1b843af1907044a479c9ca85a6⟩,
⟨2499,0x36fdb23ce887001d00da06082c015209b048822010e07902c015c080038,13,0x129430a02ca8c370b4e1fba29c87678ee2322c64646c814aa⟩,
⟨172,0x49611807803a01aa0c9060826010e06002b8100032005,39,0x3dc457c15d3162e2d605390f771f6a2d5cc1a187030de61b880712a22b6a270c11298290b7e1698c968efc1e82649805616b21e20360803f11bd202852a8b5b11e7272a36388048078⟩,
⟨172,0x24b08c03c01aa0c9060826010e06002b8100032005,40,0x1cc03a1c5408a761eee3ae80ce0ee4321c6054c8a05bf0b4c64b4c8c0f0c1e1e36c871d970c2e0652e4a5a14b31d6802b08de91e7272a35dc6c716b21e205ad86c10e3f1b1601f8a550078⟩,
⟨175,0x36439d008c03e01e40f004c02400d40570248064010005,13,0xaf18cc64b475c8f400b4c0118212875e1b0416d0c829907⟩,
⟨3300,0x6a41f00f007003541820bc05d02e016e0b0050026c122040,21,0x1203243c4f7497f93962df24fd88e715d316b02d5cc7f188830ae6140c38187130de61b88f396b2⟩,
⟨175,0x6c8758c24b08c03e01e00d5064030413008702b8100032005,43,0x5ef01658022036432d469b03a40f1a44a889611191d68417c812115f19c8414859992a2200002bc86e8ab313b256d456b013b0b680b60772190e186e6450c8c1395066217ac6c716b61b160400a550078⟩,
⟨3464,0x3757af4d63e74449611807c03c0190079038815c032005,23,0x3c0464a852313b433f002f010502760b602e101be186a35fcc8703310bd664646c805a60b7e5f04c0a992d⟩,
⟨3695,0x674023009804802280ae038,3,0x1b843af1907⟩,
⟨4012,0xd9186a41b40c105d02e01600a0048822010e07902c015c080038,20,0x1ee22be0ae98b1714e43ddc5ac0fb516ae6220c21983430e061c4c39186f30dc60a4c969926⟩,
⟨4180,0xdd5ebd358e24b08c01e40e206802b8124032005,18,0x64a8f0119f8148c4ed01be00bc041409d82d8066217ac2d305bf2f821708c0a992d⟩,
⟨4205,0x1b50d91e9b03500b0054822010e079034015c06e019,18,0x27887bd0fea1feca27898c1cf42a2053f0a290a1c22082d305bf2f486054c969926⟩,
⟨172,0x12584601e00d5060826010e06002b8100032005,66,0x975122928b24c0089007f520c4276483691192254610cc1a1889310c62405ac8b41204829c87678ab31dc830d482a15c82d703da82e10eb4201c3eb095110001cde56d456b0d88302a64b42df85a61b0e3bf0c930df11c7602bc05611e7272a64646c80d8e1e205ad86c108821c7e36cc6c58d772d6401f8a550078⟩,
⟨175,0x24b08c03e01c00da06082e010c06002b8100032005,32,0x82a01ec94a0764169c2d6c2e005bf0b4c2b54c8c0f413208614cc4319141bea3b547bf8f831f003df87cf03310bd6479c9ca990b322c64646c80d8e⟩,
⟨3464,0x37afb7cd90eb184962240fd07d83901b607c03c41b00d50648304152090043815c0800360120080032005,51,0x26d8b5e88c20d06442c5ad83d8078e45c4ad2824717f659a404b00b219f65a0065a804e2c7258dc69b10ea1b1e5ac8a5a91bd2d6c479c9ca94aa1b1c402455995b515ac276816a03310bd602c02129905320e64387670ee421ba2764c8a1918⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3464,0xd90eb1849611807c03c41aa0c9060826012008702b8100032005,55,0x58c00fd15f624be4fd45ac09c80dfa4fd8341850b0a56097c6d88d8821ba64b416a09d91e803c30212989931d46378c3d05a00b4c1e18c82987030e461b8737875e320e52c4c87191432300cc42f58d821b16007408014b5237a5ad88f39395295436388048078⟩,
⟨3464,0x12584601aa0c9060826012006002b8100032005,52,0x6b24fd4212868100de01ec08a8089008c32cc3b211d030e661b85958b4e21dc170076799141dc4643873785bf0b4c64986f88e3b1b1046f419885eb23ce4e54c84190b322c64646c80d8e1e205ad86c10e3f020002b005794aa00f001f86c596b2⟩,
⟨4205,0x3643ac612584601f00f106a8320182098048015c032005,40,0x238e5ad473c81b417f632d4013804a012864b4a678ece0c5e3d00786050b084a1698184025f320a39bc3af19070b680b60772190e186e6450c8c03310bd6479c9ca8d822d6c0400a550078⟩,
⟨3464,0x92c2300d5060826012006002b8100032005,38,0xc4507140eb863d44ea026b028204ec16c05c0186a3b88c870e6f0b4c64986f88e3b20da362019885eb23ce4e54c859916323236406c70e3f020002b005794aa00f001f86c596b2⟩,
⟨4205,0x69b04960f107003681920c105802a4122087,9,0xfaa30e04a88ada94b1321c4e5480012c5⟩,
⟨2499,0x24b07c03c41aa0c90608260122087030015c080019,23,0x270c95a05bf0b4c361c6f88e3b3230645083691bd296a479c9ca8d8e2d643c40b5b0d821b1652a88000078⟩,
⟨321,0x67444960f807883801aa0c806082a4110087030015c032005,22,0xc78986f02823f74a6699260b8038ecc8c0ecf186a6450771190e322c64646c80d8e1e205ad86c114aa⟩,
⟨1472,0x35359d012584601e40f106d03201820b8048822010e05702000a0032005,13,0xfba16b663b0c4398410fa2276809d8c3732283638ada92a2⟩,
⟨172,0x49611806a830413006002b8100032005,27,0x3eb080705bf0b4c53346f88e3b3230170095115b50282270c8000d88015802bca5511e7272a3638b5916b61b16220803c007e⟩,
⟨175,0xd91ea6f3a024b0d484601f00f006c03541920a9048821c0f206a02b8064018005,42,0x776891528845820a278d091cf4399c53f035e1452048c4ed0cb319f22a109610d3620e243fcc4c987330e436407678f100b4c16fcc0416b81ed417087508d82302a64b475f991832486498a5c96b6⟩,
⟨175,0x3647af4d36e8fb3a024b08c03e01e00d806a82a412207902b8064018005,32,0xec84a740918a8413b0556486e915f015e52e461a8f6a20a817087508ebf1b0464646c80d8e2d6c3b8cc8c1914324816982df9815325a64988000f9d⟩,
⟨321,0x1a3ece8092c2300f1074035419209803c815c032005,17,0x9d821ba048c86b0760258a3638b5916b600f03e746c38d8b1cde16988f39395⟩,
⟨126,0x24b08c035413006002b8100032005,46,0x821076413b009ac036813b05b030d40a094cd015e5f041ce0e6f325a16fc2d30d87324c37c471d991832282ab07ce95b515ac2dc45b800ac00fc0cc42f591e7272a6458c8c8d901b1c5ad803c0db31b1635dcb590100⟩,
⟨172,0x1258460190098048015c082019,12,0x186a64382c30e6f0e4e479c9ca990b322c64646c805a5⟩,
⟨175,0xce8892c2300f90780354130087030015c032005,42,0x358faa2f8231a0c38192d1df83f74a6919260e641d9071d858605b064607678c3532283b88c871395066217acc859916323236406c716b21e205ad86c114ab1b62400005616410b5e362c03f0078⟩,
⟨175,0x92c2300f90780354130087030015c032005,42,0xabe8f7129a82eec7bb86c912d632bc77e14d2324c38ecbd619180cfa27642958c37186a048424f8b7c0e6a02bc05601162c8236c42d791e7272a64646c80d8e2d6c362c03c010017b0169403f16b7⟩,
⟨175,0x49611807c83c01aa098030015c032005,28,0x1eee0df82c00c352f601618c83992d12981630c828efc324c64106fa8f831f3c02bc8f3939532166458c8c8d901b1c362c03c007e⟩,
⟨321,0x674449611807c8354130087030015c032005,25,0x192d2f8264980368e3b0b580b60c8c0c353228643819885eb32323640b5914ce015e01e06d880ac2c8216bc6c5807e⟩,
⟨862,0xdd5899849623010e86403180f907a03c81e20c405b82c01520a004e024411c088,15,0x3d70a6a0f4f2af25a008de12d2259a4490895112c23ce4e54a5594ce⟩,
⟨321,0x49611807c8354130087030015c032005,63,0x3e7c96694f92cf658708de157a2af226d81af192603f438ec86e984330686244c3d191813b22768295987330e461bcc3710230cd630dc61a8121093e4038341862f16f81cd4ada8141200002b008b16142c8236c42d791e7272a363cc8c8d901b1c5ad86c5801d0200169403f16b7295653380578078⟩,
⟨175,0x24b08c03e41aa098030015c032005,37,0x6db06fc275061a82ef2f6016181359907325a1630c829926320861bc6fa8f821f063df87cf0141015e52ac8f3939532166458c8c8d901b1c5ad86c5807802002f602d2807e⟩,
⟨321,0x24b08c0354130087030015c032005,71,0xdc474c88a1224c48c8776911b23785880747170b03f460d07d110dd30de61b8c8789d90a56405087614bc204619ac55983080242127c61b8ece0d0618bc1ce0e6f2b6a2b582c981430bae52b0772190e322864b4c8c0f401be23c3008b16b12c2836186d885af066217ac8f393951b043638b5b0078003a38fc6c5810017b0169403f00af⟩,
⟨126,0x12584601aa098030015c032005,10,0x8b05750b7e361c7a08df5028202bc03f0d8b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨175,0x6c8c4960f9078035419209802b8100030005,50,0xb1a8cb319f2333c4f7891d119e237044500e21ed43dc469b07dc0a7e1094afb95f81eee43d4356837e2c82479c6c716b21b1614c02f593950ad06420c85855a32286438c041829325a6498a6900782d6c2dc0c83856a322c64646c80efc⟩,
⟨321,0x6c8c4960f9078035413009002b8100030005,54,0x4818eed1eee46f0ac60e7a099a06d00810bfb058e302c6d8848a01e001c829f842523ce3638b59056832101568c880ab40acc14c02f5939532163b3c78817c1301064b4c9316b72956534803c16b618d030d4057990e1dc4641c2b519163232364077e0d82⟩,
⟨175,0x364624b07c83c01aa09802b8100030005,58,0x57b81bc1d2e300858b8e6716b0070c69b0fb51ed43dc47d51888308660d0afb95f81eee61c0c38987230de61b8595100e0ac2157c0a08c68186a02bc77e11e7272a3608c840d8e2d6415682b3190b321c3b88be09829325a6498a5594d200f05ad85b819070ad46458c8c8d90⟩,
⟨321,0xda86c8f5399fece8e5d83500f907402c0152087,7,0x137826690d41fba64b4c9314ab⟩,
⟨862,0xda86c8f591a9b10e83e41ee0f407883a01880c105b82a41140580280124010005,11,0x6c81650cb31d1e471cabd15792f8264b4c9314ab⟩,
⟨1452,0x92c43a0f707883441900c105e82a4142098044015c030006,26,0xb0e171f2d0807e8995124b20521590a6a91ba27a6159ca7911e7272a363c6c7055a0acc642cc8b19191b20641c2b51891⟩,
⟨1472,0x6d4364624b07c83dc1e80f107403441900c4054828413009404401600ae04001c00dc030005,49,0x4d709f414500538b170d024b705b393f50b5855141af0d3623ce0074c8a17a4325a6498a55986e30de6220c38814132202ad02b305300bd64e542ad056832103638afa0f2d00e40fd42b08b703216645861a990e320e15a8c8c8d90⟩,
⟨1474,0xda86c8f591a9b11808743e010007b83c81e20e806802e816008a02c0124022005,12,0x5943a3c24381b22e3e32cca9591d22f8264b4c930072⟩,
⟨1709,0x92c43a0f7078830417a0b604c02240ae018,20,0x2aaa5c7ca8b124b29aa159ca790d8f1b1c1598c8599070ad463788040ffe0ab46458c8c8d90⟩,
⟨1709,0xda86c8c49622110e83dc1e80f106082e016c0a904c02501120570248060022005,20,0x14e137896e06ad0ab4641c2b51910156814c02f59395325a6498aa2856632166458c8c8d90⟩,
⟨175,0x1b2312583e41aa09802b8100030005,63,0x29c26c92dc0b8016b0356954513a80d7869b05c200e40fd42b09614260a36c4a6a0b572b1830d41bf15f4015e2dc08f396b2003a6450c87192d324c5adca55986e30de61ccc6d1870028253487678ee21e205ad86c119101568159829805eb272a641c2b5055a0ad06420c85991600f03638c8c8d90⟩,
⟨862,0xcd1e5d849621d0e4068028011007c83dc1aa0d1064826012008702b8104060005,37,0x11772c4c59f8abc90210d02275058b83d107ce1ae036780a224e6109439385eb1b1e642cc8b19191b205ac86c5990730b862f05ec10091eee5d2c1bf00781b1c479c9ca8d36⟩,
⟨1452,0x6c8f5e99a3cbb092c46021d0e406801f20d5064826010e07102b8104074005,49,0x88a115e234848e8af41a1634106598cf9258441c41af0f711a6c5d2c7968f771fec56041bf10092c82479c9ca8d8e2d643b3c7710f101b046460c8a190e2ec65ec0c041829325a6498b5b94ab29a401e0b5b092e322c64646c81907⟩,
⟨209,0x6f5f2ec24b04c02400e206802b8124082005,7,0x344212872732166458c8c8d90⟩,
⟨1472,0x6eaf591a9b07f034419a09104001c40d0030,4,0x19f224389648d36⟩,
⟨1472,0xd91eb233a221d10007e03200f907803801b00d506002e81600a904d82441100870390124082030,32,0x2c2046ecabc89d40d701d907d685c019662404af00f712e963ddca61811b23ce5ac8c8a190e2f6064b4c9316b729565348b5b0c681dc46458c8c8efc⟩,
⟨884,0x6d436479d111088743f00f907a03a01a20ba054825012208804381c40b00570248104074005,29,0x37403f43da886f01c31d1e39d46010c1200ec027c0de006b1a6c00748138cf9037c31a0771191632323608be0992d324c3640c8a190e⟩,
⟨1474,0xdebeb233fd9d110e87301b80d0067831017c0ba05802a412c09104682281100870388130082005,19,0x32b4776962506e2058492581fa114053548dd122119666458c8c801d3228643881383a4⟩,
⟨209,0x3647af412583e41e00d504c015c030005,79,0x51fc74781fa19e6300860901bb0b844e949d2132a0ac8487488d8fad06e8409c67c81be2c285abc9828db10b80157c0688c68186a16b04970efc23ce5ac86c5801d32286438be0992d324c5adcc3998a630dc6284c37984330cc6264c3918e731fc61c40a094d21d9e3b8878816b61b04644055a05660a6017ac9ca99070ad415682b419083216645803c0d8e323236405ec00af⟩,
⟨862,0x6c8f5e99a3cbb092c46021d0e406801f20d5064826012008702b8104060005,26,0x1af0ff62b024024b2096b21d9e3b88c8b19191b203c406c1191832286438c8397632f6064b4c9316b72956534803c16b6⟩,
⟨417,0xd91ebd334797612583e41e20d505d026012008702b8104074005,43,0x3dc40d097382e6e3ddc8e90290196601c85bb0c3506bc11c4212872723ce4e54c859914321c5d8cc96992630dc61ccc33189930e40504a690ecf1dc43c40b5b0d8232202ad0c8b190700f03638c8c8d90⟩,
⟨656,0x36a1b2313f092c3f00f907a03c81e20da06c03301740a9044015c09e041,24,0x1a143a3c581157a13ea55644ed0d041edc3dc47b50f2d2e705cdc7bb94c30236479c9ca8d8e305264b4c9314d2⟩,
⟨862,0x34dd9d110e83e41ee0f407883a01ac0ce06403101740b705802a412208a044021c06e006,12,0x204a53540fd161c29f246f0528957a2af24374a559891⟩,
⟨884,0x3647a6ece888743e010007f83ec1f20f707903c41740b00548244114087,10,0x83094d5237453e4b8415312e425cd0aed94d2⟩,
⟨884,0x36479d112588743e010007c83dc1e40f106d03441740b6054824411008702c015c08c006,34,0x81294d503f453f429595310a105c7cb1790de1a08569caaa8f7106e84b48aac91e7272a363cc8b19191b1c64b4c9314d231bc63a867c92cd1b206450c870f2d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨862,0x6c8f3a224b11808743e010007c83d01e40f106d03441900c405d02a412208804381600ae006,29,0xf6a1edc5c544ed0f7123780d78abe957906e853508f393951b1e64586c7192629565348965968017fc33e49669914186a6438c8c8d90⟩,
⟨656,0x6c8f3a224b11808743f01f007c83c41aa0d105d02a4122088043815c082005,55,0x147828404ba1454278c744155913b439e868212d215d446f07b895a71ed45a6cb9c173706bc01d8039806d2c2836c41480bfe19f25a0096592cd23ce4e54b59001d32283b3c77119161e203608be0992d324c5adca5594d22d6c63a861a8baf1b1c6438c8c8d90⟩,
⟨862,0x3647a6ece888c043a1f00c806302000f907a03c81e20d005d02c01520a104d8244110087,14,0x88d9226204a3e7ca6a94f92e105c7c8e9152b2a5453508f394d2⟩,
⟨884,0x33a2266125887432018c0bf03e81a00cc05d028412208804382000fe06702c815c08203a,18,0x45b8f9f11144874469111b15ee409c685168019f859a48f39395322c64646c80d8e⟩,
⟨1452,0x1e80f107403941aa0cd05c02c015208a,3,0x46f0b3d9610⟩,
⟨884,0x6c8c4960f907b83c41aa098048815c030005,89,0x66006a014b4288806f00e62c0828402ca1a14341061d8cfc03640dd0b348cb30b583008747957a2af23cb4c8a177d2f8260a4a558c35175e64387bb8f712b4e5ce0c7509da13a81b6c3b20bd82f6064b45750f6a2e6e0d787d696b20520639cc38855f23ce6368c38184330e460d0c37987330dc0504a690ecf1dc43c406c11910156814c02f5856832105adcc83856a0acc642c2ad00782d6c3638c8b19191b204e54c9300af⟩,
⟨209,0x1b23d7a092c1f20d504c015c030005,63,0x4f9c4d41025223648982b209b606e843744ea06db2e700d783b20fad0520157c0d080d117b002bcc6d18e7308660d0c40187a30e661c0c38987230de61b80a094d22d6e479c6c716b200f015a0c84055a32202ad02b305300bd64e54c858ecf1dc4641c2b519163232364078816b61b045ec0c969926⟩,
⟨321,0x1babd3767441820bd03880e8022005,6,0x708f6a11345720578992d⟩,
⟨417,0x1b50d91ea733fd9d10d403a01700b0054821c022005,9,0xa709bc30d486a0fdd21dc6438c969926⟩,
⟨656,0x6d43647a40cd1892c35210006d02f01740b803c81c40ae05002000c0022005,32,0x147224484ea0f712a12543c46183c501441a043b20b6727ea2d5cc858d8e321a5d8cc04192d324c2dc07508ee2320e6458c8c8d901b0461c0c441871⟩,
⟨862,0x1e80ec07403941aa0c905c02c015208a,2,0xb0411bc⟩,
⟨884,0x1b50d91eb235361d00e403c81e00e807203801b00c9048022010e06d,8,0x196645d08980ccd221639e8b840efc⟩,
⟨884,0xda86c8f591a9b0e807201e00e807003601aa0c905c02c0152090045022010e06d,6,0xb0411bc2d6a0dd0b5b0eed⟩,
⟨1472,0xd9183c00f206a02b8124022005,2,0x62680f0⟩,
⟨656,0x1b23d20668c4960f007403801b00d505e02e815209004381e40ae05002000c0022005,34,0x1ba09161eee0a40c57189930e406848f393951b1c5ac8c8819141d9e3c40b5b1808325a6498a550b701d423bf06c11009186a17007711916321c641cc8c8d90⟩,
⟨321,0x6c8c4960f006a826012007902b8100030005,39,0x43fc69b1873052043b8a5c8c350b80050429f8efc1b1c156855a05660a6017ac9ca990e1d9e3b8878816b61b0464986c38d8b29542dc0c83856a00f010942b4190832166458c8c8d90⟩,
⟨656,0x4780b205701f008003e00e,3,0xea82930d73⟩,
⟨884,0x66e84961b607b030417a0b7053026010e018,4,0xac8433c9e9954e⟩,
⟨1472,0x24b0e004782000bc05c0260120057027810006e018,18,0x1d68b17079e1a045b393f5321636383b20547321e64345b819070ad46458c8c8d90⟩,
⟨1474,0x37579a406082f413004d0100060018005,10,0x7b515c80cc00d40082053927a62bc4bbe992d⟩,
⟨1472,0xdd5892c4421fa0e004001e20d5068832413009002b8100030005,44,0x2d70569c8ea95682cd24e704ea09da0ac817005b393f50b84025867c9680196658e4b1b91e7272a3638b59056632286438bc2192d084a15a0c84190b0ec8151ca550078321e64345b819070ad46458c8c8d90⟩,
⟨1474,0xd9181e40d40570280124022005,5,0x61189a01c86370d82⟩,
⟨1472,0x6c8c4960d5068826012007902b8100030005,100,0xec80eb490193d326082c48340856422e20efc6ed9029205c0f9c5700ae42434492ca8488a6030c22b045b88c31114302c86e88d0147055644ed0d041e4e59a47b88f6a2d385694afb15f51eee33e4b400cb30b8058e4b1b9009186a170869b16b2321a6450c8717842faa6088c14992d324c361c6c598ea30dc60d0c2b986f313261c8c441871034253340a084250ad06420a550b701d9e3b8878816b61b04644055a05660a6017ac9ca990b320e15a82ad191600f03638c8c8d90⟩,
⟨321,0x364624b06a826012007902b8100030005,54,0x6278f711eee54a48e901c4196603b46268c6e186a43fc2e018da30e661c0c3701a1299a050421291e71b1c15a0c84055a32202ad02b305300bd64e54c859914321c3b3c7710f102d6c3608be09815325a64986c38d8b29542dc0c83856a322c64646c80078⟩,
⟨1472,0x6d43647a9b06882440f2071034015c092005,17,0x15f1d0e32cc73a92c9180401d867c81bc00d606f86268d902f8264b4c930d36⟩,
⟨1472,0x36479d107c03c01c00d506882e81600a9050026c12208703c815c080005,39,0x27bc6858f7113a8574c58b8ce416b0415cc1a0f7719f261bcc370b2b258643b880a11bd186a17008f39914321c3b3c78816b6305264b4c9314aa16e03a8477e0ee2322c64646c80d82⟩,
⟨1472,0x6c8c4960f8078035413007902b8100030005,42,0x5180c4d13a830d47bb8aa721dc151cc380fae1f5417006c716b21b1614c02f5855a0acc6438c87990d1d9e3b8878816b61b0452a82af807823ce4e54c84056102822dc0c83856a32166458c8c8d90⟩,
⟨321,0x364624b07c035413007902b8100030005,37,0xf71189e31b8afb0f77186a2ca882a94cd0b8015842af814116e0479c9ca8d8232103638b5916b600f015682b3190b321c3b88c83856a322c64646c81815325a64986c38d8b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1472,0x1b2312583c01aa09803c815c082018,40,0x1f5443d806694b920121c9c3b20c350a7431344970ea117722e3077e0d821b1c5ac8b5b00780a6017ac9ca855a0acc642cc870ee2320e15a8c8b19191b205ec0c04192d324c361c6c58a98⟩,
⟨1474,0x1b2312583c41d00d1054826012007902b8104030005,60,0x2a623bb4c6e9516087a196c8dc08c3111414b403b10dd07920f1c12600962ab233e4659963f2c7258dc61a80a20b8434d88f38d8e0ab42ad02b3190d1dc46450c8717630da02f607bb8f71178214e823884250ad0642029805eb272a641c2b517b0325a2a60393990b322c64646c81926⟩,
⟨417,0x364624b06a826012007902b8104030005,55,0x325467e155901a052786268b76034230d4c3991c131ba54b82e10f7117822f00368053a08e2109439391e71b1c15a0c84055a321c644055a05660a6017ac9ca990b1d9e3b88c83856a322c64646c80f101b045ec0c9699261b0e362c5ec0a98299a1700b5b0078⟩,
⟨1474,0x1b23d3683c41a209103c81a80ae005,16,0x3782ff86268c6e19f230d496692c51a6c3608c8c8d9032285f04c969926⟩,
⟨1709,0xda86c8f5e9ac707883601aa0d006482e81600a90488228110087,21,0x14412c10568c919144d2e10446c87711ba21bc40acc4c989530e6611086b0fbb20e45ac8a6696b6⟩,
⟨1888,0x5e00fe079034015c092041,2,0x6278bc1⟩,
⟨209,0x92c2300d504c01800ae005,60,0x2b7c5ce4b0a94af2e1043c8832187331b46374c79952e2a5a3dc43b016b816f631346370c350d5a17082af81a1299a17000a08d871be20344c0a992d324c38ecc8c0ecf32283b88c8719070acc15682b5007e1b66479c9ca8d773210642cc8b19191b203638b590f102d6c36086c58078⟩,
⟨321,0x6df369db2107c83c01c00d806b03541a20c906082dc1600a9048022810e036,30,0x98089c525d64738b3794f525004424847835e22ee5820abd15792b0262bcc4d187230de61b88b191b821d8402486e96b22d6c52a8b5b94ba⟩,
⟨321,0x674449611807c83c01c00d806a83441920c105482400c205701b0080032014,47,0x5fb82ff85272ec017c412f825604ce11d856a82fc084864103748f8302823b3877c0f0f0de457e07bb837e29745adc2f591e7272a36086c799063210642c6c716b22d6c16f8771191b32306450c8709d4322c64646c80d36⟩,
⟨417,0x38019a08003a01b40c105f02dc1600a904d821c080036,7,0x422c9cb06fd27a62d9c5a714aa⟩,
⟨1472,0x67441fc0f807803800f006102c015c0a0020,16,0xdf035e07238f712fe264b475c8f401dc46458c8c8d9032366460c8a190e⟩,
⟨1709,0x33a21c008c04001f00f007403801b40b0054828413608804381840ae0500200080032005,25,0x3fb022a02902d305c00cd64e58ab413ef03426140c37115f3216040086e89d4024216f85a714aa16e06458c8c8d90⟩,
⟨2305,0x6dfb5e99d1074832415206a0308080032014,13,0x4a5325a3914b850ec91d7452d0a598eb432366460c8a190e⟩,
⟨1709,0xce884602000f807803a01c00d506482c015209b04381840ae0500200080032005,13,0x6ad16562d38b5911bd2d6c479ca550b70322c64646c81009⟩,
⟨2499,0x33a21c808083e01e00e807003601a20c9060822010e07803081600ae020,20,0x1fde33e46598d0319901be03808f6a2fe257e4c9685c01e803640c8d99183228643869b0f77⟩,
⟨1709,0xce884601f00f007403801b00d506883241600a904d821c0c20570200080032005,35,0x364c7510ef8302264b4bf697f10df0149c294049f0b4c270c7bb86ad313446e080490dd23ce36080800ee216e0646cc8c1914321c275009085be322c64646c80d36⟩,
⟨321,0x36459d112584601e00d5068832413009002b8100032005,49,0xeb908ec169812c80ad01602b541778424320861bc7c10f831efc1ab448081411b14479c9ca99063210363878816b61b04362c0800ee229542dc003c191b32306450c870db91aee5ac84ea01210e98642c2df00d1322c64646c80d36⟩,
⟨2499,0x4001f20f407903a01b40d806082dc1600a90530258114036,7,0x26f4c7291b530fe564caba14aa⟩,
⟨2934,0x34dd9d108003e41d00d505802a4136096044021c080036,25,0x1439284255e4aa601a1137a5350c28187a30e661bcc370b2a1fb22d3887394aa13864374b5b89d416e05ad8b5911e7⟩,
⟨3464,0x6eaf6fdac8d4d83f81e00e807003101700b005482280d406102f01600a00490230080010005,17,0xe7923763b106598f6a1c8e06c837b86f8058c0b3cbf897c11ee264b4c8d9918⟩,
⟨2848,0xce884001f20f007403801aa0b0054825811408703081780ae05002481180800360100064010005,35,0x1be0bf70b202f7c04a40338ece18e23be07878d882c28270c8738d772d643c402df0ee22954646c7889918322864386c10baa21ba5adc5b809d4322c64646c816b6⟩,
⟨4012,0x1ac708083e41e40f007003040d406102f01600ae0500248080010005,11,0x5ef40338ece2fda31c478786f80de43ddc6c10d77⟩,
⟨4180,0xd9083c81d20a903c01600ae0500248080032005,4,0x325a04a47998eb4⟩,
⟨4205,0x1e40e806402dc1600a904c0240114086,6,0x8b20f7a30de60b87c10f7e⟩,
⟨2848,0x67441f20f007403801aa0b0054825811408703081780ae05002481180800360100064010005,12,0x16403eb0b5b05be1dc42dc0c8b19191b206460c8a190e⟩,
⟨321,0x1b22ce8892c2300f006a834413009002b8100032005,39,0x64b40948f401afe2c8083690540a4e149429585a604be09b016c0c35028234d819885eb23ce4e546c716b61b1601e0080191b32306450c8709d402421d30c8585be01a26458c8c8d90⟩,
⟨4355,0xd916a6c49611807c83a01aa0d0064830416e098048015c032005,60,0x1966197ca7a82501f2e1260a1a95a701280d78a2786260be25c1854b068104ce55e8056990505f85604212190431da61bc3748f821f063e007bf15f72bf043d41bf0d8a0bd6479c9ca8d8f320c64206c716b22d6c362c08014aa00f064604ed01210e98642cc8b19191b2016f806896b7⟩,
⟨4355,0x36459d112584601f20f0074035413009002b8100032005,52,0xdfa26409fb0f590d02324cc828ef819f810946220c42187c30f02448b200a4e1494295825f04ce0b608368c3522060cc42f591e7272a36086c716b61b160400a550b7000f0646cc8c1914321c27684ea01210e98642c2df00d1322c64646c80141⟩,
⟨4355,0x1b22ce8892c2300f9078035413009002b8100032005,21,0x1054188430d477b14ba22063d206c116b600f016f8c8d9918322864383a600d132166458c8c8d90⟩,
⟨4766,0x1e40e806d03601a00c905b82c0152087,2,0x86b10dd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨4843,0x33a224b08c03e01e40f005c024010c06102b8080032005,32,0x4b211d824a0eb90b4c02b40580ad505de1090c82186f1f043e0c7bf11e7272a6418c84190b1b1c3b88c8d9918322864384ea01210b7c6458c8c8d90⟩,
⟨5220,0x67442300f807803200c20570100064014005,20,0x2523108c968eb91e80169813602d81afe30d408005be1dc46458c8c8d9032366460c8a190e⟩,
⟨321,0xd916744496118078035413009002b8100032005,31,0x4a78480946425d635f0881814113a804843a603310bd6642c6c70f102d6c36086c581000b7c034477114aa16e06458c8c8d9000f036e46bb96b2⟩,
⟨4355,0x19d112583e41d00d50688324130091030815c080021,32,0x14bc55644ed12c62b4e5604c75187330dc2d6059a07580ea41d90c8596b22d6e46f4b5b14aa231257e0afb837e00f036388f3939516e06458c8c8d90⟩,
⟨5516,0x36459d112584601f20e806a832413009102b8100032005,42,0x7ae8f4f258c5fc44ed06f80242440c6818cf92d004b0c9610d3621ea1ba4afb95f81eee46241bf0d8a23ce4e546c78d8e2d645ad86c580780b7c03445b81916323236407889918322864386c116b7⟩,
⟨5605,0x24b07c83a01aa0c105b8260122087030815c080021,36,0x29865abcaa6120325bc487897f944d272c47389fb0b580eb01d483b211e7272a642cc8b19191b205ac8a5516b730a061b8c2b986f31ce6220c38915f21ba400003c0d8e⟩,
⟨2848,0x674449611807c83c01d00d504c024410e0570248100032005,46,0x7a68f59275c3be06220c4216ec2c8029385250a56097caf294a031d461ccc37115f21ba40008f393951b043638b5916b61b1601e008005be01a22dc0c8d991832286438b5b82d8066217ac4ed09d402766458c8c8d90⟩,
⟨2848,0x1b22ce8892c2300f907803a01aa09802b8100032005,53,0xc442b4e3eb0a090f930a4e4fd894d862604be1a043aa990529406410c7698861f043e0c7c00f7e164027504ed026702760b6061a958c066217ac8f3939532163638b5916b61b1604002df00d11dc452a85b819163232364003c1918322864380a096b7⟩,
⟨2848,0xd91674449611807c83c01aa09802b8100032005,42,0x7d5006b0ea41d90be0905420000b60c968c422e063e0861a8f331dec5328a6414d129743ad05900f48066217ac8f393951b04642cc8b19191b203638b5916b600f016f8068991b32306450c870141⟩,
⟨5516,0x67444960f807803a01aa0c904c024410e06102b8100042019,60,0x1de427bca350aae22164378c0d18272e025dd41af056e2e605ae07b795560c2e569cc7518de1e9e59a44ea15592ba62c5cc370cf92d003ddc6720b58201c416c82207570eb01d483b205eb1aee363cc8596b21b166450c871000237a4050a550b70322c64646c816b623ce4e546c70078⟩,
⟨1709,0x674449611807c03c01d00d5064826012208702b8100032005,17,0x129e13a81ab4090958c272a6458c8c8d901b1c5ac8b5b00780b7c35f06c580d1⟩,
⟨1709,0x33a224b08c03e01e00e806a826012208702b8100032005,27,0x339080709d40eb01d483b2013b28c830d43569000066217ac8f3939532163638b5b0d8b01a26438a550b70322c64646c80078⟩,
⟨1709,0x19d112584601f00f0074035413009102b8100032005,25,0x116423122750a3201210eaa6410c378f821f063df835683310bd6479c9ca990b322c64646c80d8e2d6c01e02df00d1⟩,
⟨5516,0x6c8b3a224b07c03a41aa0c904c024410e06102b8100032014,42,0x30b8aa71e9e27504ed16801458416c8220e4530e61d483b20eba297040507648901237a17ac8f393953216363878816b61b0416f877114aa16e06458c8c8d9000f0646cc8c1914321c36e46bb96b2⟩,
⟨5516,0xd916744496118078035413008702b8100032005,46,0xb8d924b2e0c62145aa8b580e8e5424a2e862b29aa45648310ce420a443744ea07520af215c83b2013b28c830d4ac61000272a0cc42f5990b1b1c5ac8b5b0d8b01a20400c8714aa16e06458c8c8d9000f01ab45900141⟩,
⟨321,0x6c8b3a224b08c03c01aa09802b8100032005,21,0x75528c86410a5b8f831f0256303568b2002820cc42f591e7272a642cc8b19191b205ad803c00d1⟩,
⟨2848,0x69bb3a21a807c83c41740b0054821c080036,11,0x5424a6a899028c443c8a5514ce2be82dc086e89d4⟩,
⟨2499,0x33a224b08c03e41e20d504c02400c205702000d8032014,46,0xa1c94212a9855e40d089bd29a82d6cc28187a30e661c0c37986e1640270c5a7052b21ba439c12f906d0e98642cb5916b60b7c52a8b5b94ce05b030d41bf15f416e001e06c711e7272a643819885eb13a86458c8c8d90⟩,
⟨2848,0xce8892c23010007c83a01aa098048821c0c205702000d8032014,21,0x52b04be2dd8af290000b7c2dc016c0c3506fc01e06c711e7272a643819885eb13a86458c8c8d90⟩,
⟨2499,0x674449611807c83c41aa09802b8100032005,27,0x2d3894a1853310c3e4c7c00f7e1640270c09d8c3506fc57d0a6711e7272a3638b5900d102006438a550b70322c64646c80078⟩,
⟨2848,0xce8892c1e20e806c03541920a9043815c080036,40,0x2b8053f4b5c139c2b4e4e588e7156827de50840d08b2b2b4a59a4c28168031ea63bcc37986e2c7258dcad811b821f44a788de91e7272a3638b5916b629542dc04ed10dd13a86458c8c8d90⟩,
⟨2859,0x1b4ed646a6c2900f107403541700b005482280b00500248118010005,9,0x5ac2d6a32cc73c81b2059e0b18c8d9918⟩,
⟨2934,0x49610007903c41d00d006683041780ba05c02dc1600a604f8258080036,7,0x62148e913f51324479c9ca93f6⟩,
⟨2934,0x33a224b08c03e01e20e807003601aa0a9048021c0c20570200080032005,59,0x19a07b507002bea3ddc5bb06fd27ec1a042f89905275c32cc2128c441878122469b0b2b2fe25f04c968ece1e803c3029385250a56169812f826c04ce0b6061a8b2021ba0cc42f591e7272a3608c858d8e2d6c040077114aa16e0646cc8c1914321c27684ea01210b7c6458c8c8d90⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5516,0x674449611807c03c81e20c105c024010c06102b8080032005,41,0xf6a2bea02f09fa977d06b464b404a0f400be216983408267015a6414177842432086218c378f821f063df82f591e7272a6418c84190b1b1c0400c8d9918322864384ea01210b7c6458c8c8d90⟩,
⟨2934,0x6744496118078835413009002b8100032005,30,0x13582d80b4c30d478614b5299e2dd8ac6074c066217ac6c1190b2d6c0400a550b70322c64646c8007832366460c8a190e1af8270c6c580d1⟩,
⟨1422,0x19d112584601e20e806a826010e0570200084032005,35,0x4b484ed15a71f5463a809d95f62bea61c0c370c35165440382c707520ec8479c9ca990b1b1c5ac8b5b190e29542dc0c8b19191b2035f04e18d8b01a240005bb0078⟩,
⟨1422,0xce8892c2300f1074035413008702b8100032005,54,0x8e915a5275c32cc6220c3c165601b4be0992d1d9c3d0078605250b4c097c13618ea05b061ccc370c3520ca2c804ea09da0242163819885eb23ce4e546c10d8e2d645ad808005be1dc452a85b819163232364003c191b32306450c870d7c1386362c0688b76⟩,
⟨1422,0x674449611807883a01aa09802b8100032005,57,0xc440bfe5fc4ad28f77325a3e4c7a0129b0c4c30d429385a60d0217c48c4825f04d8099c8b202ef13a827680908755320a6410c76986f1f043e0c7c00f7e0b1c17ac8f3939532163638b5916b61b1604002df00d129542dc0c8b19191b2001e0c8d9918322864384e18b76⟩,
⟨1422,0x33a224b08c03c41aa09802b8100032005,41,0xfb10ea41d90035826c2f820b602d3192d200030d47860f0f1f0452d4a6794cb1d6816385bb09c3066217ac8f393951b04642cc8b19191b203638b5916b600f004002df00d132366460c8a190e⟩,
⟨2012,0x1b23ce8892c2300f907803801aa0a9048021c0b005702000d8032005,7,0x24903ee16b616e06458c8c8d90⟩,
⟨549,0xce8892c2300e806a826012008702b8100032005,20,0x44a51907a087dc02421d3019885eb3216362c03c05be01a22dc0c8b19191b203bf00a0858e⟩,
⟨322,0x6744496118074035413009102b8100032005,11,0x1ab40a105be01a22dc0c8b19191b203bf00a0858e⟩,
⟨282,0x33a224b08c03a01aa09802b8100032005,19,0x249008d12eb044a1d300a1190b2d6c362c2df00d129542dc0c8b19191b2001e00a0858e⟩,
⟨282,0x19d112584601aa09802b8100032005,25,0xd7d14fe39142d30d931e683ad008d1815325a3bf0c9301410b1c3b3c77119163232364078816b61b0401e02df00d1⟩,
⟨321,0x1ba9ce803e41e00e807003541920b005482280c205e02b80f003a01900a0044018008,29,0x4812bee093477c0f692ec064b433417ee2fe2094037c0d361eee43d41bf16411b046458c8c8d902d6416f82c90f8332086414c83849e⟩,
⟨322,0x10007c83a01820b805b82c015209f04b021c080036,3,0x1bf44c813f6⟩,
⟨549,0x49623108003a01820b805802a413e087,4,0x27ea43c8c451873⟩,
⟨1422,0x12586a02000f907903a01820ba05c02d815209f047021c0ae036,18,0x92593f313a0524c86f1885289a5c189fa90d421e043c8c8b19191b2063a41128d8e⟩,
⟨1709,0x1ac7ce8092c380100078030417009f04801f00d406102b8124032005,14,0x7b481292b9031c49fa85c11b1c16f82c9128109121094c829907⟩,
⟨1422,0x674049610007c83c81e00e807003201820b8054827c12c090030815c08003c01b0074032005,35,0x3ff82c70fa130e06218c4386ad0cd009402449918186a64504ce09d902846458c8c8d901b1c04002df15b50b243e0cc8211e7272a0b5019885eb01281094c829907⟩,
⟨1709,0x6ea41f80e004001840bc05702800f004001d00c8050018008,6,0x7b497f10cd01be012805be⟩,
⟨1422,0x67404960f907903c01d00e006403041700a904f825812006102f015c08003c01b0074032005,25,0xc931eb233f077c04980924124024a06ad2bee3ddc2c70d82020016484ed1281093c0b5019885eb01281094c829907⟩,
⟨1789,0x1a3e0d404001f20f207402e01600a904f825810e036,18,0xa4998e4249c5c08c3d187d30f627149f914dc1ffc5134a2a115f21a843c086e89d8⟩,
⟨1789,0x1ba9d4de8f82000f907803a01c00d506682e01600a904f825811408703e01840bc057028012408c0360100064010005,24,0x2523da463891bb1b1055e4abe961429a8529cc39986f30dc1bf46c816b21e205ad86c105be2d6e3b8c4ec1918⟩,
⟨321,0x33a024b07c83c01d00e006a82e015209f04b02400c205e02b811808003c01b0074032005,44,0x87031c4bde992d2fda5fc437c0f770dfa32cc32f866804a01224c8c0c3532283b8c5560b710b1c0504c8b19191b203638b5b01000b7c2b58ada85921f0664108f3939525020b5019885eb01281094c829907⟩,
⟨176,0x92c2300f0074035413009002b8100032005,53,0xc35237a04a42e0895c1eee12042ff824d2fe21250029992d1df63d000580f0c0282025029385250a561a0c317825f04ce0b5024f05a6154a2a582128e6f066217ac6c11916323236406c716b61b1601e008005be320a1b70c838592023403448f39395⟩,
⟨321,0x33a024b0c804601f80e006082fc12208804001840ae05001b0064028008,25,0x19181e22645035689d907484fd82938a960cf21a0c317825f04d8099c6c10d8e0b7c16487c19904320a641c8f39395⟩,
⟨1422,0xce8092c2300f907403801aa0c105482440c205702000d8032005,42,0x5a109d9186a01d40a092c62b4e34d8afb95f81eee2d607d68b351f6a4a88c8c8d902d6404004ed100030e063a8c37183430de610cc39188830e24038a5595b51f066410c8299072d6c36388f39395⟩,
⟨1789,0x133092c1f20e806a83241740b705802a4122087,20,0x2e600d78ad395792e964b18ac090f506fc5904b5916b730e663a8c37100e29565ad88f39395⟩,
⟨2012,0xd4d83f81e40f007403981c00c405c02c015208a03601a80c205e02b81400920460100064010005,21,0xd1b300c391c74b97bf1ee03a380de01291d9c31c477d0f0f1b10364078805be32363c44c8c0d82⟩,
⟨2012,0x6a6c4cc24b11808742000f907803a01c00d505d02dc15206a03081780ae0490230080032005,26,0x8dd95a71966311061e07dc1dda46f0abc957a2afa5850a6a157423ce4e546c80d8e2d645ad8b5b94ab31d40b6019885eb⟩,
⟨2340,0x1ac7078038010006a03081780b00500248118040005,7,0x6f063897bd325a5fb4bf886f8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2012,0xce8092c2300f907803a01c00d505482440c205702000d8032005,59,0x46ecb0815e02af25d2c4db0cb31f5a30f069b09241eee1f7029385250d06097c13382d8186a1bf4c8c10dd322827607718aac16e21638c7f184330f461ccc38987230dc4038a5583310bd66458c8c8d901b1c5ac8b5b01000b7c2b58ada859213b440007c19904320a641c8f39395⟩,
⟨2499,0x26612588c043a1c808083f81fa0f607803a01b00d5068832417e0b805802a4122087,15,0x5440a82147022164378b80835e2e604b1883891e7272a5ad8c6996b8⟩,
⟨2882,0x19d012584601e00e807003601aa0c105482440c205702000d8032005,56,0x325a04a47a00c6f028c30d44e1991b32306450aab16f913382764ae98ce41a6c2d607da8faa16ae63f8c441899308660d0c6f187330e061c4c39186f30dc403895114aa1b04363cc8b19191b203638b5916b60b7c56d42c909da20003e0cc821905320e479c9ca87dc⟩,
⟨592,0x674049611807001840ae0500268064010005,10,0x128009b0cbe2a58317826c04ce04002df0592⟩,
⟨1787,0x6a6c4cc24b11803e01e40f007403801b40d8064824410e07803081600ae020,6,0x37d8ef41e803608c8d9918⟩,
⟨2934,0x6a6f3a026612584601f00f007403801b00d506482dc152091030815c032005,52,0x7003bb4be497c206bc5ad4bf617eb2e0c1bd47d110230cbe14ac341862f093e04542d306fb00f401bc1280d03196633e469b12c220e24a786bb8d902d6404002df0592200061b8c39989930e44038a4f15b51f066410c8299072d6c36388f39395⟩,
⟨176,0x49611807803a01aa09802b8100032005,45,0x17c105a03108c9685251de83d0012f8c6f028c0b6061a8b7632366460c8a09d81dc62ab05b88b421af81f7005803310bd63608c8b19191b205ad86c58078020016f856b15b513b41b70c838592023403448f39395⟩,
⟨2012,0x6c8753824b08803e41e40f007482a41200610240080010005,10,0x75f991800a63b90b858c37186a5328a6414ba⟩,
⟨2012,0x674049611807803a41aa098048015c032005,36,0x2e1852d0a598c3500a63bec78607dc08705f04bb18525325a097c79982d4093c16982128e6f066217ac8f393951b0464646c816b600f004002df059201a26414c838eb4⟩,
⟨2882,0x1baa07c83c81d20b0054824410e036,14,0x4ec90dd3228417cc8c14602e143ccc7a414ab29905328c3994d1⟩,
⟨4017,0xdd5e74049623111203e41c00da06082a412206102c015c080020,15,0x34d83790faa16824a886c715b520003e0cc821905320e479c9ca94ab⟩,
⟨2882,0xce8092c1f20f207803a41c00da05482440c205702000d8032005,30,0x6210ef60252646061a991415583ec4c968b422e065328a6414d129743608c8c8d901b1c16f856b15b50b243e0cc821905320e479c9ca8eb4⟩,
⟨1788,0x353626612583c01cc0e4070034419209103081600ae020,5,0x6fc2e143bdcc8c0d82⟩,
⟨1788,0xce8092c1e40f007483801920c105482440c205802b810006c020,28,0x2a1253705ac10621fc0276455999140df83ee0c3994b4296652e08de8d8e15ac56d44ed10001f066410c82990723ce4e54a5512a2⟩,
⟨4017,0x1a6dce804601f00f207803a41900a9030815c032005,13,0xc4220a83bd0c8d8146323030d4c8a0d82323236402df0592⟩,
⟨1788,0xce8092c2300f007483801aa0c105482440c205702000d8032005,37,0x171d139e5c04c3d188516b05424a2a14dc0fea41883fd8ce420a443744ec8ab31f621bf095114aa1b1c22082df0ad62b6a16488000f8332086414c8391e7272a2d08b5b16b2⟩,
⟨4180,0x35e824b08c03c01aa09802b8100032005,34,0x72284a51e1864b4b86170a1dee646ca5a14b332303ec4c8a0aac0df82d083ee0eb401603608b5916b61b1601e00800ad62b6a1b70c838592023403448f39395⟩,
⟨4843,0x33a024b08c03e41e20e807003541820b805481840ae04001b0064022005,37,0x171f2e0c548c2d60cb304a0122461a991431ba2764a6a022502840df8afa16b7323236406c716b61f066410c82990723ce4e5434182670a56097c16a03310bd6164808005be⟩,
⟨1473,0x12584601e20e806a830413009002b8100032005,49,0x10d430e04c00c4392ea0b820894afa96b81bb63da85fd83500178009cbbe992d1e8035f09758d8e1b1601e036e03080b2416f87c19904152c2a942d30e6f23ce4e5424f0683012818bc13382d4066217ac0688100084a6414c83811a⟩,
⟨4843,0xdd4e7401f20f107403801aa0c905802a411406102f015c07801d00c8050018008,13,0x6ad1a6c5cdc7bb90f506fc5904b5905921f066410c829907⟩,
⟨5220,0x2000f907a03c81e20e406002dc15208a,4,0x2af45c18a6a11c5⟩,
⟨1709,0xdd4e9b73a024b08c03e41e20e807003541800b805b82a40c205701e0064022005,29,0x6ad2e6e3ddca3205ac196609402448c3525d65adc8f39395323236406c716b60a4e097c2c905be012818bc13382d4066217ac0801914⟩,
⟨1473,0x92c2300f1074035413009002b8100032005,64,0x2c6e435861a81b41cf216b065996b80cbe3da81a800bc004e5df4767192d1e183d006be06ad21ba64504ec0ee315582dc42e08d82322c64646c80d8e2d645ad86c5807815ac56d436e03080b2416f87c1990425022a5855285a61cde479c9ca849e012818bc13382d4066217ac0688100084a6414c83811a⟩,
⟨1473,0x496118078835413009002b8100032005,16,0x1e185338a6785c1093c16982128e6f23ce4e546c116b600f06414c83811a⟩,
⟨592,0x33a024b08c03800c20570268124032005,5,0x25018780b6019885eb⟩,
⟨1422,0xce8092c2300f907883a01c00d505482440c205702000d8032005,42,0x4db1579225416b0659825020461a0c13382d821ba610cc3d0c3532282760c39186e15582dc4807058e175e52acb5b83310bd66458c8c8d901b1c5ad80800ad62b6a40007c19904320a641c8f39395⟩,
⟨1709,0xce8092c1e20e806c03541920a9048815c080036,17,0x9d8253c2dc496292b4322c64646c80d8e2d645ad87c19904320a641c8f39395⟩,
⟨4788,0xce809984960f207883a01b40c105802a4122040,20,0x1f742d6cc44184331d461c0c38987230dc403895114aa2b6a40007c19904320a641c8f39395⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨592,0x49611807883a01aa09802b8100032005,73,0x174c2c6031104db0b2b03fc4108be0902323a44b2c767192d0a4a14ac34198de30f432cc7860f4004be099cc8d987330e461b8128014605b0646083290dd293c30d4c8a09d81dc62ab05b892b40d5a35f02c703310bd63608c8b19191b203638b5916b61b16007408005be15ac56d44ed06dc0b24034480005c11f066410c8299070234479c9ca8078⟩,
⟨1422,0x67404cc24b11887e81e20c105802a4122040,11,0x2d047dd14aa20003e0cc821905320e479c9ca9844⟩,
⟨592,0x24b08c03c41aa09802b8100032005,34,0xa678f0c32360518c8c0c3532282ab02c718ed2e0852d4a6394c9299c532c12805c11b0464646c80d8e2d6c01e056b15b513b41b70c838592023403448f39395⟩,
⟨176,0x12584601aa09802b8100032005,24,0x1f6252e45560db90df82d083ee10540160094036e05922b6a2b58c83811a23ce4e546bb96b22d6c362c03c00d1⟩,
⟨282,0x3591a9b11808741f20f007403801aa0c906002dc1600a904501840bc058020808003a005,15,0x46ec65996082bc00494abc974b1eee56041bf16b72d645ad8a4f18ff⟩,
⟨592,0x36439fece8892c3a01c807c03c01d00e507003601aa0d106482e0152090044021c0c2057020808003a019,32,0xd9a229477c0f4011400c1ca7a91bb250044248b8835e2c105ad419885eb23ce4e546c10d8e0b7c2f6032d85ae32306450c870ee2322c64646c816b6⟩,
⟨282,0x6c873fd9d112588741e00e806a832416e09f04c025812008804381840bc0570208074032005,30,0x81511301f44442cb808250253c35f008d16b22d6c362c2df0bd80e3a642cc8b19191b206450c87149e313462bc8dc11e7272a363886e8078⟩,
⟨592,0x6b235360f907883a01c00d506482c015208a04381840bc058020808003a005,8,0x19660494b1b8f7721ea0df8b2096b2⟩,
⟨282,0x36439fece8892c1d00d506482e816e09f04c025812008804381840bc0570208074032005,30,0xbf606f52ef0197c0a60cb32c6e34d894f0d7c04a00468c370fd923ce4e546c716b22d6c362c2df071d32166458c8c8d9032286438a4f0078⟩,
⟨172,0x12584601aa098048015c032005,51,0x36e448094b9023464403298ab41f0617c456a89d41dc41a042120425015839bc5ce81a623ce4e546bb990632105ac878816b61b0401e05ec01160148048418403310bd614ac293849f0b7c0bf013585a502001c7405800d132166458c8c8d90⟩,
⟨282,0x9984960f907403541920b705802a4122087,7,0x4b189d710f50dfa4e54b591641⟩,
⟨592,0x7903a016e0b00548228110086,4,0x22c861bc7c10f7e⟩,
⟨1422,0x1a9b133092c4600f807903c01d00e006d036019209104381a80c205e02b814009a0410100078032005,15,0x17b4bb881252fd61be03050bac0df616b82f58d770b7c2f602d29918⟩,
⟨1422,0xd4d899849623007c03c81d00e006d036019209104381a80c205e02b814009a0410100078032005,2,0x839058e⟩,
⟨592,0xce8892c1d00d504c024411006102f015c09004101b0078032005,28,0xb1c32cc9610d3621fe35f08dc011a21ba094061a991413a83b88c8711e7272a3638b5916b61b1601e038e990b322c64646c809da⟩,
⟨1422,0x4960f907403801aa0c9054824410e06102f01600ae04101b008003a005,16,0x19660494c8a12c21eee276487a837e2c8204688f393951b203638b5909da⟩,
⟨1422,0x12583e41d00d504c024411006102f015c09004101b0078032005,52,0x60e3b088dd96100b5855e44db112a19660530c8d977921ba64606b8067d13b23b9061b8c350b1c610cc3d187230dc4038a5596b7066217ac6c716b61b1601e02df0bd80e3a642cc8b19191b2056d431790231f066410c82990723ce4e543418250⟩,
⟨1473,0x92c2300f007403541920b704c015c032005,56,0x175c2ab837c035230305fb4bbc8f4f0cfa5a00c8a12c3258434d85bb129e1aee3638b5916b600f02f6003789da15ac18bc7c19904320a641c12811e7272a35f02c700ac05f809ac293849f0b4a0400090871d32166458c8c8d90022c16f804383310bd602c06c580d1⟩,
⟨1619,0x6c875e60f807803801b408103501840b4041,2,0x5d08bab⟩,
⟨1454,0x49611807803a01aa0c904c015c032005,57,0x10d621b84b0845d8cb30d64049432985ae32366468c8c1914133827642e08d771b1c5ac8b5b007817b02ad056b15b50cb618bc7c19904320a641c12811e7272a35f02c700ac05f809ac293849f0b4a0400090871d32166458c8c8d90022c16f804383310bd602c06c580d1⟩,
⟨1454,0x24b08c03a01aa0c904c015c032005,59,0x5104b04170124646264c4a95a328ac472889c100e2236437086f10e330e6611086b10f620e44b142d70d8e2d645ad803c15b520463e0cc821905320e479c9ca868304a035f02c700ac05f809ac293849f0b4a0400090871d32166458c8c8d90022c16f804383310bd602c06c580d1⟩,
⟨592,0x12584601d00d504c015c032005,71,0x584097497062aa24c04b1789c5136c4e908950ddb19660d400a6184303f461e8bbc987330e461b886e867d25502764a560c37186a16b86be058e20463e0cc82065b320a1a0c31795b5320e09408f393951b1c5ad86c58078003a2f6004383310bd60458090852b0a4e127c2df02fc00de09ac2d281000e3a02c0068990b322c64646c800ac⟩,
⟨1422,0x6dfb5e9a6ece883a41920a90308080032014,2,0x4808ee2⟩,
⟨1454,0xce8092c4620b705802a413e096048822010e036,10,0x4e293f228a853608ac906221ba5278c3f9873⟩,
⟨1422,0x4960f207483801b40c90548258122088030815c0820360100078032014,34,0x2528f0c325a5c30329970a32366468c8c1914133827642d706830b1c3e046dc94b4296652e0a5b94ba297252d48f393951aee6458c8c8d901b1c3c406c10eb4⟩,
⟨172,0x92c2300d504c015c032005,53,0x1815325a36503298efa1d70532ca6885ae3236646834199181ae02764772190e186e30d45cd858e1d68094005602fc0a5014ac090826b093e0458043871d0b4a2f6005805be02000cc42f58d7732166458c8c8d901b1c5ac878816b61b04362c03c00d1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨592,0x34dd9d107f03e41e00e807003541920ba05c02dc1600a9048022810e037,28,0x29aa4934a7a967f25004424817117706bc55e4abd0a5e14b061c0c69986e313262b8c3910f52c825604b5916b630e63f6480496b7⟩,
⟨1422,0x24b07f03e81ee0f007403601aa0d106482d813009002b8100030006,48,0x29e4536c5ac124d26544cac99181fa1a1e33f0b09917122605c7c88590de2aaa55646c78d8b156814c02f591bd2d6c479c9ca9870308a6378c371899315c61c87ec90090acc642c6c7055a29542dc0c83856a322c64646c80078⟩,
⟨1422,0x92c1f20e806a832413009002b8100030005,51,0x337065b12802d0044244ed117706bc0940abc858e2b4e5790ac095ea2bd643d4b2080af2d6e479c9ca96b22d6c362c00e991832286438c3998ea30dc6264c57187231ce61c47ec90090acc642c6c7055a29542dc0c83856a322c64646c80078⟩,
⟨1454,0xdd5892c2300f007403541a20c905c02dc130090047015c03c005,43,0x4a008dd95fd22125c180fd0fa21ed4422c05e06810a5a17ac8f393952d6c362c00e874c01a210942b4190830dc61ccc5718721fb24024c83856a0acc642c6c710dd0ab402b0c8b19191b2001e0bbe992d⟩,
⟨1454,0x49611807803a01ca0d506482dc13009002b810003c005,67,0xdbc0b089131ce8228029f8e451d9c46eca7a8ef81e803c3c94005ae221240b8776917106bc5820b5a8e8a23ce5ad87711910156814c0c8d8f1132306450c870d82313262b8c390d3621fe35f02c70d8b01a261cc7ec90090acc3638a550b70320e15a803c055a012814b49ca85eb084a15a0056190832166458c8c8d90⟩,
⟨1454,0x24b08c03c01d00d506482dc13009002b810003c005,32,0x205444c07d1110b2e0216b884586812d6c61b8c4c98ae30e43f648048566321636382ad14aa16e0641c2b519163232364003c0d7c0b1c02b06c580d1⟩,
⟨1473,0x8a03a01c807803a01ca0e006c03541a20c904e8240110087,6,0x940110927aa45c4b0416b5⟩,
⟨1709,0x1a40ce888c04420f4074039c19e0c905e02e016e0a9053025c128037,6,0xa2694db25b8519c5278a51⟩,
⟨1454,0x24b08c03c01d00d506482dc13009002b810006e005,53,0x12de14b65134a3514db24da40b07d106ad2c2c45c4898110b2e02170497f93d30ac81aac2d710dd2d6c2ad029805eb272a61b8c379871313262b8c3910ff1af816386c580d130e63f64804856632163638a550b70320e15a803c055a01586458c8c8d90⟩,
⟨1709,0x19d1133092c1e00e807283801b00d506483041740a904f824010e057,42,0x9fa973626064934ad392e927e2535465b11bb2cde53d466e12802d004424817117121c40d78b0416b52d6446f4b5b11e7272a61c0c75186e313262b8c3910ff30e63f648049916323236406c714aa⟩,
⟨1709,0x9984960f807803a01b00d5064827c13009002b8100030006,45,0x124d29aa5a2ca7916f928242d602a3932a265607e8815113022164378b8086ad1b16643cc8691bd2d6c479c9ca986e30e06264c57187231fc61c47ec90090acc642c6c7055a29542dc0c83856a322c64646c80078⟩,
⟨1454,0x12584601e00e806a832413009002b810006e005,54,0xa2694db25bc40b0b0b01fa22e244c088590de2e02170497f93d32646159035695482ab216b86c796b6003a2ad029805eb272a61c4c22986e313262b8c3910ff1af816386c580d130e63f64804856632163638a550b70320e15a803c055a01586458c8c8d90⟩,
⟨1787,0xd3767441e20e807283601aa0c906082e816e0b0054826c10e03a,20,0x249a2ac8a6a902e2d3453e48b8835e2c105ad48f39870313261c887f98731fb24024a5510dd⟩,
⟨1788,0x69033a221d0e0039c1920c105c02dc16009f04d822010e040,8,0x29e42d60a6d925f20523e889fb108b⟩,
⟨2012,0x11807001e20e706883241820bc05c02dc1600a604b821c080037,5,0x169c16ce436c5280a51⟩,
⟨2305,0x19d107e03e0100078033018409a02d,14,0x57008ac199060886670e881ed464b47370f4032366460c8a190e⟩,
⟨1787,0x4960f807883a01aa0c905b826012006102b810006e018,59,0x278037c09e41ae82404afa8f7716ce2228a8488dd24ac3e883ee13d30ac81bf074e97010df6437455a05300bd6646cc8c074c237a5ad88f39395307261b869b0cb32c6e340c67c963921fe35f06c598731fb240242b3190b1b1c52a85b800780ab46458c8c8d9032286438c83856a⟩,
⟨1788,0x69bb3a20fb07883a01ca0d806a83241820ba05802a4114087,24,0x249a543ca6a95a7205c5a68a7c971522e243881af16082d6a5ac8c3818ea30dc6264c3910ff30e63f6480494aa⟩,
⟨2012,0x6581ac0b6050826c130097,2,0x9951323⟩,
⟨1454,0x92c2300e806a832413009002b810006e005,56,0x16ce4f4c93385641a1c497c0fd07dc22164378b8086fc16545694b3495590df633e4b4016392c6e16b86c796b2003a6450c8711bd2d6c479c9ca9839308a63a8c3710ff1af816386c580d130e63f64804856632163638a550b70320e15a803c055a01586458c8c8d90⟩,
⟨1787,0x99849623011208844001c007c03d01e00e807383801a20cf06603181820b705802b41520a604e825c128040,17,0x1730241a59a4b7c92262d3a5a2c5ac0b6728e04ccc99a12dc289a4e54a5513d3⟩,
⟨1787,0x67444cc24b0e003e01e80f0074039c1c00d106783241740b7054827412808e043815c08003a,24,0x249a544455914d50df63e889ca986e30de61c0c3998fe30e23f648048d8e29542dc0c8b19191b2043748859635⟩,
⟨1454,0x4961180740354192098048015c080005,74,0x9069730244c569c5ac0b672cd2553096e0cfc28d4536c4d689bd1a1e49b481610280df65858b1a91712260442cb8085c125fe4f4c2b210dd0d5a2c804ea09da0b5c43fc6be058e315c6264c75187a30e661c0c38987230de61b87ec91bd2012479c6c716b22d6c362c00e80d10ab42ad029805eb272a1598c8594aa16e0641c2b500ac322c64646c80078⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1709,0x4961a908c03e41e00e806c035416e098048015c080005,52,0x57c39d07b8053f1d9c3a286bc0ef81e1e55e47d606f21eee530ca5396b21b163b88c8d8f11323064506c1074c295431300390489186a16b8c8704250ad06420c8580d130dc61bcc73987129405adcc398b70320e15a8056191632323640b5b0078⟩,
⟨884,0xcdd092c3520e506c83541820b805b829814809804b821c06e018,7,0x50e41ba0a4f14a261bcc3d186e⟩,
⟨1787,0x69bb3a222410e87401e00ed07283801a20c806082e816e0b0053026c12c090044021c074006,9,0x162703f449348160ab229aa53d493f127f⟩,
⟨1788,0x69033a21a907f03c01da0e507003641ac0d5068033c1820b805b82c015c0a404d8238080037,24,0x27dc4e945ac0cf714b45974a1c94f529e45414a6d96b230de626cc5318bc31a661b8c4418712e223460c808a5f⟩,
⟨2848,0x1a40ce886a41fc0fc07803b41ca0e006c83581aa0d006403041700b7058029814809b04b024011c088043810006e006,27,0x2d6091312282430327866f962529c84934a8494e70df858700fd1870312261b8c1a18a1319c61bcc4418712d5e585052f9711⟩,
⟨2882,0x668c3520f907803941c00d906a82f016e0b0054826c11e06102b814009204001b8080010005,28,0xd021a8c92f8fac16b0535052d0a5b2872642cb5b0ee232306450c8714aa16e0641cc8b19191b203130c379873311061c4b5b944f⟩,
⟨884,0x92c2300f907803a01ca0d505b826012008802b810006e005,62,0x814856429aa4f4ca790b4216401bec1ba11bc289e479c6c78d8b003a2ad029805eb272a1d300390489186a16b8c8704250ad0642006890dd30e062b8c3916142bde5abc35698f130de56a052f98ea30dc5ac8a5016b730e63f642b3190b1b1c1568a5516b600f02dc0c83856a01586458c8c8d90⟩,
⟨884,0x49611807c83c01d00d505b826012008802b810006e005,61,0x18d1cf23d8c29f8ece1af031c477c0f0f1f581bc87bb94d42af20dd0af795a814be5ac86c58ee232363c44c8c19141b041d306260072091230d42d7190e084a15a0c8400d131d461b8c78986f29405adcc3996b62d5e1ab47ec8566321636382ad14aa16e0641c2b500ac322c64646c80078⟩,
⟨1787,0x34819d1133092c3f40fe07683941b40ba05701600ae0500248080022005,21,0x17622f80091c16303c917fc33f0b3481b2012c569c65994fa29ea230ca6d8d90321a6450c870072⟩,
⟨417,0xcd186a41f20f207803a01c00da06c82f816e0b0054826c10e06102b814009204001b0080010005,24,0xd02422c35189c81f585b600d0990b1dc46460c8a190e16e0641cc8b19191b20313086e987a30a061b8c441871⟩,
⟨884,0x24b08c03e41e00e806a82dc130090044015c080005,51,0x53507d6154c0d464b78340944d27ec2ac82b381a106e84c1435696b72d645ad86c585300bd64e54771191832281d306260072091230d42d7190e084a15a0c8400d130e261cc7ec8566321636382ad14aa16e0641c2b500ac322c64646c80078⟩,
⟨2848,0xe8072835419a0b805802b415208a,4,0x23785840a7a96b5⟩,
⟨2882,0x364214907c03c00d406803201840b0057,11,0x364c6be8ef81e80604c730992d2f7e5eecbe08d82⟩,
⟨2934,0xce883e01e40f003401900c20570280124010005,20,0x301e364c7308e6e1d7e3008606806405a02d086c10ee2322c64646c8191b32306450c870c4c⟩,
⟨2934,0x49611807c03c01aa0c804c02400ae005,45,0x924181a1a8c7228d930a5a3be07a01813007864b4bdf97bc2f820b2c0da016616ec35fc2f593951b045ad86c58ee232366460c8a074c189801c82448c35321c641c2b504250ad002b0c84190b322c64646c800d1⟩,
⟨1788,0x69033a21d00d483e41e00e807283801b20d506402dc1600ae054826c12008e030815c0a004001b8080010005,32,0x1a063eb067c94d40df8296c93f1439164053c8a6d8d8f1dc46460c8a0c4c186a6438c3794a0236a513cb5b11bc2c28479cb5b94aa16e06458c8c8d90⟩,
⟨4017,0x1baa12583f01e00a904c02400dc06c02b8140092040016809003000c,17,0x91506de14fc6388ef81dc46458c8c8d9032363c44c8c1914321c641c2b50d82⟩,
⟨1788,0x24b08c03c01d00e506a82dc13009002b810006e005,69,0xd780dee5fc47b88f6a325a3ec40b080951de42228926950911ba1bf0af795a814be5ac86c58ab40a6017ac2b3074c189801c82448c35321c10942b41908321603447ff0374315863b0c7914632e224374a5011b5289e5ad8b578eed2378585035690f00ab4479c9ca96b716ec16b8a550b70320e15a80561916323236406c70078⟩,
⟨417,0x12584601e00e8072835416e098048015c080005,50,0xa8486fb0342276837e11bc2c285280c7606ad236a518c878144f2e22479c6c716b22d6c362c55a05300bd64e542b3074c29542dc06260072091230d4c8719070ad410942b4190832160344b5b8b760b5c43742ad00ac322c64646c80078⟩,
⟨1788,0x4001f20f206082f81780b705802a410e040,3,0x2d9c87394aa⟩,
⟨1709,0x12584601e00e806c035416e098048015c080005,57,0x18b1cf23d8c29f8ece1af031c477c0f0f1f581bc8afc0f770df82dac559144d286643c83568d8e2d6c362c29805eb272a3b88c8d8f11323064506c1074c29542dc06260072091230d4c8719070ad410942b41908321603445bb05ae21ba156805619163232364003c01a1⟩,
⟨1788,0x69bb3a223107c83c81d00d905b82c015209b04b021c08003a,14,0xb6c13130df82ac8a26945421e446d4c39987f23ce52a85b810dd⟩,
⟨417,0x92c2300f0074035416e098048015c080005,57,0x18b1cf23d8c29f8ece1af031c477c0f0f1f581bc8afb8f7729a855e8b8314a00df81ab40d0900406e83638b5b0d8b00f014c02f593950ab43b88c8d8f11323064506c1074c16e031300390489186a6438c83856a084a15a0056190832166458c8c8d9001a25adc5bb05ae⟩,
⟨884,0x3645ac70fc07d81f20f407403981b40d806b030416c0a9,3,0x5554a6195ea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1709,0x92c2300f007403941aa098048015c080005,67,0x3bc89258fb106a840a40b08095020814e42b214d523743bb444d13d30ace53c8ae411bc287258501ba154531d2638cc37986e236a43c0a27971123ce363c6c716b20a6017ac9ca855a0acc6460c8a074c29542dc003c048901e031300688c35321c10942b4190832163b88c83856a01586458c8c8d902d6e2dd82d701a1⟩,
⟨1788,0x24b08c04041f20f0072035413009002b8124080005,40,0x31639e47b1853f1d9c35e06388ef81e1e3eb037915f72bf03ddcb5b0d8b00f03b88c8d8f1132306450c870d820e982dc0c83856a189801c824484250ad002b0c84190b322c64646c800d1⟩,
⟨605,0x92c2000f907803a01b00d504c01600ae0490200060022005,53,0xeb2f7831c477c0022325a2fec12e92e9012a4e70450056409bc51343c693001f4208945a611b530e663a0c7298e92b26479c6c10d8e2d6415687711910156814c02f593950acc642cc8d991832286438a550b70320e15a8c8b19191b2001e003916b7⟩,
⟨3464,0xdd5892c46211807803a01aa098048015c080005,68,0x1cbe14fc0da024d1804009cbb18d88325a3c40b5b0d821b163b88c8d991832281d3003904892c280974626078d09bc3f643518681044a0344a878b6721e461cc2ad14aa31141bf03568c35321c53545b80095114051348da91e71b1c2dd82d70078320e15a8c880ab40a6017ac9ca8566084a15a0056190832166458c8c8d90⟩,
⟨3464,0x92c46211807803a01aa098048015c080005,46,0x1888b1036839e429f8ece18e23be07878d88012a2280a26878d236a479c6c10d8e2d6c01e07711910156814c02f593950acc646cc8c191400e430d4c8719070ad410942b400ac3210642cc8b19191b202dd82d706ad⟩,
⟨4017,0x49610007f03a01aa0c605b029813008802b8100030006,31,0x499c9f30b6727a6159092f81fe0fb86220c40184530e261c8c370b2a1fb24e546c78d8e2d6415682b3190b29542dc0c83856a322c64646c80078⟩,
⟨4162,0x6f5f6fda6e12583c01c80a904c02400cc050024810004802000c0050018005,18,0x72f853f0368093401397631dc4646cc8c1914321c641c2b50072084a15a0c84190b⟩,
⟨4162,0x12583c01c80d50528260120089033015c0a00490200080030005,42,0x1888b1036839e429f8ece18e23be0787992d2084025445004de289a1e3478816b61b0401e02ad0ee232202ad029805eb272a1598c8d991832286438c83856a00e410942b4190832166458c8c8d90⟩,
⟨417,0x49611807803a01aa098048015c080005,52,0x249653542b394f225b85514c37986e21a841087ff0fb12e4258bcb8f90de1d3a5350b830d88260a097437e06ad03425adc5bb0d8e2d6c00742ad05660e9852a85b800781898122461a85ae321c641c2b504250ad002b0c84190b322c64646c800d1⟩,
⟨605,0x19a406082f4130061026812405a02000c0030010005,8,0x2ef40d40021065f020814e49e98af1⟩,
⟨1709,0x33fd9a411088743f01c007c83c41d00e506a83041740b00548260114061026812408002000c0030010005,19,0x5530aa28b672872097445014f923785850ace15e92be85ac8b5b19070ad452a8b5a944f⟩,
⟨1788,0x2210f804001e80f107403941820b005682a414209b,10,0x91511bc241854a8a7c94f223ce52a8a279834⟩,
⟨3464,0x69b82000f407883a01ca0da05d02dc1600a904d82600c204d024810007402000c0030010005,21,0xb6704ba2ac845006fc16ae6420c859910156861bcc44187131b461c0878055a29542dc0c83856a⟩,
⟨4162,0x1bab07f03f01c006102c015c0a0020,6,0x37b8d782fe23da87b8992d⟩,
⟨4180,0xd6384041f00f2078838018206a03201840ae0500248080010005,17,0x18132f7e31380338e7418f23b387a00f0f208457d8afa8f771b0435dcc8d8c4c⟩,
⟨605,0x49611807403941aa098048015c080005,61,0x56427a04fd412e88a02a8a1bf06c40b5720a81ab4c6d188831ce0258c38187130de61b865990f00b58513cb5a8e8a23ce3638b5916b61b1615687711910156814c02f593950acc6460c8a074c29542dc003c0072091230d42d7190e320e15a8212856801586420c8599163232364006881a1⟩,
⟨1709,0x34dd9d10e006a02000f107402dc1600a904d821c08003a,7,0x2ac85b3946221e452a85b810dd⟩,
⟨1788,0x34dd9d107c83c41d00e406a82dc1600a904d821c08003a,11,0x5350abc987330dc1ab487395f42d6e5ad8a550b70⟩,
⟨1709,0xd37674435010007903c41d00e405d02dc1600a904d821c08003a,13,0x124a2e026220c428ffe156453543568fd928c452a85b810dd⟩,
⟨3464,0x49622d112071038010007a03c41c80d806a83201820ad05082600ae018,19,0x5804a7b12e9241a4e7091312ff0ac84fd4a2694f2272a642cc8b19191b203638a550078⟩,
⟨4735,0x34dd9d10f807b038010007883a01ce0e405d02e016e0b0056026c08003a,8,0x2b8e54c4a918b672a282ac8a6a8b70⟩,
⟨430,0x12584602000f107403901aa0c805b82600ae0500200080010005,67,0x6d00d700671cf23bb47260c791d9c48347a00f0f244c41082b215682d703cac9fa8b671b105134a79127f16ae6368c4418ce31185c04c38187130e461bcc3706ad1aee5ac8b5b05661dc4646c788991832283608a550b70189830d4c870d7c0df8641c2b5055a0a6002b02f5990b00f03638c8b19191b204e546c580d1⟩,
⟨430,0x92c2300f107403901aa0c805b82600ae0500200080010005,43,0x35c4c098f691ee05efcbe0806818f23b387a00f0f20844150afb15f5035c1bf06c716b61b1601e029805eb272a642c2ad0ee232363c44c8c19141b042dc0c8b0c4c186a6438c83856a015864646c800d1⟩,
⟨1709,0x4001fe0f106082f01700b0057829811c040,5,0x1888249c2d9ca8b150f⟩,
⟨1788,0x6b204521ce0e504001e20ee07403801bc0da064031816009e04c024011c0240100060028005,20,0x19e20f3c93e00342cba54aca9198db315a01c861a990e320e15a821285683210642cc8b1919⟩,
⟨3464,0x35901ce0e503b81bc0da066032018c09e04c024011c0240100060028005,17,0xcf119f20f3c01a165d322801c861a990e320e15a821285683210642cc8b1919⟩,
⟨1165,0x33fd9d10d403f81f80f207883a01c80e005d02e01600a904381840bc0570248080022005,30,0xbf686f700463da40da048d1cf23b3878790421dc4646c7889918322864386c10c4c00e412243c684de1fb26458c8c8d90012a2280a2690d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1788,0x359021d08003f81fa0f107703a01c00d606a832018c0c105f82c013c09b04c024011c0240100060028005,9,0x15e631e6362037e13b431786298c4d96b2⟩,
⟨1165,0x125870035011808003a01aa098048015c080005,68,0x19040de0be217ca079e02980d90eed006832cca98952331b01bf024686a30d0254409fa8b671aee363cb5b0d8b32281d300390489186a16b8c8700d104ba40283c684de012a2280c880ab40a6017ac9ca84250ad0642035694d5289a43507ff10081fb21598c8590f20ab40684a55007816e0641c2b500ac322c64646c80d8e⟩,
⟨1788,0x92c35011807c83a01aa098048015c080005,51,0x36209da13f12a464928a4998db31cc5c04c5e18a631366220c439885091a1ab4a6a84de289a1e347ff100a201043507ec90f2272a363c6c716b22d6c362c2ad05660e980344c8594aa00f016b812e95f403422dc0c83856a01586458c8c8d90⟩,
⟨1788,0x49611807c83a01aa098048015c080005,67,0x362026f078d27684b789fa8b671ffc571c7d895312a464c14b90962f2e3e4378a5394d431b46220c6715452e0262f0c53189b30e661c0c38986f30dc1bf0afa16b7272a363c6c716b22d6c362c00e855a0acc52a85b80078035c09740d0848900e430d4c8719070ad410942b400ac321016b83a600d132166458c8c8d90⟩,
⟨1165,0x92c35011808003a01aa098048015c080005,45,0x15560d5a4404b8098de29aa621cc42944d1ffc4028804048d21a83f648790d8f1b1c5ad82ad056629542dc003c01ae04ba06842448072186a6438c83856a084a15a005619080b5c1d30068990b322c64646c806fc⟩,
⟨3464,0x1ac8d4de9033fa1f008003fc1e20e8073830417e0b002f014004001f00b0044010005,12,0x2ec0091cbc08096075432cc1e2952311865c78a878b17⟩,
⟨3464,0x1a40cd1892c4601f60f807403801be08003e01e20e807383801900bc05d02e016c0a6048021c0c20570200080022005,29,0x110d24f851c0a9595232a284f98aab0d880a281a8c34093f516ce363cc858d8e321a64505b80072091230d4c8709d4320e6458c8c8d90⟩,
⟨1165,0x49611808003a01aa098048015c080005,55,0x492c81495140ac853549e9856729e4362086f18da311062b8b8098de310061ccc38187130e461b82468d8e2d6c362c2ad0ab40a6017ac9ca856629542dc003c01ae04ba06842448072186a6438c83856a084a15a005619080b5c1d30068990b322c64646c806fc⟩,
⟨417,0x24b08c03a01aa098048015c080005,49,0x18132f7e28dc161006818f23b387a00f0f1cf8410882a15f62bea3ddc24686fc13a806b812e81a1091201c86260c350b5c2dc06bb96b61b163b88c8d8f1132306450c8719070ad436083a600d1084a15a0056190832166458c8c8d90⟩,
⟨430,0x6c028010406002d0100044010005,6,0xbb0824d06ce058404a88aa⟩,
⟨605,0x34819d112584001f20e807283541740a904381840ae0410180080022005,39,0x1bec4ed157d14b6551496f14f329ce22800d70eed237858509829593091201c8626187130dc5350c7798e9186a43c08da837e2956479c9ca99191b203638b5916b6321c6440b5a944f⟩,
⟨1165,0x6ea73fd9a407803a01ca0e006c03541920b805802a4130090045021c0c20410180080030005,32,0x1783da4bbd009106cc058445011bb16404a0032d8094221214e48b885c1315c62647768ff330e261c81af10f02d64641c2b504250ad05ad48049608⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7c06b801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfe01f403e007b00f401e403b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e1656017402e005b00b4016402c005700ac015402a00531f5801480288050009e0138026804c009601280248048008c0114022004300840104020003f else 0x184030406000bf017c02f405e00bb017402e405c00b7016c02d405a00b3016402c405700ad015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e02180428084010602080408080)) else (if page<4 then 0x2060408080810001fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a60348068025d019e033806600cb0194032406400c7018c031406200c3 else (if page<5 then 0x28a05100a18140027e04f809e80b0027804ec09d0139027004dc09b0135026804cc0990131026004bc097012d025804ac09501290250049c0930124024604880908120023e047808e811c023264b808c0117022c045408a011302240444088010f021a02bc2c7010c091a04280848108020e04180828104 else 0x30005fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad0159124805600ab815602aa05500a9815202a205400a7814e029a05300a5814a024a05240870148028e02b003f0146))) else (if page<9 then (if page<7 then 0x38207000df81be037a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ad035806ac0d501a90350069c0d301a50348068c0d101a00342067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c10181 else (if page<8 then 0x3fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf16ec170806881ce039a07300e581ca039207200e381c6038a07100e181c2 else 0x47e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e0898112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff)) else (if page<10 then 0x50009fc13f027d04f809ec13d027904f009dc13b027504e809cc1390271028209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04b8096c12d025904b0095c12b025504a8094c1290251049e0938126824c049609281248248048e09181228244048609081208240 else (if page<11 then 0x5840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44147028d05180a2c145028905100a1c143028505080a0c1410281 else 0x6040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c3)))) else (if page<18 then (if page<15 then (if page<13 then 0x6820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a325e0c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c141820303 else (if page<14 then 0x7080e0c1c1038107000dfc1be837c06f60de81bc837806ee0dd81ba837306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a18342 else 0x7860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0a401d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c30385)) else (if page<16 then 0x8061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c4 else (if page<17 then 0x88611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e10182028404 else 0x9061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444))) else (if page<21 then (if page<19 then 0x988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048c091612282448488090e12182428484 else (if page<20 then 0xa08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c5 else 0xa88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c2830505)) else (if page<23 then (if page<22 then 0xb0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b8085856d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a30545 else 0xb9217202e385c60b8a17102e185bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5a16ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c6858c0b1616282c485880b0e16182c28584) else (if page<24 then 0xc12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca else 0xc92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xd141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a433406670ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a06520ca21940327864e0c9a1930325864a else (if page<27 then 0xd961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a34346068b else 0xe1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0df41be437c06f70dec1bd437a06f320841bc82e006f10de01bbc37706ed0dd81bac37506e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc)) else (if page<29 then 0xe961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4888195e50e221c40387870e else (if page<30 then 0xf181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c else 0xf981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d))) else (if page<34 then (if page<32 then 0x101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd else (if page<33 then 0x109c2134426084b109421244240847108c211442208431082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e103a207040d881a1032206040b8816102a2050409881210222040407880e else 0x111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b22160023885710ac215442a085310a42144428084f)) else (if page<35 then 0x1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc4570901115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e else (if page<36 then 0x1218242c48509091210241c48309051208240c481090011fe23f847e88fc11f623e847c88f811ee23d847a88f411e6033447908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd else 0x129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d)))) else (if page<43 then (if page<40 then (if page<38 then 0x131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e else (if page<39 then 0x139627284e489c8138e27184e28baa138827084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac195e26ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c90991132005084c7898e else 0x141628285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc)) else (if page<41 then 0x149429245240250148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c else (if page<42 then 0x15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f239bc53c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b else 0x15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a))) else (if page<46 then (if page<44 then 0x16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca else (if page<45 then 0x16902d1c5a30b4516882d0c5a08b40167e4ad059f0b3d16782cec6720b3a16721ab459c0b37166c2cd459a0b3316642cc45980b2f165c2cb44210b2c16542ca45940b27164c2c945920b2316442c8458f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a else 0x17102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f01d805bb8b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b49)) else (if page<48 then (if page<47 then 0x17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d70bad17582eac5d48ba8174e2e985d28ba417462e885d0865317402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b89 else 0x181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca) else (if page<49 then 0x189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a else 0x191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a else (if page<52 then 0x1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb else 0x1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c)) else (if page<54 then 0x1b14362403c0d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80b421ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c else (if page<55 then 0x1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b else 0x1c1438247040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb))) else (if page<59 then (if page<57 then 0x1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b else (if page<58 then 0x1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b else 0x1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c)) else (if page<60 then 0x1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc else (if page<61 then 0x1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c else 0x1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa41b47be0f7b1ef43de47bc06e91eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c)))) else (if page<68 then (if page<65 then (if page<63 then 0x1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec07d78fae1f5a3eac7d50fa91f503e9c7d305c11f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a else (if page<64 then 0x201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb else 0x209641288249048208e4118822904420864104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b)) else (if page<66 then 0x211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20d841ac835106920d0419c833106520c82ebc83189c302341bf4831106120c0417c82f105d20b8416c82d105920b0415c82b105520a641488289050209e4138826904c else (if page<67 then 0x2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a else 0x2210441c883110522084408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a8874929e21d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0089486790ce219a433086590ca))) else (if page<71 then (if page<69 then 0x228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a91140236444c88911112220443c887110d2218442c8851109 else (if page<70 then 0x230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148 else 0x23840a3c1bf11c1238046fc2d611be237a0d788de11bb164046e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188)) else (if page<73 then (if page<72 then 0x240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a51908e211c3 else 0x2482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202) else (if page<74 then 0x25044a04940127e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a49109219242 else 0x25884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a149421283))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then 0x260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c5 else (if page<77 then 0x26884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c3ee132226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306 else 0x27084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a31345)) else (if page<79 then 0x27884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c31385 else (if page<80 then 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c5 else 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405))) else (if page<84 then (if page<82 then 0x290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca231445 else (if page<83 then 0x2988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d06e85270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486 else 0x2a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c5)) else (if page<86 then (if page<85 then 0x2a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca831505 else 0x2b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa31545) else (if page<87 then 0x2b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a562cac515892b10561cac31585 else 0x2c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c6)))) else (if page<94 then (if page<91 then (if page<89 then 0x2c90591cb2316452c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b041607 else (if page<90 then 0x2d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb251649 else 0x2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb451689)) else (if page<92 then 0x2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca else (if page<93 then 0x2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a else 0x2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a))) else (if page<97 then (if page<95 then 0x2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a else (if page<96 then 0x30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca else 0x30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a)) else (if page<99 then (if page<98 then 0x31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a else 0x31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a) else (if page<100 then 0x32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca else 0x325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 36, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6436) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6446, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank47004) j)) : ∀ i<6436, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
