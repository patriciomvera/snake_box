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
    let pair : Nat × Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2e933b40c022c300f0a07020e0b041c0f11030d0f060332dc01c0160a10010e070303c520020518031d0704041802951c0341531d040309042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,522) else (if page<2 then (0x1c12e09070f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c0102039d300c03240502202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070232d35720030732d367104039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040701990f09030735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201862d32d35709131d08071f3208070d0401d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c0300f031e050230a102bb01801f1041060333c6080702101f57090306010707290e03318a018040200404318a01800206018802ff31a4020460411f1809032d02a530e62f100839600804019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c1904032f9902891f09030520100f0a27130425100c100230e002cb20510f07290703018732ff38019f09110e08210f0903050d00,580) else (0x1c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c04455729070302bd019d2f8602cf645709011708070b0201872d02a52d32a8045c35080303c0042510040331863b040801991c0c070301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c0502380102202002021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a1930180704019d31a93001873711060410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f05050700,541))) else (if page<4 then (0x4001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070334b30186020635b207120305018732ff01d70910010e070301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040301e333c620205009112e080331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d0803041806022f8501eb443c631c090107300a0336ff0108061905046f2f8602cb071103101b1122260a16110e04019d5b30e672020c2f180f0a100b032d30d002bb2f10080199070533b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af112001100e0c050800,596) else (if page<5 then (0x31e740300e0a1806030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f04033384502047091728070202b3433d411727060201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e12022f8502b301b7092f050336d7071110012e06032e01b530fc02ca08094810370a0e200c032d33fb01b73018050333ac097603020211070301c0011f010e050301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b702052f85028b02160201a61a2511090504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040401c02117030436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff201803030114070131d802d2243d41050402d211130c310839172809022f9002f8041f14240f1a080203ab5a31b408030508030c11080711080603262011100813160101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018310050500,622) else (0x1f01402830050332f003a641071424060331b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090202a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309040536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b0133d7106016090306080703260b022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da2503350403601f03060b0c21070332a55940241b09180318090139601f09010a0c071a05160b01039538040612030315080104872eea1c03a90188050202b3433d41040302b3433d38093e060231b8019f18183014050700,585)))) else (if page<9 then (if page<7 then (0x33a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f070201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802022d5b31d601f00f09381f4809031c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e3721070202b330133d0839173b08012ebb02a728018008100f3005370a0131ef40412536050132a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2024050800,613) else (if page<8 then (0x2e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306010291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102b320081b0d300839080201b632fc2040180f13070202b3433d380952060102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c44050700,585) else (0x1c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb20100806010181060800,368))) else (if page<10 then (0x19f111001200e10070201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806032f8501ad0186191e20211236201f0b032f8501bb781c1c1f022e09081f0a071a1d0f0310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f02080800,630) else (if page<11 then (0x36d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a7082108071107025c018759019d2f8602a33801b6020f0a0230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e090333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d201806022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e1011080800,575) else (0x1f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30080700,413))))) else (if page<18 then (if page<15 then (if page<13 then (0x35f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0134e80a0e3004025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b70709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070a0900,452) else (if page<14 then (0x1002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331861f1c04019c21060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a02010903050c0a00,524) else (0x2d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032002020d0400,419))) else (if page<16 then (0x3381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f0400,399) else (if page<17 then (0x40010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908090232f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0918100800,535) else (0x2e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e01b501f72f8501db30480801852a210b022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f110a00,459)))) else (if page<21 then (if page<19 then (0x39018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c7071148060360019b042216210603328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c47720110400,498) else (if page<20 then (0x3920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603951804031130140700,471) else (0x19d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a0130a303a3170861100601019d2f86028b01a8183f090810080a013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f010603971806011130160700,436))) else (if page<23 then (if page<22 then (0x338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f06042f85028b01c0013e11100708016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190605025940161019070a1005020a0101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df020230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060102da19030c0829073a3f090101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b05022ff4018b01c03f0918084117280a0102f0435d230401019d2f8603a3077019180700,540) else (0x1337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f131628060132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c46819791505015b01b530a102a338487f070233ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101cc2f853a02c920181f0948090235b2082848171216070301c1010501c0010e08210502348859104e212007190800,457)) else (if page<24 then (0x1807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c03091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180840190400,405) else (0x34c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318051b0800,465)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x21002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e11021d0700,509) else (if page<27 then (0x35aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701308501f601f1182711070504200a000180010132e102cc01850e4c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a071106014010101f0400,506) else (0x2021c0301018008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070101cb2f8501eb01800f020649080532e601800f0838111f0901370a010180601f03020c060201eb01e01f060b05020180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f040535aa08191f60050531d3060810681709010709020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac018047083005022f8501cf1c20263a6003030e0b07020f082110010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b10200700,599))) else (if page<29 then (0x38b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f03032020200301019d309101c03f07030770080234e70b0769040233862d0b07214806022f8602d211130408310730090402d21113140a1f070a260a171f0c010180010340021e03010180010340041c210400,402) else (if page<30 then (0x50010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c001300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c8487703012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b3082f40210600,415) else (0x32cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180250200,384)))) else (if page<34 then (if page<32 then (0x7132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a08280c00,512) else (if page<33 then (0x33d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da3010090180280700,452) else (0x38a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f070102f62d10410402039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c0186012020290600,420))) else (if page<35 then (0x3e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863022c0600,408) else (if page<36 then (0x32ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808072f0b00,554) else (0x4040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac3505051748171008012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad0185080918011f300800,484))))) else (if page<43 then (if page<40 then (if page<38 then (0x18001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224510310600,400) else (if page<39 then (0x1c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c0503060502310a0e060402bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b71829060121060331f202b8070a310707130f090201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b020711270302050707220903071127090107070a090f470a0c0132c304082f3e02090701712fb2019501f5030c0c105c04360b00,646) else (0x2d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c33506012160360700,501))) else (if page<41 then (0x32fc5a0706540501019e31e02907070927530801029f06012e1207071b070902019d31d3050908080b0c0f02010707190603100202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a240481110170a370800,560) else (if page<42 then (0x1f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc51100654370600,526) else (0x30010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490710055b080231e037091808510602019d30911801e70a070709050a0a47060d01019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a3070305071220380800,495)))) else (if page<46 then (if page<44 then (0x1fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f050101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc03111304190601019e2f854601c518186810084f050b0136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402020202403b0400,509) else (if page<45 then (0x2f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012901fc03040503090c1b070a08080c540f012f851a02b13f09081f0702019d3091180e01b20e110807110a032e338f0803032eea1b02d901090e1907052f8502cb030902020f05100b1107180d0230f301f9261907050501993f050202180f070207050c0e0217071f080301b108100b14050202010710050a510e011001b0102f06031018080233ae181008500501010e30050408010918090232ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e48090130a102d2190b0c19071808032f30a25d3004018c3f090817080a0c02019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c1020060102ea09033d41170601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408303e0700,635) else (0x35af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f030432cf018006027010061008032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf019202640711100f0a0203d930d90180030531a831080199040301f90611110e050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f06030815060202d0071909080f060702019d2fa002b12620020810055b0a0133b50e020302d3328f100810050233cb0859400400,534))) else (if page<48 then (if page<47 then (0x31a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb0810065911061009022e33fb081006591709080334d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13410700,532) else (0x70010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060410400,324)) else (if page<49 then (0x8040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a07060149090032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b32030331c402d60202022e2e0702338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a018020120010208010202100201602008470400,436) else (0x1800101181b02d1018d22050120010120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001800101019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f801061111050201f80712060a050220010308020e03013680361c0d040120040c490400,358))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x1010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c0800,526) else (if page<52 then (0xe022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016010104d0400,406) else (0x359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f41374f0600,375))) else (if page<54 then (0x5b30fc02f10110310602180731030302f62d1041040107010441010310311f03022eef02b33d43081722070106022003011c010135aa2020480e140601411f0f13040131d908285f120501080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e010233cf081070170502180802020602020101f80106030401f9020411100502019c2f85038b282710060333d8510801860204030901570a00349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b0103120601039801050394010503910105038d0105038804031110540600,377) else (if page<55 then (0x2d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d41570500,387) else (0x8090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010f0907090308130a10162a0b011f0302043807030e2809011801c80f090709030c2909030711070903050711180903180705040807190709190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0803030d0f0702030c0d0209110502080a0f021f050c010e0a170111070a025b319702c80e113806041f050202081606081f090308130a10050a0901270c0134c20103135a020231ba1f0504083f070426090135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060101fe01090b0d5e06000180010104021e0301040802020206180301181b02d1018d040204100202020e100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c0500,530)))) else (if page<59 then (if page<57 then (0x4041803012801020712160302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b0708210702030319090305141c080206070a0705040818180902010e09070908011f080302cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c240802031c090305032d070301e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070230f61f0502020f0f0a10050a31600d00,533) else (if page<58 then (0x2d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b080402020618610400,344) else (0x33d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030335aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f660500,407))) else (if page<60 then (0x32cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d70180030132eb0e122049080601018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b76a0300,397) else (if page<61 then (0x2ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c40080134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a06720500,437) else (0x2d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039301020a2011070711080604090101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f0909020505020a0e040d19071f020201860d00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe012120407a0600,479))))) else (if page<68 then (if page<65 then (if page<63 then (0x1001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050102cb26190908101a070103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110807090f0b01860800,533) else (if page<64 then (0x3e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231707110101870a00,487) else (0x141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a02510291100f30050301af121f030431d0281703070717070302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f070307110604100f3803051220060106050301d70a1a04040302d90804200c04060402ca460307110505019401c0042c010303070302b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f070302d90107028908300708050507010401010e010910080304050a0a260b0231e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b02090709030c1907031c090202c9100f11080710070333c907210f110117070f09027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e0201870700,536))) else (if page<66 then (0x1e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c001370304081c0c190404018801b60a3004051b1b135501c70301070608100304080a070811041b02d211130c1206051b02d211130c0f030707090301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100c0a01870700,537) else (if page<67 then (0x1c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e021001870400,433) else (0x5a33951102023e060101e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208070504110707020b041907032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c02052e2d34b9100305071108090331c401b60a1f04050a0e020807120604070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a1805021a02b118270908070a080201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c1601870900,514)))) else (if page<71 then (if page<69 then (0x1801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0134a307050218021e0a071f0a0201a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024001870400,528) else (if page<70 then (0x30010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041001880800,527) else (0x2be1e02040705021a0f050407240c030402891008071905030289180705140503328801cb0806012f0604030903100815060401e130be02e8030501cf290205080403100c110604080403210405150318090c08070702031008150803041f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b00080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c03010838020220010308180801890400,449))) else (if page<73 then (if page<72 then (0x1c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b10708310404070502010d24090e080202bb37020402e30709081f018a0600,457) else (0x1902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c25030501c020020501c11f1c030908018c0700,391)) else (if page<74 then (0x1b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2021040401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a01030608018e0900,426) else (0x100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d06022f8502cb1f09030c08111f090140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e31003050719100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f070232900104101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c03090301910800,409)))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then (0x4400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d129030320083801910400,379) else (if page<77 then (0x1bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb28170321040301960800600101084001950300,448) else (0x2b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010333ef010401b53393020402af1801100402020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e030809012f8502d208190f1811070801400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e1109050201990800,426))) else (if page<79 then (0x1fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f8070302134801990700,405) else (if page<80 then (0x2043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c042908021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d0316050307010202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f03060830019c0700,420) else (0x40010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220043c019f0400,453)))) else (if page<84 then (if page<82 then (0x1f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b838040301a50500,356) else (if page<83 then (0x2d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e06015b31cf0201fd050c020c0202150b0d0d01291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f8110106091706032f8502ce0b1118081107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f00807212001a80600,464) else (0x1f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f80106212f01a90800,403))) else (if page<86 then (if page<85 then (0x2be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c0702030c0913080408110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e01093801ae0600,435) else (0x1f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060202a5071f04020b110701328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d070132ab01f807070a10060201f906051309050231d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202041805011a060232ab01ff070a0709060302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b30400,466)) else (if page<87 then (0x1fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f80106110e0703019907070a07070220080102b00711030502b007070a0707041e080101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411181101b80800,508) else (0x8080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd0400,402))))) else (if page<94 then (if page<91 then (if page<89 then (0x2b70718030333e8010402af010502ab11070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218080401c50400,319) else (if page<90 then (0x20010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f011001c90500,338) else (0x6022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e021001cf0400,319))) else (if page<92 then (0x3389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d80800,371) else (if page<93 then (0x404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10201e40400,308) else (0x1f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020601f50400,289)))) else (if page<97 then (if page<95 then (0x1bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f802a10200,280) else (if page<96 then (0x18e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf02cd0200,280) else (0x19a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d01010199010101960101019102f70200,278))) else (if page<99 then (if page<98 then (0x6b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200,247) else (0x3c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007003c10200,218)) else (if page<100 then (0x1533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014003e90200,232) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014333bb0200,167)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6436 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6436, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6436,0x92c23010007803a01ca0d504c02400ae005,50,0x6b48b821e68601cc9197a22f4c14d454d81071730073c6b880cc23ca35b06c196a92d5a36006be85551dac6418555056132206444782990e321464106bb8740039a11b40cf852b0bc24e40c7e85650842158c0a118fe32026430c878d85⟩,
⟨234,0x19d108883c81e005802b8124022005,18,0x76100ea18ce3bb078197b332465d54bac8d771dac6430c878d8532226438c851904⟩,
⟨234,0x12583c81e0098030815c0920300100060022005,20,0x78221f029400950128094c12680ea090a01d0621052b0bc24e40c80990c321e3614c7e8565⟩,
⟨6437,0x6c842220f807802000e406a033014009a030,10,0x47d8e721dd83cd0bfe0e5632465d5cba99759⟩,
⟨6438,0x690337424b0ce06301b80cc05e028013c09804a024003000f,13,0x14e2116c48601e092010cec157cc8198fd0aca10842b198fe⟩,
⟨6439,0x1a6e125827c130097040018409a0410180080030005,15,0x5e90bb886ac0294272029410810d4017849c819010aaa63f42b28bce⟩,
⟨6438,0x92c35211808003c01d00d504c02400ae005,79,0x228043e0d69279e0f0406119260cec157cc9381ff07c60288c928ca825fc58388b61169225034a8938910221aa3a4487b98a4311e6170c26982a2dee61a4c34186530c835dc00e8aaa0ac22f387ff0555324835c45cc11bd185603a8236852b0bc210842b198fe0e806404b568d7d1b0647949c819101dac6430c878d8532226438c85190431fa15940a1019f039a3600b548d6c⟩,
⟨6436,0x49611808003c01d00d504c02400ae005,47,0x648cbd317000a6a435454d91571f9c64985cc11bd324847946b60d832d5236002b08ed632206444c87190a1ffc30ac075046d033e14ac2f093900842158cc7f074032020734b56990431fa15942aa81423218643c6c28d7d⟩,
⟨6438,0x33fc10107c83c01d00e006a83241800ba05802a413009004501840ae0410180080030005,60,0x6f2330857509e91ada3bb072b18191ec8648cbd097a02f4c02583560ca8139057f45f897412aea3c848b491021d2255f0c4796f71a5461a4c34186421da041c7e71639294c5ab86b616a92d5a3b58c888f05321c6428c8218fd0aca35dc210856331fc64047ff05553218643c6c28f6b⟩,
⟨263,0x49611807803a01ca0d504c02400ae005,56,0x14363a207760f34300e3958c9197a22f405e984e4053529322a6c0838e7e0aaa3b58c888f05321c64286bb8f6b1ae26498c920c2b01d45ab4c82046d31fa1594210856331fc2f380cf8740320c2aa829585e10ac26404c86190f1b0a05086be8d8323ca4e406c001cd⟩,
⟨6437,0x4961a908c03c01d00d504c02400ae005,70,0x98f192703fe0f8c0511576324a519065416822c5a34a8aec91282204435474890f731e86290c4796f7307661a4c33986830c835dc6c2001d1dac6444c87190a1ffc15547b58d71324c649061580ea2d5a641023698fd0aca10842b198fe179c067c3a01906155414ac2f0856132026430c878d85028435f46c191e5272036000e68107⟩,
⟨263,0x24b08c03c01d00d504c02400ae005,40,0x32465e98b80053521aa2a6c8ab8fce324a041c7b599241ffc30ac0750d832d5a35f42aa8561321c6428c820740039a11b40cf852b0bc24e40c7e85650842158c0a118fe32026430c878d85⟩,
⟨6436,0x67444960f907883a01aa0c905d02a410e057,30,0xaaa16602ae856848db16772af86380b4916312c5e61a4c3210ed1f9c5cb8b969639237a5298b5711e527206430c878d851b065aa4b568ffe⟩,
⟨6437,0xd3767fb3a20f807883a01ca0d806a83241800ba05c02c015208a04381400820300100044018005,33,0xb0d0d862ef492497a106cc408c03d003e02c022708b4889229a046c8c47969129e85c2c7708fe830d061908db0fce2d526444c87190a32083ff8b561601⟩,
⟨6440,0xd2067441e80f107403941b00c906202a414e087,7,0x50e4a7a188c29ac4364869944a⟩,
⟨6437,0x6b234819d108003e01e20e807283601aa0c906002e81600a9045021c0c20410180080022005,34,0x586835e02c0492444914d020465a44a7a0ee122d26190a54989022ae43348d819281536649404b048b19505804a4516ac3218643cb5496ad320c6428c820ffe⟩,
⟨168,0x12586a02000f107403901b00d506482600ae0410100060022005,40,0x2c1c56e88b494f80150622cc7414d62e005bdcb7c89c821a6435486d14992b3a2a6c8ab8fce21d4360cb568aaa0a5617849c8056132026438c85190431fa15947ff05553218643c6c28d7d⟩,
⟨6441,0x24b08883e01c0098030815c0a004d0208060022005,25,0xc20a502e8c6b4814a1e685db8c9197542eb26444c87190a32082f38236852b0bc24e40c80990c321e3614c7e8565⟩,
⟨168,0x49611808003a01aa0c904c02400ae005,60,0x2492543c99308b603fe0f2c1e283e3014464a46768ca81a54546488110d5239c43dcc6816f730d26198c341864015064948f28d832d5a00745551903321464103a00bce08da067c29585e1272010842b198fe1ffc35c4c92010731fa15942b099010aaa0508c86190f1b0a35f46c001cd⟩,
⟨6437,0x1a40ce884041e20e807283601aa0c905802a4114087,9,0x1692295243348d819282c025ab0b5496ad⟩,
⟨1333,0x24b0d403a01c80a904c022010005702080c0040018,20,0x32465e98b80053521aa2a6c8ab8fce1b0615542b099013218643c6c2990e32146410c7e8565⟩,
⟨168,0x24b08c03a01aa0c904c02400ae005,54,0xc9381ff07960f8c051192919da32a0b18962f1a54440886a90f72dee61a4c3418640a6a64947b580a81ae264907ff11e51b065ab46c00d7d003a15545550561321464103a001cd08da067c29585e1272063f42b284210ac60508c7f19013218643c6c28107⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6437,0x69bb3fd9d10d403c81d00e405d02e01600a904381c80a00490180080022005,22,0x7368ec203643c0c01119232ea85d64126809511241364a24078021963f3876b1911321c6428c820074⟩,
⟨204,0xd2067472ec24b08003e41e20e806a82e815209004381840ae04902080c0040005,41,0x6b429f02224449003e0d8a3b84654152c2a3c5c54a6798d02dee61a4c331864324a275c4e411c2019847949c8190c321e36146c196ad320c3c14c87190a320835dc5e70074090a1084b5714a6⟩,
⟨204,0x24b08c03e41d00d504c02400ae005,49,0x6491ada5f907ae8f642eac5d6412680940a500308b97172d1ed603306c00d7d0aaa2aa82b08f05321c64286bb8740179c11b40cf852b0bc24e400838c4200e8121461580a8320863f42b284210ac60508c7f19013218643c6c281cd⟩,
⟨263,0x4961a807c03a01c80d504c02200c205702080c0040018,20,0x2e043c0086a8ba322ae14d46bb8d832d5a35f42aa990c321e3614c88990e32146410c7e8565⟩,
⟨1333,0x69b849611004c014006002000c0044010005,13,0x3c110f814a004a809404a6093429585e127206404c7e8565⟩,
⟨168,0x12584601d00d504c02400ae005,43,0x2a1c5470c6f17463b0879a0f033238601cc9197552eb214d4066048500e830ac054046d033e10843a00d771ad85ab40e6852b0bc24e402b198fe32023b58c86190f1b0a6444c87190a320863f42b28142⟩,
⟨204,0x6c8b58e2210fc07d81f20e807283581aa0c105e02d81640a9,7,0x525ca1a144a2e0e5aa4a5296ae⟩,
⟨204,0x1b22ce8892c1f20e806a82e8140098048822010e06102b8100042006,55,0x4c9898f01fb21aa5bdc0660d0519e05980b14912220365500aaa07040e0a36106c0190e32146410c1d987631a86290c6e8fa130cc57b4ad095f031c057345a78faa307261a0c32182a30ca61f8c3390032d5a47949c814a516ce2c7cc86190f1b0a35f46c196a9⟩,
⟨415,0x92c4600fa07c83a01aa0d106482fc170091,8,0x14a655504e7157c25825aa4b5696ae⟩,
⟨1796,0x358e0fe078038010006a03401840ae0500248118040005,8,0x1ec85edc6b681ba02ae3c146bb8c42⟩,
⟨349,0x10481f40e20680328124048005,2,0x73e015d⟩,
⟨83,0x24b08c03e41d00d504c015c080005,73,0x15d1eba5f88bf380781cd01bb40298bf818041c107610c671dd83c0c3730c421856067c06615a12be057b40850d80003a073476b19111e0a6438c8519041aee3dacc3498e01a543e84c3315cd169e3ea8c1c986830c860a8c32987e30ce400cb5694a516ce2c7c2a296a90ab402a06be91e5272063f82b099011b061554c86190f1b0a63f42b28142⟩,
⟨266,0x92c1f00e806c0354192098048815c080018,45,0x10582aa2555059896ef0a9a36106c0186931a8623cc7a0fa130cc57345a78faa307261a0c32182a30ca61f8c3390032d5a52945b38b1f0a8a5aa42ad0d7d23ca4e40c7f05613202360c2aa990c321e3614c7e8565⟩,
⟨1357,0x2280c806301e80e807283541780b805902c01520a00488238114088,6,0x8da92fe22384b649e5944a⟩,
⟨1766,0x8083e01e00e807003581aa0c806082e81600a9050026c130091044021c080006,35,0x4c9898f01fb22084354b7b854d2c52448880d95402d5e2cc4b77983b30ec6290c7a0fa130cc5aa4ae68b4f1f5460e4c34186430546194c3f186720065ab48f294a5⟩,
⟨83,0x12584601d00d504c015c080005,55,0x487090594480abe2aa09f89554259a5a48acf86e6021435c40298b4f1f543e84c3f183930546380c33186730d06194c321003163e52942a28b671b08360cb5496ad1b0000740e6852b0bc215542b098fd0aca15680540d7d028447949c818fe32026430c878d85⟩,
⟨415,0x33a224b07e83e41d00e506a83241740a9048822010e057,35,0x4924a68019f204653d4b9310d92cec45bc8db16012e0e6430c878d8531926190c921067311e61a07f4963f2e8255f0b54986920065ab4a5316ae237a360c8f29390⟩,
⟨415,0x67444960f907403801aa0c906002e8152091044021c0ae006,46,0x99313e303f6492480d14d028904b5cae312fe258245a4aa015542e2a440886a95742dee067caed17411fd246f4abe163f32486430c878d852d525ab8c32986930ec6190c47986831e8619c80194a62d5a360c8f29390⟩,
⟨4184,0x24b11088743200ff07b83b41ca0d906a830017e0b804c02440ae018,26,0x8889226272c157c9f794d029dc50d093015402ac8360c2b098fd0aca15688f2939031fc6404c86190f1b0a61d8a250d7d⟩,
⟨4313,0x12588b444221d07b83c01da0e506c83541a20c806002fc170098048815c030006,36,0x29be4b109e796150abe07fc9f6901a29a053b8a1a154726604350aa810581b0815542b098fd0aca15688f2939031fc6404c86190f1b0a621cc6a18c430725c1ca250d7d⟩,
⟨4534,0x33a224b11088741fe0f907b83b41ca0d906a834417c0ba054824410e057,22,0x6688cab2cc05a50b951249203453408d914ee28685500aaa157823ca4e40c86190f1b0a360ca53144a⟩,
⟨4546,0xd2067444cc24b0d484001fc0f407403941aa0d106402f81740a6052025812208e044021c0ae006,19,0x50c8ad094d62cc04924678161f25883414b0a81ff1b08360cb549868310e6380c321707⟩,
⟨4546,0x92c2000fe07b83d01d00e506c83541a20c805f02f0170098048815c030006,40,0x2402157c90a9258203047084e70a50265e50d0c7e8565155414ac2f0855a31fc6134c3292ff2d4c512886a15501b086350c3210030ac26404b568d8323ca4e40b8385553218643c6c28d7d⟩,
⟨4313,0x49610007c83c01d00e506a8344180098048815c030006,51,0x157c84093cf03f6537cb0f92c42cec492480d14d029dc470886a1550236c43646c2186831926350c62019f0ab463f8c7e85651b00533cb8391b52d5c5834a51186930ca619080194a60ac264042aa990c321e3614b5691e527205aa46c18d7d⟩,
⟨5271,0x24b11088743200f707683941b20d506002fc1700a104c02440ae018,17,0x1434272c551c2af9550273e41609c80d8432026430c878d8531a85c1ca250d7d⟩,
⟨6437,0x88443a19007683a01ca0d0062030017a0ba05c02c01520a104d8244110087,7,0x46d07ca93bc272c53b88f2982a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6439,0x33a226612588b443a18c07f03b41d00e506d03401900c405f02e81700a9053025812208e044021c0ae006,26,0x6780d07195656849248cca23685340b0a9229246048900ff911323ca3610c86190f1b0a621cc7017071f4660e46c19390⟩,
⟨4313,0x24b08003e41e00e80728354180098048815c030006,56,0x2b425980a1911b32cee535880e101a324e2738abc0a50265e51d4aa01434324a525c7d190d9236a5128555052b0bc26380c15183930d0067c2ad18fe31fa15946c014cf2d5c5834a51186930ca619080194a60ac264042aa990c321e3614b568d8323ca4e406be96a9⟩,
⟨6437,0xd483f818c0c005f82e816c0a604d822010e006,7,0x7fc993126027c661a0c3b1864⟩,
⟨6439,0x24b0d483b418c0b6053026012208e044021c0ae006,15,0x186488e131e263a07fc2f093901b08360cc1d986430546194c1c9868⟩,
⟨6439,0x92c3520ed06e034418c0b60530260128091044015c030006,23,0x53b8900855f29ac485492c10182034649c2aa98fd0aca2aa829585e127201584c80990c321e3614c269865⟩,
⟨6441,0xd20674445a22110e83d01dc0d606302f81700b605902c01520a604d8260128091047022010e006,10,0x96b922f28904444a6b131d249207fcc1d9839⟩,
⟨4313,0x12584001f20f00740354180098048815c030006,47,0x4b5c9e614480abe535880c101a32526494aa017172e2a589c86a95742dee436497f94cf29443610b5498fd0aca2aa829585e10ab463f8b57186430ca61a0c349003294c1584c8085553218643c6c28d7d2d5a360c8f29390⟩,
⟨6437,0x24b07c83a01ca0d505f82f016409804882380ae018,26,0x9cf855f0a9a4f2c2ad18fe2d5c619cc151865307261a080194a60ac264042aa990c321e3614b568d8323ca4e40a250d7d⟩,
⟨6441,0x24b07e83e41d00e506a82fc16409804882380ae018,25,0x139f2230157ca7793cf324a1568c7f182a30ca60e4c341003294c1584c8085553218643c6c28d7d2d5a360c8f29390⟩,
⟨6442,0x92c1fc0fd07c83dc1d00e506a830017e0b704c02440ae018,20,0x27c4406080d19292a8e61d8c321003294c1584c8085553218643c6c28d7d2d5a360c8f29390⟩,
⟨6443,0x92c1fa0f407803a01ca0d506402f81780b805b82c8130091047015c030006,40,0x2492587cb1494d003fe3e54a7a9081236846d42af92fe27964b646c018fd0aca1568c7f186430ce60a8c329839314861a0801856132025ab46c191e52720512886a05553218643c6c28d7d⟩,
⟨1796,0x1a9b11688841fc0fd07b83d01e00e507003601aa0b7059829811c08804382000d406102b8124040005,16,0x1eca319c6b6870402ae30c86040ca803fe4ba499792fb1b0a0074c870c42⟩,
⟨1796,0x24b08c03e41e00e807283601aa0b704c02380ae005,61,0x161f03fe4924b14908129a03e542af92e929de4f3c97e992b0e083b58c850711039a6190c15186530726290c340c2b033e1568c7f190431fa15947b590d4325457686c018f42e82436400e94be31ba619c80194a60ac264042aa990c321e3614b568d8323ca4e40b570d7d179c014c0540142⟩,
⟨1796,0x12584601f20f007403941b00d505b82600ae005,43,0x53d4905121c2798157ca6b101820341c10aed1741297c3600c7e8565155414ac2f096ae30ca6374c7a1867200652982b099010aaa6430c878d852d5a360c8f2939021b22f3802980a802840074a250d7d⟩,
⟨6442,0x1a40ce8892c45a1fe0fd071836c18c07f83f01ec0ed073032017c0b7053027c12208e044021c0ae006,20,0x2460444ca6b161f2a1c57209dd0a542c2a4e804de01ff2238420430c85e1272036106c19839⟩,
⟨6443,0x1ac7078038010006a03201840bc0570268124040005,8,0x1cac2fe0bf081570dc630c86bb8c42⟩,
⟨6444,0x24b0c803c01c009e04c024411c08804001900c20570248080030005,24,0x17e833b40ab92c41a54444c90e8ca832561a6033b055f3202360c76b190c321e3614c87190a320863f42b28c42⟩,
⟨6442,0x1a40ce8892c45a1fe0fd071836c18c08083fc1f20f607683981900b7053027c12208e044021c0ae006,9,0x192a2e864e7c88e06190bc260e46c19390⟩,
⟨1796,0x12584601f20f007403941aa0b704c02380ae005,68,0x2492587ca680f9529ea46d0aed192a2c2a4e7c0ff911c21021864c960d84155414ac2f08711039a61c0c4398e031d86190c151865307261a0c7a186720065ab4615819f0ab463f82b099011b006410c7e85651ed639f8b8390d40aaa6430c878d852d9c43645e700530150050800e91b52c1a1c108f293902d5c52986c18d7d⟩,
⟨4531,0xd20668c1e00e807283801aa0b805802a412208f045021c10006102b8124040005,18,0xc958ca80d3046cc33b14d620304068c808ed63218643c6c2990e32146410c7e8e7e⟩,
⟨6442,0x11208843f010107f83e41d00e506a83001740b205802a413808a,11,0x4ef4a7711b528685834a5f17412e865ab8a53144a⟩,
⟨1796,0x49611807c83c01d00e506a82600ae005,73,0x12492c3e649cb1494d023643e54a7791b4236a50d0b0696a625fe52f8c9495502bb464a8aa006190e0864b08d9944a2e0e39f86c20aaa0a56178438881cd2d5c6198c6a186430546194c1c98a430d06374c7a186720065298b568d831856067c2ad11e5272063f82b099010aaa64306be8d80320863f42b2990f1b0a3dac86c8bce00a602a00a1001d⟩,
⟨4531,0x1a9b078039c1c00c704382000d406102b8124040005,9,0x15719ee30d0676910418103614c870c42⟩,
⟨6441,0xd6383c01c008003501840bc0570278124040005,4,0x2ae2fd061a0c42⟩,
⟨6442,0x92c2300f907803a01aa0b704c02380ae005,76,0x2cc02738b9312c41488482888992d9243851209e794d62bb45430b410ced19e064a434c06760abe42040fd8aaa0a561784c871865307261a0c7a12ff297c6374c3396ae28d446cc7b590d91856067c5e7055a31fc007438880533214641076b18fd0aca07346c018692ae84354b7b870430c8400ca530561320202a06c191e527205ab42aa81423218643c6c28d7d⟩,
⟨6443,0xcd183c01c0091047821c10006102b8124040005,15,0x64a434c0ced0cec407080c19011dac6430c878d85321c6428c8218fd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1796,0x24b08c03e41e00e806a82600ae005,65,0x17a42ee21b48328014a153814a0654122913ae186435011222222272098f131d325407ecc9591b321aa5bdc3820f6b21b2361029585e11dac642838881cd30766190c151865307261a080194a62d5a360c615819f179c014c2ad11e5272063f8054056132021554c86001d1afa3600c8218fd0aca0508c878d85⟩,
⟨4313,0x12584001f80f907403541980c005b82b013e098048815c030006,38,0x8e10f9527784fb430c85e1305460e4c34019f0ab463f86c014a230ca5aa4aba18642af0533cc349003294c15546be96ad1b0647949c816ae29a063f42b2856132026430c878d85⟩,
⟨4546,0x49610007c83a01aa0c005f82dc13a09804882380ae018,32,0x244c4444c9294972a8e1568c7f183930d046d4aba14cf2d5c5834a51186930ca619080194a60ac264042aa990c321e3614b5691e527205aa46c18d7d⟩,
⟨4313,0x24b08003e41e20e806a830016e098048815c030006,43,0x486c8898fa32d2241508e1055f21b24068a6814f42e1646d48dc957421a863f42b2855a31fc60e4c3414cf2d5c5834a51186930ca619080194a60ac264042aa990c321e3614b568d8323ca4e406be96a9⟩,
⟨4184,0x4960f907b83c41d00e506c83541800b604c02440ae018,40,0x1f4246d882c1396277a53d0b859550286846d4a2517071b085aa4c7e85650ab463f8b57186530cc6350c1c98682c1a5500c321003294c1584c8085553218643c6c28d7d2d5a360c8f29390⟩,
⟨4184,0x12584001f20f10740354180098048815c030006,35,0x649ca9615262e2a589c86a96f720b04364b5312ff299e5288b54855a31fc5ab8c32186530d26340c331003294c1584c8085553218643c6c28d7d2d5a360c8f29390⟩,
⟨4313,0xdd483f81c008003081600ae04d020808003a005,5,0xf641ada5dcc0a3814a⟩,
⟨4534,0x24b08c03e41d00e506a82600ae005,66,0x74381ba15ee35cc34917b330323d747b217e32fc25f9c37686980a5043645fc0e681d843c0c3738c32195046e473f05e11b065ab476b19111e0a6438c850d770e225ab8a530c421856067c2ad11e5272063f82b099010aaa64306be8d80320863f42b2990f1b0a07347b5972d2e5c41605e700530150050800e8704⟩,
⟨4546,0x49611807c83a01aa0b704f82600ae005,69,0x14d020a853c49cf8ca4258c44886541626220843640ff85282102406035005e12d523c14c87190a1aee1c44c32983930d03108615819f0ab463f86c0190431fa15940e68f6b2e5c41605e70053003a1c10b7b90d42d4c5834a5f1574236c6190c6e9867200652982b099010aaa0508c86190f1b0a02a0b568d8323ca4e40b570d7d⟩,
⟨5271,0xd4d892c1fc0fc07d038019c08003501980c2057024810404001f,23,0x32ac4e70b7e0d9c39f0bd298131cac3d747b217e62fc45f84bf3867a19da59dc6c28f05321c35dc5e70c42⟩,
⟨4546,0x24b08c03e41d00d505b82600ae005,50,0xa3211042d02525c33b11c22ae8435076b190a0e220734615819f0ab463f86c0190431fa15947b595a12e5a6380b971058179c014c00e87042d523a44b7b91b630c8400ca530561320215540a1190c321e36146be80a81b0647949c816ad⟩,
⟨4313,0x133092c45a0fe07d039c1c00a604f826012c09104402000c205802b8104030005,24,0x2cee32ac88210d903fe14a080c06a00bc24e4000e85551e0a6438c85190431fa15946bb871132026430c878d85⟩,
⟨1796,0x12584601f20e806a82600ae005,60,0x2038444ca4b921b0cec157c86c931d1f464b34aaa10d523843a44b7b91b62b425cb8b968f6b20b01c106210c2b033e60e4c70183b30d0619080194a61b08360cb5496ad1b0000742aa85611dac6428c8218fd0aca15680540d7d028447949c818fe179c1c4402981cd32026430c878d85⟩,
⟨4313,0x353623007903a01c00da06c032412208804382000c2057020808003a005,10,0xbf106e82edc19500a50ca8257a34a87f48d85⟩,
⟨4534,0x92c2300f0074035416e09f04c01900ae005,56,0x3016648c5ba8eee187006e86b20c421ae830ac86c8c0803fe14a084090180d40178400e855a31fc1c446b88b9832203b58c88990e32146410c7e85650e08014c0e68d802d5235b086a186830d2400ca4c8561320215540a1190c321e36146be80a82d5a360c8f29390⟩,
⟨4546,0x12586a42300f007403941aa09e04c02380ae005,43,0x44449cb922725c65804615992c1b0615680540d7d23ca4e40c7f07111ae22e60c880ed632226438c85190431fa15943820053039a3600b548d6c30ce60e4c340e7e2d584be42af99013218643c6c28142⟩,
⟨4534,0x49611807803a01ca0d505b82600ae005,44,0x22d25804615992b204647088db0e7e0ab463f83888d711730644076b1911321c6428c8218fd0aca1c1002981cd1b005aa46b6188f30d0400ca4c8561320215540a1190c321e36146be80a82d5a360c8f29390⟩,
⟨4546,0x34da22d10e83c01ce0e005b829813e091044021c10006a030815c040005,10,0x8d98c2b03fe3e608409018321e361400e990a⟩,
⟨5271,0x69033a224b11808a04420ff07a03c01d00e707203441920c605b82c01520a604e825c128091,16,0x139c4b08522165e25b2482890e13cc28905358a88146a2aec5264c6212bd⟩,
⟨6437,0xce8892c4601fa0f703f81f80f807803a01ce0da06883381920c605d02dc14c09704882000c205702080e804001f,28,0xd20287436908a0113821f046814ff1dcc51a83450a4613ae273896095a13218643c782990e1aee2f387488ca8257a3614c851904⟩,
⟨6437,0x19d112584001f00f007403901b00d506482e816e0a904e824411c08804382000c205702080e804001f,43,0x4cbca3212d729fe5120a7114dc2b744f3cc9294972c1e58388b492bd22043e607f490672d522aa8c86190f1b0a4350c33986931926380c6218e730ca623cc3416f730c8400ca4c8d8323ca4e40b5692f9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨6439,0x11803fc1d00e7067831816e0a6,3,0x51a8b411576⟩,
⟨6442,0x21d07703781b40cf063024411c04e,6,0xb2a12c419ca339cc48989c⟩,
⟨6437,0x92c23010007803a01aa0b704c02380ae005,79,0xde4bf10ca8013e1bb477092c41a54482c889921c27985120a6b150c32544fa4c938ced03642de48d99929325831086ba0c2b324a3610555052b0bc235c4c331869316460e42af86980cec4708b7b91b630d0619080194990ac25ab46c190d417306440c88990e32141c10b548d6c0e22014c2ad0d7d23ca4e40c7f00a81dac6410c7e85551b0015940a119013218643c6c281cd⟩,
⟨6437,0x49611808003c01d00d505b82600ae005,68,0x278e5978b079258257a482c8b48fe924384f30a240c2b29ac64ac80d1023324a2aa829585e11ae26198c34984d3188639cc32988f0abe4708b7b91b630d0619080194990ac25ab46c190d417306440c88990e32141c10b548d6c0e22014c2ad0d7d23ca4e40c7f00a81dac6410c7e85650aaa07346c019013218643c6c28142⟩,
⟨5271,0xd20674449623011688a044221d07f83f41e00ed07403901b00d506482dc1600a904e8244110087,19,0x480492c121c1f305370a4b92e722043fa4b5490d4309a6310b7b96ad25f25abc9e793d8⟩,
⟨4534,0x24b08c03c01d00d505b82600ae005,66,0xc938ced236664a461594972b724f60ba213cf2d5e5760aec99250d3019d82af91c22dee46d8c7a18e730d2619cc34186530c8400c86a14991b065ab42aa8aaa0a5617842b0855a015035f48f2939031fc2f3838899011ae22e60c880ed63218643c6c29911321c6428c8218fd0aca05083820053039a3600b548d6c⟩,
⟨5271,0x364214107c03c010006a03201840ae037,11,0x286c7440eec1e68601c72b19232f445e80bd30d77⟩,
⟨3434,0x24b08c03c01d00d504c01900ae005,63,0x43648d805280f7a1a2845d89cf1856286c5ba980b2f34648c7340ee81ddc3ae06b509200d58525c6c18f042d5a35dc43a0555155414ac2f085610ab402a06be91e5272063f85e70711320235c45cc19101dac6444c87190a32081c100e68d802d5235b04eb89c8236c63f42b281423218643c6c28053⟩,
⟨263,0x24b0d403e01e00e80720354130091030815c082018,24,0x12403bac083905b1aee360c29585e10aaa6438c85190431fa15942ad0d7d23ca4e40c7f071132026430c878d85⟩,
⟨4313,0x24b08c03c01d00d506482600ae005,65,0x13cc2402535890a9258203407ec98f160e0c324be48b4853422043fa486c8d84003a2aa829585e10ac215688f2939031fc1c44c808d711730644076b1911321c6428c8218fd0aca3600b548d6c236c61a4c1d984d30ca623cc3410d52dee6190083870400a602a00e68e7e1ad45ab42aa81423218643c6c28d7d⟩,
⟨263,0x12584601e00e806a82600ae005,64,0x1804051c0dd0528195034a835011221f424c7898e81fb16f246ccc958c421ae830ac86c90d530725bdcc1d986630d061900838e7e1ad446d85cc05e11ad836106c196a92d5a360000e85550ac23b58c881911321c6428c8218fd0aca15680540d7d028447949c818fe0e22014c0e699013218643c6c28704⟩,
⟨3434,0x34dd9d10d483e01e20e807283541740b005202040c2041,19,0x5444a9614d02e1650c87b28f5e1e682e945d20ba31ed66444c87190a32086340c3316ac⟩,
⟨3444,0x1c0080030815c0a004d020808003a005,5,0x17e20dd05db832a014a⟩,
⟨3434,0x24b08c03a01ca0d505b82600ae005,55,0x311079a18071cac648cbf197e12fce1bb434c05281ae835a86190ca823725128b560e7e0bc247949c80d771b06158476b1911321c64283888053320252646210c2b20d061a482e0d7d020e5ab4b548555321802a06b887041b006410c7e85650284643c6c281cd⟩,
⟨4313,0x6b203520f807883a01b00d505802601220810308104030005,33,0x12d525f214d00a50ca82ee64ac4b5799231ebc3cd05d20ba31ed663f8c809911321c6428c8218fd0aca639cc3298d030cc41a0c3496ad2d521554c86190f⟩,
⟨3444,0x92c43a19007c039c1c00b7053027c13009104402000c20570248104030005,48,0x21025d879a09aa300e3958c9191222fca5f8cbf097e7195017d46ba0cf7186833b4882162703f614a084090180c321a802f093901aee63f86c1801d0aaa3b58c88990e32146410c7e85650e226404c86190f1b0a61c06210e91⟩,
⟨4531,0x6b1c2c20f807902000d4066030815c092041,16,0x150e31645470ec21e683c0cc8e18071cac648cbf197e12fce35dc6b61911⟩,
⟨3434,0x12584601d00d505b82600ae005,55,0x444c80e121d19da32a0695067a0dc61bb48d986980cec157c6ba10d91d225bdc6b50c42185641a0c1c986930d0619082e10d41b065aa4b5685551dac6438c85190431fa15942ad00a81afa05088f2939031fc1c4402999013218643c6c28d710e0836000e68107⟩,
⟨3444,0x12584601d00d504c02040ae005,50,0xc6794392a485838b8595122e04514496716af21d4416c8018f651ebc3c0079a10d9174a2e905d18f6b23ca4e406bb8d832d5a35f42aa856132026430c878d8532226438c85190431fa15940a100a800a635c43820d80039a041caaa0d6a⟩,
⟨4313,0xd2067441e20e807283601aa0c905802a4122087,7,0x64a0866960125805aa4b5696ac⟩,
⟨4534,0x1b210a083e010006a03201840ae049,9,0xc441e68601c72b19232f445e80bd30d77⟩,
⟨5271,0x92c2800b6053826010006102b8104050018,32,0x2ef05e601d284eb0a1e1a60294065012f80f5035288c1112a1ef43d80555155414ac2f093900ac2275c356071132022720c7e85653218643c6c28bce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2716,0x125887432018c0a003c41cc0c805b029813e09804882201000570208080030006,36,0x2c2a07eca86931d20a8446045b0a9c161a1a9836906500a50406030c86a01b08360c2aa8aaa0a5617849c805613202640c5e709d7139063f42b2990c321e3614c1d9887⟩,
⟨2716,0x92c1f00f107403941aa0b604c024410006102b8104030006,54,0x90e120a29e8224844e0ae70da41a2833b055f153860e4c15186830ca61908299497236c30ac86c944a2e0e39f86c188740aaa3b58c830aaa0a5617842b09911321c6428c82055a1afa47949c818fe179c1c44c808d711b00275c4e418fd0aca6430c878d85⟩,
⟨4313,0x7903c41d00e406d03601920b00548244110087,7,0x623cb7d913021aa436886692c0⟩,
⟨5271,0x4961a807883a01c80b60548260122080030815c082018,17,0x17a63246525cb80105320b6360c43a05553218643c6c2990e32146410c7e8565⟩,
⟨6437,0x69033fa21d0a003c41ce0c0053024410e08002080f0070020,6,0x82a150f116c2c3435306d2⟩,
⟨6440,0x358e14107c02000d406102b8124082037,11,0x31644fb8f34300e648c8db17a22f4c35b0c888c42⟩,
⟨83,0x92c2300e806a82600ae005,66,0x65414f10dc6482c34c121c289014a029a08920ca022705739925325046cc86a8e912dee6198c321497188430ac86c8a9c1ae8275c4e40d6a020e35c43820711179c014c2ad00a823ca63f86c196a92d5a36006be801d039a1554c818ed6320c2aa829585e127201584c80990c321e3614c87190a320863f42b28142⟩,
⟨168,0x24b08c03c01ca0d504c02400ae005,5,0x1cf295c530c6be8053⟩,
⟨263,0x24b08c03e41e00d504c02400ae005,27,0x3a82390c2b1dd452d46bb96ad1afa14ac2f09390321c6428c8218fd0aca014c3a001cd0842158c0a118fe32026430c878d85⟩,
⟨168,0x12584601e00d504c02400ae005,40,0x1adc3620376980b2fce648c71d048f1ad25c007570ebd295e073c08380a808421d0078216ad1aee36006be81cd0ac663f8c808ed63218643c6c29911321c6428c8218fd0aca05087540053⟩,
⟨263,0x1a6ece888c41b40ba05c02c013609104081c40c2018,4,0xa8a2d0c5d10f6b⟩,
⟨263,0x12584601f20f006a82600ae005,53,0x15f016861d1c38887570dda041c7af076e0364059472a8bf8180406e8bf397b71884648c61c0c2b1e4e3ba8a6294c3299852d4a530f3c272035dc6c196a92d5a36006be81cd0ac2640476b190c321e3614c88990e32146410c7e856502843aa002980a8⟩,
⟨463,0x24b08c03c01ca0d504c02040ae005,52,0x1c743acc7318e8217f006e86950fa40a8452942a28b6717303dac6b60d832d525ab46c005550ac26414c8199100ab402a08f2939031fc6404b838d64188430aca570d7d1d50014c0838e7e32226438c8519041dac63f42b281423218643c6c281cd⟩,
⟨2716,0x7c03c01c00d506082e816e0b0054829014009b048822010e040,5,0xb3122a2411886a14a5⟩,
⟨3434,0x33a20f807801e00d0064030815c092005,15,0x6e85fc0c381cc63ab46b20c4232226438c8519041dac6430c878d85⟩,
⟨3444,0x6c842f214807801a80d0064030815c092005,10,0xdd0c3817f03bb072b1923300a602c6bb8c42⟩,
⟨463,0x12584601e00e506a82600ae005,33,0xc381d6606e87410c03188836246ba0d6a039e35906210c2b295c5c1c73f16ad1afa073476b190c321e3614c88990e32146410c7e856502843aa00298107⟩,
⟨2883,0x24b07c03c01d20e406a8260122081030815c030006,52,0x263c4fb080201fb24924068a68144822a25c44b12947830cc60f4c3e187b2df82d382a10b43294a15145b38b981ed635b06c20d832d525ab46c005550ac23b58c82990332206444c87190a320863f42b2855a1afa47949c818fe32026430c878d85⟩,
⟨2968,0x67441f00f207483901920ba05802a412208804382000c2057,33,0x9ad289e5414a6811511eca3c8482a90d42932359c6c489c830162880c918d692e0061a4c3a8ebd295e52cca5a0d6c1dac6430c878d85321c6428c820ea8⟩,
⟨2716,0x69bb3a20f807803a41c80e006a82e816e0b00548280136091044021c08003a,16,0x2e224924b7b987b20342a7455414d0166251208230a9c21a85ab4a528b67⟩,
⟨4313,0x3e01e40f007483981c80c8,3,0x62f8b7c162c⟩,
⟨3428,0x36fd9d107c03c01c808003401980c806102b812406e005,16,0x1ae8284c6b20d6a1ca835b0c88990e321464105128ed63218643c6c28c42⟩,
⟨3444,0x4960f8078038016c09804001e00d0065030815c09202d0120084030005,35,0x14a02fc05f509ea14806010c03037425f854c17e72f6e5e683b61923114830e079a0ead0bc24e40c808ed632226438c85190418842720c7e85653218643c6c281b2⟩,
⟨5271,0xd9083c010007903401940c205702200dc05a024,9,0xeec1148648c3b49808301639ec50d8d77⟩,
⟨1765,0x24b08c03c01aa0a504c015c080005,66,0xc3d940d1ebc4188a85015c0dca648c4520c381ae83cd0756949711245340a2407801dac64185551911321c642862114a516ce06c86b209c81538151429585e11b003a4486c8ea81e0835dc6158b98168600740e781070ab447949c818fe0150014c2b099010aaa64300e68d7d2d5a360cc8218fd0aca0508c878d85⟩,
⟨1765,0x12584601e00d504c015c080005,56,0x264c4c780fd901b2b9a2d3c7d50b5230fc60e4c15187630766198c33986830ca619082906e5153852942a28b671b085aa46c0052b0bc251e0b1290d917302d0c00e855a23ca4e40c7f00a831fa15942b099010aaa0508c86190f1b0a07346be8d83039e041cb568053⟩,
⟨3428,0x36fd9d107c03c01c80c004001a00cc064030815c09204101e00e8040005,13,0x6c1124046d86b50e541dac6430c878d8532226438c851904⟩,
⟨3434,0x69bb3a20f807801e00d0065030816009204101d00b4048005,13,0x367013e648c4900c381e683ab476b0b7932226438c851904⟩,
⟨3428,0x1b7ecff67443500f807803901800b705802a414c091044021c10006803301840ae04902080e8040005,27,0x2290776076732466018c058a6b151c39ec6b501b21ac822703c0089222a241546bb990c321e3614c88990e321464106211499⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3428,0x12584601e00d505b82600ae005,60,0x243a444c6540d2a0dc61bb434c06760abe60e48e1186830c835907820d77320c2aa829585e11d503108a3c0bce23663a4486c990e32143b58c9587110dca30ac5cc055a23ca4e40c7f0561320235f4b568d83320863f45a181cf020e014c00e80a80aaa6430c878d850aca05080e68d80⟩,
⟨168,0x92c2300f006a82600ae005,44,0x3016648c5ba8eee12401ab0c9409c81ac81c445e706e518562e605a181cf020e156805411e51ad863f86c196ad1afa00740e6852b0bc24e402aa856132023b58c86190f1b0a6438c85190431fa15940a10053⟩,
⟨263,0xa403c81cc0e403c81a80d006102b8124022005,8,0x1caa2fe003502cd090a01d06bb8c42⟩,
⟨463,0x4961c0054826012208103c81840ae018,13,0x542294a15145b38ba31ed66430c878d85320a640cc7e8565⟩,
⟨168,0x49611806a82600ae005,56,0x153a15145b389c816e228440e78421020e602cbdb992318846200c348f001e0630ac6d714c229885324a6314ca296053200540ea800a66444c870ec332143b58c8218fd0aaa158c2958565028407342f093901ad863f8c80990c321e36146c196a91e085ab46bb8d7d⟩,
⟨263,0x23008c83e41d00e006a83241600a9048022810007103081600ae020,26,0x7bc842021da123c69506ed1ada3d90ba091bd2af858fcc7e18fe32026430c878d852d525ab4bb317e32ec45ab8a53127e⟩,
⟨322,0x3755a6d12585201f20f006a82a410206a030815c032005,23,0x19863382d5185646f468e8f6b065e17848f29390321e36146c18ec21e0635dcb5699111ddc6438c8505b7⟩,
⟨263,0x369db2108c83e41d00e006a83241600a9048022810007103081600ae020,10,0x8720f7830d2041c78199232ecc35dcb5694a6⟩,
⟨263,0x69b449611907c83c01d00e006a82a412006a02b8080032005,29,0x661870319c16a8c2b020e05082db832f0bc247949c8190f1b0a360cbda17631d843c0c6bb96ad322238c0c8e0eee321c6428c919766⟩,
⟨234,0x33a224b07c83c01d00d504c02400ae005,37,0x1926179c46f40848c2b01d464182390aaa084215842b1852b020e1d007770e30321c642876b19040bc247949c818fe32026430c878d851b065ab46c00d7d3238648cbb300a8⟩,
⟨265,0x35359d012584401f20e806a82c01520900388080010005,17,0x10ed2c7230b42430d2a009c11ccc8516a9159810847bc98fa31f663f48f29390⟩,
⟨322,0xfd07403941aa0cd05c02c015208a,2,0xb0491b4⟩,
⟨461,0x8003fc1f20f407903a01ce0e406783181700a6,3,0x5188b8b9682⟩,
⟨234,0x24b07c83c01d00d504c02400ae005,70,0x3768e3c1ada3d900e6910421aa5c000a10c3001d030ac8de95f01eba125c63e8ec51d880338083848f00a81718718190e02123bb016884991ef21084c7d056531f61d48c7e80ea24fc0cbc2f091e5272035dcc86190f1b0a360cb568d802f8a5d80bb717bf2ec25fecbab17632fc65d886d7191c32465d980540d6c2d525ab8a530d7d⟩,
⟨263,0xd36092c1f20e006a83241600a9048821c0c0019,3,0x16a0b1c8b21⟩,
⟨263,0x24b07c83c01d00d504c01800ae005,66,0x1b201600ca0349c449863b0ad2487c912039f12ba2d8c889929e0eae40707d58cef1a5432a80de028200c231742d682d5185a041cc1c990530d02aa480185652b5e2b30c7e8ed8320864287fa990e1dd837a87180e34065e17848f293901aee35b06c196ad1b005d80bb217b42ec66470c919766015052986be80ea⟩,
⟨265,0xdd4ed3b64224b08c83e41d00e506a832415209103881840b0057,38,0x281051f15f03a2c6b690571ec830207b995502e823c848b798642af86364c481153235a39a0a2517071cfc3610b5496ad2ecc5d94c0c97602d5c52988c08f6b237a360c8f29390⟩,
⟨463,0x19d112585801f20e806a834419209804881840ae019,18,0x38285860dda33dc67692be1a5436146c0190a32083dac8de8d7d1b0647949c805b7⟩,
⟨265,0x19d112584641f20e806a832413009103881840ae019,36,0x2e823db0a5f10ed22be073cb8001090b6e3610b5497e32ec45ab87610ed63218643c6c28f0332465d98b5699111e0a6438c8519041aee4604b1c91bd1afa360c8f29390⟩,
⟨265,0xce8892c1f20e806a832413009103881840ae005,44,0x197a1ba07ae8705195057c05e712bd1a54067c87105610aaa04247b591bd2c7246048f293903202360c6c0001d2fc65d88a530d7d1d843b58c86190f1b0a3c0cc91976601505ab4c888f05321c6428c820d77⟩,
⟨415,0x34dd9d107403681740b0054824411008704081c40c2018,4,0xa8a2c7c5d10f6b⟩,
⟨204,0x19d112583e41e00e806a82600ae005,46,0x6607110eae1bb40cf85610aaa300803b82f9037401a461c0c67188430ac0848eee321c3b08c850ed6320835b0c80990c321e36146c196a91b0035f400e97b42ec65f8cbb1191c1e06648cbb300a81aee5ab40750107⟩,
⟨265,0x11804641f20e807003541920b0054824411408703081600ae020,21,0xf641ada3c1437686f01a545d047b58fe92af846f4b1c8d772d525ab4bb317e32ec45ab8a530ff5⟩,
⟨415,0x33a024b11208742320f9078035419009804881840ae048,38,0x6b686ed1a543d907b58fa12be22ca894f0bce1aca3bb8782990e185a30ac6bb990f1b0a360cb548d8032465d98bf197622b5e1d282db85651fea3de4c7d18fb31fa47949c80d7d⟩,
⟨463,0x37adac712588a044217a0a403e41ee0f006c83541740a904081840b005702480e8010005,31,0x2da076b95c218ce50d0032944a2a865550b8115782e2e2a907b20f5d1c7838ec5d10c381ddc3c14c888d6c3218643c6c28f03324635dcb5694a6⟩,
⟨1346,0xd3604640e206102b8124032008,7,0xa0862e8c381aee35b0bb00ed8⟩,
⟨1765,0x34d99d0125889043a10007c8368122040,7,0x2ca894f0aa223ca4e4056615af⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨463,0x674049611907c83c01d00d5054824410206102b8124032005,57,0x431954224c0a114322dee5c5c7b20f5d174a2e90372992028b63ae87760542320a2aa476c190a321c073ca6794a21ed635dcb5499232ecc6030bb017b42ec65ab856600fc0b6e6190c32986730cc61a48018f7931f463ecc7e94a62b5e5ab46c191e527200b5419785e1⟩,
⟨1757,0xd63e74049621d0fc04641f20f007403801aa0a904001840ae0490100064020005,54,0xab997432aa805087ae8c8919501b741fe8cf01ec801784878ec71d8823384538cf71ada3008633990a0dda01902a10c381ddc3c148f293901aee35b06c28d8310e8648cbb317672ec0604cbb097fb2f685e44bb197a42ec85f8cbb114a60b6e0b5419785e1⟩,
⟨1797,0x1ba9d36674049622410e84641f20e006d02a412206102c015c080020,24,0x1ada1bb06950f641eba3e84af895f0253c1b945510d832ecc5f8cbb10acc2b5e3fd47bc98fa31f663f48f29390⟩,
⟨2717,0x6ea769824b08c83a01c00d506682e015208003081600ae05002480e8040008,22,0xa10f5d1cde197416605e318041a6037686e80bc247949c80d6c1b065d98bb397602f685d8cbf19762⟩,
⟨204,0x12583e41e00e806a82600ae005,77,0x16f7028444107ae81fb0cba051899291b20c764e4490f9224222640706778fa1186834a854e8caa028a16805e7070532403ae875b854215523b60c85190e0dba073c16a819f02126374c1c984630d26198c33986830c8400c7fa8f790b6e63e82b298fb0e9456bc56618fd0198041c24c00ea065e17848f293901b065aa46c0001d1e06648cbb300a81aee5ab4a530d7d⟩,
⟨204,0x92c1f20f006a82600ae005,27,0xb542a105651d6063f476c1904185a6428c8719111bc6530ca5a8f2701983cf019785e11b0035f478199232ecc02a06bb96ad⟩,
⟨234,0xcdd65d8496160070026012008003881840bc058,4,0x91e1bb42108740⟩,
⟨263,0x19d112583e01e00e806c035413009102b8100030006,18,0x3730b1f02144e406c20d832d5236002b08ff50aaa35f42ae0b6732026430c878d85⟩,
⟨263,0x67444960f006a82600ae005,57,0xa9c020e15707fa80ea2e0e15842aa85630a563a084e405a11adc35c85b38a1b150e36245c28e3a1ad23a586b88f341ddc38c0c88990e1d84642876b19040bc24e406b618fe32026430c878d851b0636006be801d30125d90bf1976232383c0cc919766015035dcb5680cc⟩,
⟨266,0x6d3b643a9ace8092c2200f206d03601600a904c02400e2005,25,0xfe929183ff8a5b8c2d090c34a8027047305a21d48210832f0bc215947bc98fa31f663f48f293901552642856615af⟩,
⟨322,0x35211907c03c01c00d506082e81700b0050026c12208804381c80c005a02c0150080038,30,0x73d8a161bb2273453b8b311ed63ea85a7183930546198c34186530c85d94c0497641b4e5aa47760f341c683b60c85190e1c606470c919766⟩,
⟨266,0x92c1e00d504c01800ae005,64,0x1ed62cb46c48d2a00d80a0816a8c2d296e3aa080c90031faa050894f0ff502143b0855494a71db038142d4190a0b4216e06be190e1e683bb07180e34065e17846b60d4a1b065aa46c00d7d2ec05ed0bab176330125d90c8e0f0332465d980540d772d5a033056615af0aca3de4c7d18fb31fa041c8f29390⟩,
⟨322,0xdd508242f016008d03e01e00e0030815c07402000d8064022005,28,0x17ae00886340e7b0efe195004a0d881504178c6b706980dda1ba02d08e3a091e3cd077602d109320cbc6bb8d6c1a945ea007e05b7⟩,
⟨415,0x6eab6f9ac70bc03e010007103501680b0038,6,0x5388e961d84647079a1911⟩,
⟨463,0x33a024b10883a01b00d506482000e206b02b8100050010,18,0x695129a121e4a781fe8b683218643c6c28d832ff65e4421098fb31fa3b5c45388ce⟩,
⟨463,0x6b1f3a024b08c83e01d00e006c03541920a903881ac0c205802b8080020005,43,0x4354b8010cd191c5abcb3592bd2bfa3d746540bac028a073c2f08d851b065aa4b5688742ec6604cbb08acc1ef263e88f29390084263ecc7e8f051aee38e879a19232ecc3b107638e861d146444c850ed8⟩,
⟨415,0xd63e74049611907c03c01d00e006c035415206102b8080032005,31,0x30ac62b81cf1db0067c2d08e3a1e683bb8c888d6c321e3614bfd97631e0635dcb5685b702842b30bf1976230125d90bb3976032465d98bb085e1⟩,
⟨463,0x12583c01d00d506082600ae005,48,0xde01b987b58b4e1f424a785e70d842d5200742db98661f9e529cc85190e033e35c47fa842102841d28085056515980330bf1976230125d90bb3976032465d98bb080a81b0017846c18d7d1ef263e8c7d98fd23ca4e40ad78107⟩,
⟨415,0x92c1e00e806a82600ae005,49,0x10f70de0160c5c28ba31e6c3ae85b18d65039e61a47e794a71db06428c87019f1b0656bc6b885b71fea10840a1074a0214159456600cc2fc65d88c0497642ece5d80c9197662ec202a06c005e11ef263e8c7d98fd020e47949c80d7d⟩,
⟨463,0x6b1c2320f807803800d006102b80e8040019,24,0x1a381bb455209ce1adc35e050f85c81c74362079a0eee322235b0c06176030125d90bf197623238648cbb305b7⟩,
⟨1411,0xd3604640e206102b812403200a,2,0x2a102d5⟩,
⟨1411,0x6b1b3a024b08c83a41aa09804881c40c2057,31,0x1bc07b58fad167252cc6168583253c2f386b2832f0bc2360cb568d802fc65d883a505b70aca3fd47bc98fa31f663f48f29390294e6428c870d7d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨204,0x4960f006a82600ae005,68,0x1f48503c94f0d2a1ec82a887ae82ce1c802e1453285c80b420b5479b1920185a3bb075b8eb21d5e160ca538ed8321464380e78ea8033e3fd421081420b6e1d280850f7931f41594c7d95af159863f408380cc065e17848f293901ad8360cb548d801afa5d84bb397602f685d8cc0497642fc65d8878199232ecc02a06bb96ad⟩,
⟨263,0x1ac60a403e41e20e807283541900b005482280e406902c0140010005,15,0x6c01650caa0fb246e473f08741dfa3b60a53990a1e785ab8616990e⟩,
⟨266,0x369db21d63092c41214808f04401f20f107403541900a904801600ae0500100050010005,29,0x8bb074a21f41c000950c4a1480601002200780b305f60e6d020e01380b1806623ca4e406bb8d83159830b421098fb31fa6410c85190e⟩,
⟨322,0x10007c83d01e40ee074039c1c80c605c02dc152087,3,0x5188aba90d4⟩,
⟨415,0x24b08003e41aa09804801800ae005,68,0x74a1a2c34c8509070418947b209cd004400f00e690d5028406c80b291042d0239b4b8111b919de32a8242048302141d4821097612ee85d80bda17562ec637a8c8c94ca1c680330a538ec21db03c0c6bb96ad31f603f0b5705ad05aa30b48de8d7d1b0647949c8056531fa6410c85190e1c603600c8e19232ecc02a019785e1⟩,
⟨463,0x1b4ed90eb183e014808003dc1e20e805802440b00570280124088008,8,0x25905498677971517e83a0816182c7⟩,
⟨415,0x12584001f20d504c01800ae005,58,0xa7a08932e04010cb8a8caa2a4c54948e80d2a039e06cca6798d030d26198c321003033e0b542d68c2d237a0cbc2f091e52720360cbda17631bd4532871a00cc294e35f47610ed81e0635dcb5680fc0aca63f4c828aa92b5e2b30c82190a321c38c06c0191c32465d9805416ae⟩,
⟨415,0x92c1f20d504c01800ae005,54,0x994867813781a485820b0d30e0273436918640d9c2b807e796ce0b403d907ae858e0b9a38145b1972e2e5a37707b5819f1e78360cbd217641dfa37a8c8c94ca1c683c0c6bb96ad01983b60a538d7d2b5e1594c7e9904321464387180d803238648cbb300a8⟩,
⟨435,0x24b080035419209804801800ae005,59,0x570802813f0116a19e01e183d4048e02586778caa009c58c4b178d2a236e43888f293901b065d58bb18dea3232532806614a71afa3b0876c0f031aee5ab45548acc0b4238146be0f34033e38d0ad7875205a21084c7d856531fa6410c85190e1c603600c8e19232ecc02a019785e1⟩,
⟨435,0x12584001aa09804801800ae005,48,0x237239b46550e7b1e3e03a402e0c6f185a06cc1688421065e17848f293901b065d80bda176330125d90a6500cc294e35f47610ed81e0635dcb5698fb0b70168479a019f1c681594c7e9904321464387180d803238648cbb300a8⟩,
⟨435,0x92c2000d504c01800ae005,35,0x2d38c33129e200606cc8f293901b065aa4a650f031aee5ab406614a71afa16a02b298fd1bd438146be0f34033e38d0ad79904321464387180d803238648cbb300a8⟩,
⟨415,0x4960d504c01800ae005,29,0xa681ec83d74af795ee036638142d085b81af83cd00cf85652b5e63f4c82190a321c64647180e341b006024bb2191c32465d9805400cc⟩,
⟨435,0xdeb6b1f3a224b10888242c013608f03e41e20e8070035415209004382040c20570280080032005,70,0x1e903a509dc21f058585e71596166c7a18421139055500218096073c3d900a10631039a5a0486a9707071c00886768cf01d041bb03750bd617e814805fc0c021806302002f816300d235b06a519012fb05ed0b5714a632223c1407e05b732143b0876b190c1e06648c6bb96ad05aa30acc8211bd1ed6360c8f29390321e361419785e1⟩,
⟨435,0x6f5b58f9d1125884441216009b04781f20f107403801aa0a9048021c10206102b8080032005,38,0xaef8f5d16ce639c7210ba5319e3d90a9301cd2d02441086a9700237233b46540c34186434a80d9990c2d5a648cb5714a61e0a35dcc850c2b320846f47b58d8323ca4e40c878d85⟩,
⟨435,0xd63e7444960f90740354130090040815c032005,42,0xb801717289445808a98f6f1e606354c3298241ef03dd00d987401b086404c86190f1b0a5ab46c017612ec6648cbb317942ee85d80bf19762015003300cf8f3c2d5c52988de8f6b1afa360c8f29390⟩,
⟨1411,0x1b4ed63ea6c41214807883a01aa0b805802a412208a04381600ae0500248050010005,20,0x3072444cc34039f2038416c0110ced1d042f585fa0bf800be058c0348d6c1b0a64440378ff5⟩,
⟨1411,0x3755b4ed63ea6c41214808003e41e20e806a82c0152091045021c0c20570248064010005,18,0xc68152630cc5a0482d9700237233b46540c341864160c6c296ae294c03f003785b7⟩,
⟨435,0x6b1f3a224b07c83a01aa098040815c032005,48,0x28e63e34a1714f428945c08a4695252a4c636cc6798651ee8160c03781b305aa3b08615990a1dac641019785e132026430c878d852ec25ed0bb18f0332465d980540d772d5a0330a531911237a3dac6be8d8323ca4e402db819f⟩,
⟨1757,0x4001fa0f107403941b80bc05c02c0152087,4,0x31ce6194adc10e8⟩,
⟨1766,0x369db21d4de9b33f824b10486a026c12608003f41f20f1074039c1c80d506082e815208702b8064022005,38,0xc73924a2bbe2c3465404f10a1206d879089cd004451880a101ee012a543c468089329a23fcc7ff90db22ca36146c196ad10e80074b5714a601f80b4419785e11d2243540b28e6d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1766,0x1bd6d63e7404962090c0058026c12608803e41e20e80700354152081030815c0a00480100064022005,52,0x4406d804b0ca82bbe639cc3286e602ca39b4b8006dd1ba01ba86b695c216302a887ae8259019c5db877e8f3c294c64447828d7701f816dc7bc98fa31f663f4168832f0bc230b46171923320a2aa461591bd1ed6360c8f29390321e361456615af⟩,
⟨1766,0x37adac7ce8092c4302090c0058028c13609304401f20f107403801aa0a904081840ae0480100064022005,38,0x28105091e422734a31014203ee5a0488210d51d225c008dc8ced19503464246848b0dcc30ac616990f1b0a5ab400e99232d5c52988de8f6b1b0616dc7bc98fa31f663f48f29390⟩,
⟨2229,0xd646a6c2d014808003f41f20f107403941aa0b0054822810e0580248044010005,13,0x7da01d20b40654170b237243a073f08741dfa3cf0b5714a6⟩,
⟨2716,0x104813409202400a0044010005,3,0x880d80096⟩,
⟨2717,0x6a6f3a024b10486a02000fd07c83c41d00e706a82a40ae04900a0044010005,26,0xa8f150f31a2534cc7498eb2b7459acb3a0ca815381e00a2e90cb21d436146c196ae294c43547bc98fa31f663f48f29390⟩,
⟨2229,0x3755ac7d4de7404962090b405202000fd07c83c41d00d505481600ae04900a0044010005,28,0x2ca1f6854e00e919505478b8a8f3031a061a4c330a9d1d225c0045a8d851b0621d077e8f3c2d5c52987bc98fa31f663f48f29390⟩,
⟨1766,0x6f5b58f9d012588604121800b4058029014609b04982200f907883a01c00d505482040c20570100064022005,50,0xd90e6d00781b743188dd00dd42a706b695c202c62c605510ec204b23b60c8508b51eba033824286e605a20cbc2f08d6c1a94360cbec176e1e06648cb568efd1e785298c888f051aee3dac07e05b7159856bc7bc98fa31f663f48f29390⟩,
⟨2717,0x6f5b753b7cd9088c01f20f707a03c41d00c405482040c2041,8,0x29525c2cb8117171ec83d745d28ba4⟩,
⟨435,0x358e24b07c83a01aa098040815c032005,71,0x2da094f0ed71f423b08037858305aa30acc850705153a583479814a230d26198c32986420063fd421086e61ef263e8c7d874a2b5e63f40d985b7065e1784c86190f1b0a5aa46c017612eca5e04bca17ab2ec05ed0bab17eb2ec66088bb217e32ec43c0cc91976601505ab4066019f1e785ab8a5319111e0a35dc8de8f6b1afa360c8f29390⟩,
⟨1333,0xdd4892c2000e806a82e013009002b8124030005,59,0x598ca8a00e81ce23d7463c0ced1cac1bb05b38bf417f03008236805f0a6a03b4242807408421d008f28d6c1b0636006be97b82ec05efcbb097b42eac5d8cbf19762019814ac2f093900ac663f8c80990a32083b0876b18fd0aca6430c878d851e06648cbb300a81aee5ab4621019f⟩,
⟨435,0x1ac712583e41d00d504c02040ae005,30,0x58f855c179c41602ad053518566410c7e85610aaa15940d991bd1ed647949c818fe32026430c878d851b065aa400e80cc294c35f47828d77⟩,
⟨95,0x1b4ed4d85802900f107403801aa0b805802a411408003081600ae0500248080010005,4,0x1804017c3768d85⟩,
⟨1766,0x1bd6dd4892c2c015c08003e41e80f207703a01ce0e4070033c15208704001840b0057028812404000d,16,0x71c18c43790c391ada55507b20142039a441086a85e11ad83528a530c32⟩,
⟨1766,0x1bd6d63e7444962090b005202000f907883a01c00d5054824010006102b8080032005,45,0xf790dcc00880d901652d0239b4b8011b919da32a02100c341864121402f82d5185646f419785e123ca4e40c7e18fe3202360cbec16ae294c6444782990a32083b0876b190c321e361478199231aee5ab407e05b7⟩,
⟨1766,0x6b1f3a224b07c83a01aa098048015c032005,41,0x5e30d24192436906000b4035b45700b671ec83d74af6972e2e5a1b983a005e11ad86404c86190f1b0a36006be97662ec25d9cbb017b42ec65e90bb217e32ec402a00660f051aee06cc2db819f⟩,
⟨95,0x6b1f3a224b08003e41d00d504c015c032005,53,0xca8237230c8b81005f291a1d24a9318fa31b6633cc328f791ee801bc2c182d5185646f419785e123ca4e40c808d831b005d84bda17632fc65d8806616ae294c35f4c8881b3321464107610ed63218643c6c28f0332465d980540d772d5a16dc0cf86e6⟩,
⟨95,0x358f9d112583e41d00d504c015c032005,36,0xbc61a4832486d20c0016806b68ae00e8e2d9c7b20f5d2bda5cb8b96805f0b6e17846b6190c321e36146c017662ece5d80bd217642fc65d8805400cc033e3c146bb81b3⟩,
⟨1333,0x6ea73a224b08003e41d00d504c015c030005,24,0x163e15705e710580ab414d48f2939031fc360cb54801d294c30acc92055501981584c80990c1afa6410c878d85⟩,
⟨95,0x1ac7ce8892c1f20e806a82600ae005,37,0xc39139c1bb43670d6d0e8e2d9c7b20f5d2bda5cb8b968535188430acc9205610aaa017cc8219013218643c6c28d801afa5d98bd217642fc65d8805400cc033e3c146bb81b3⟩,
⟨1333,0x37adba9d36674049617a0b0047023411008003e41e80f2074038015208003081600ae0500100044010005,30,0xaaa149b1912431832a0cf01ec82a9033c05e3154433dc6b6869804b21bb437400ce0bc235b06c194a6159856bc7bc98fa31f663f48f29390⟩,
⟨322,0x37adac7ce8092c43017a0b0051823811a08804001f20f107403801aa0a904001840ae0480100064022005,44,0xa0414246b68f21139a3d90a310142039a07dcb40910421aa3a44b8011b919da32a0246848b0a6a30ac616990f1b0a5ab400e99232d5c52987828d770b6e3de4c7d18fb31fa46f46c191e527200b4419785e1⟩,
⟨322,0x6f5b58f9d0125886041217a0b4058029014608d04402000f907883a01c00d505482000c20570100064022005,18,0x45a990a1eba14d4067048502840b4419785e12d5a648cbb716ae1e0a35dc07e05b7⟩,
⟨1333,0x8c043a10007903c41d00cd05d02c012208a,2,0x8e812c6⟩,
⟨1411,0x674049622410e84642000f907003681980c804882000c205802b8120040005,9,0x1450dca32a06158c2d0bc2643c6c28acc⟩,
⟨1766,0xb005201c008003081600ae04d0248080010005,5,0xc0205861b8c0d80c32⟩,
⟨2229,0x6f5b7539d008003c41d00cc06502c0122087030817c0ae04c,12,0x19c44b20b41901819043d9033c0cf71ada1a606ec0d85⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨322,0x1ac7ce8092c23210007c83c41d00e006a82a410006102b8080032005,66,0xa7a14d72e045434b8a8c822a4a549861a0d2a0dda22d4554990a19501b9816a85832ca814d479818d0312261a4c331864200610840a111bd065e17846c28d832d525d84bb297672f566030bb017b42eac5facbb197e32ec43c0cc9197662d5a3cf0b5714a632223c146bb8acc2b5e16dc7bc98fa31f663f48f29390⟩,
⟨1411,0x6c8b58f9d012588142c00e004001fc0fa06102c015c0a204c00f8058022006,13,0xc0603ee2bdc27f068b143c2738246848809126064bd58d6d⟩,
⟨95,0xd63892c1f20e806a82600ae005,64,0x139c32ac3459677074a40701f19113243656847d0983931c06198c34186420063fd421085830a0c18ec3128d2a0c921b8c3768d6d1ec83d74b97172d02843de42db98fa0aca63ec3a515af31fa017c0d98f0523ca4e406bb8d832d525ab46c0001d2ee85d80bf197623238648cbb300a80198067ca530d7d⟩,
⟨266,0x1b4ed63092c41214808f04401f20f107403541900a904801840b00570100050010005,10,0x85048509321084c7d98fd32086428616990e⟩,
⟨263,0x1b4ed63092c42220908f04001f20f1074035415206102b8080032005,54,0xaa012d7279855d0a2d88930c76041c0e78043029401880d80c3219544bfc29a94cf0dca6340a51186930cc6194c32100302140b5461691bd065e17848f293901aee360cb5496ad2edc5ed0bab16ae294c3e50c7e80fc0b6e641455495af15986410c85190e⟩,
⟨95,0x92c1f20e806a82600ae005,68,0x71c05181c18394004406c80b28e5605aa3a4461696f7021210848dc986930c811b86550fcf0d7a05142d005cd16c657b47b581070b6e03f0554856531f63b083a515af159863f47ca0ed832086428c87005f294c5ab819785e123ca4e406c18d801afa5d8cbba17602e925d84bd217641e06648cbb300a81aee5ab4066019f⟩,
⟨263,0x36460f803901c40d4069,2,0x74a8f35⟩,
⟨265,0x1ac707f03e01e008003801a00b0057,7,0x359cc058f6532463ba07770d77⟩,
⟨266,0xda76c843500c905b82c0152087,2,0x86890d4⟩,
⟨322,0xcc03841920c10500264128087,3,0x41b09ae936d⟩,
⟨325,0x19ba1258260076018,3,0x14ac9c805e1⟩,
⟨435,0x358e07301f00ec06401a,4,0x324617647888f08⟩,
⟨463,0x3f80fd07c83b01b80c1,3,0x579cb9f95f0⟩,
⟨1411,0x7e01fa0f907b03a01820b7,2,0xabb95f0⟩,
⟨1765,0x6eaf3440fc04e02400c2005,4,0x3a25dcc7af1923⟩,
⟨1766,0x3755b4e11806a02020f907b03c81900c105b829011e08804381c00d0041,37,0x67b0cf01ab880c178d08420c3c02b18fb05ac2504c7e87e7320830b4c850499321c64807760eee1bb83ae879e008a003257b45e20bc8179a2f304e716f0179c57a878b0ed9⟩,
⟨2229,0x1baada783c81c0060,8,0x1db06428761190e1e0638c06f1191c⟩,
⟨2717,0x1baada783c81e0070,5,0xec61e063ae07791922⟩,
⟨2861,0x3755b4f07c83c81e00e90358184082005,24,0x554057c16a80870fc430b8793965032221594c8718fd32143b5876c0f3c01146430c87991432383aa071f0a9d⟩,
⟨2865,0xd9169b02020f907483040c20490208080032005,28,0x2e0a5314a61991d100a1ab80b797a42f1424c0bb217632ecc16bc043833c3218643cc8a0bc417982738aaa16f0179c57a87541722⟩,
⟨2883,0xdd56df02020f9074832418206a0208080032005,21,0x17a20d5c5e2408b8081103e3adcc8e880b2ca457b419e190c321e6450c8e09ce2de02f38af50ea8⟩,
⟨2865,0xdd56d3b4d810107c83c81d20c104c0184082005,34,0xbd1978a0d5c020408b880512b83c9c7828eee322264386168b43166215943a518fd32083cf0af6833c3218643cc8a191c1db23c0c78b09ce2de02f38af50ea8⟩,
⟨2883,0xdd5668842a0f007002601000680308124052005,27,0x184c0348ec218706448777190e3214178476b190416d6163404381502f6a5d90bf282d606786430c879914323816442d78565⟩,
⟨2929,0x3755b4e12584641e00da04c01a00c205a02c012407403101700a4028005,21,0xcc1a9234fc0d88dad00483bb01ca0c380644019c76c8f1602be0b5819e190c321e6450c8e1763⟩,
⟨2717,0xdd56d3c1e0070,4,0x1da82a7475c1922⟩,
⟨2929,0x1baace8092c1e00e004c02000d006102480a4032005,27,0xc7c687080d18702a745b88080053e5e2cbfe1760168604c86df16da159863f40af82d606786430c879914323803f02c885af⟩,
⟨2933,0x1b4ed916b1c1f806803081680ac0500248064010005,11,0x355c7ae84c62f6e06c40348d3301f816bc7828f10⟩,
⟨304,0x6ea849610107f03f01f20f007002600d006102480a4032005,29,0x90d056e20743040b751d8430e00980f0532243c407771911321c642876b190416e24e402f08f6b10e80b5819e190c321e6450c8e0591⟩,
⟨2929,0xdd567441fc0fc07802000d00610248104052005,18,0x4868ec202f8207c61c0f0532243c407771911321c642876b19043218643cc8a191c⟩,
⟨2883,0x6ea849410107c83041300680308124052005,43,0x3adc7420f031db255d4b9904b932142a74498092a321c0a980be029f05545e2c04385af01f82d0c2b298fd16e255504e7083217982f10b780b6b1ed657b4af815f12bd4057c16b033c3218643cc8a191c⟩,
⟨2883,0x375410107c83041300680308124052005,35,0x5ff048517b502e801a4761081d18703124c890eee321c642876b190431fa15402b2852b02604e402f08b431ed657b4af815f12bd4640416b033c3218643cc8a191c⟩,
⟨2883,0x1baa08083e41820980308124052005,17,0xeb51db2399c54e8ef3107820ec7528843168621d0af69922321e6450c8e0c73⟩,
⟨2968,0x6ea7641af212585241f80e804c01d00c205a02c0110028005,6,0x298d351a925d9426317b6⟩,
⟨1408,0x6c834d823010e84601fc0f907803a01ce0c605f829811006102c010004001900a0028010006,18,0xa7f901c28d407ecaba8526139a160012e823e20183e50210849931f663f4c8218cd⟩,
⟨1408,0x3753b20d36092c2020f9074039c1820b005482600e80610248110014005,55,0x1bac6a90d3f2fc63d7438297622ecc160060402c317302d3c6950faa1b5a3e8494f0dbe2db456bc5e713901ed657b4af815f12bd400747fa8421093263ec8d6900c30c86198c151865307261a0c3f18672196516cacc074a01f80b542d7856531fa641086a8f94⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1408,0x3699b20d3604041f20c105482600e407003501a40cc06102480a0014005,40,0xd565e907b20f5d12c255d4bb217662aa827380438bcc17885bc05b585801ce606c874207d91e7857c0af895ea32403ae8af691ad0ff2108424c98fb20183e50a2d8ea80e941594c7e9904⟩,
⟨2968,0xdd4eb1849419e08083f81c00c104881d80dc0610248064014005,24,0xcf0405834e0dd80b382be04f4977430323d90bb017662aa827380438bcd17885bc05b58f6b32083e50c85190e⟩,
⟨1797,0x6ea7641a6c125889043a11907c838015206703081600a00490200080010005,13,0x1b1058e34d4bda07052ec61084c7d98fd09325b686df1904⟩,
⟨623,0x1b4cd906b182020f906082a413007203801a80d206102480a0014005,60,0x59413180d88d35153009bc023823e0e0a2d3c6950faa1f424a786df16da2b5e2f389c80b981d0e3a242d782d501f816002b2874a1ed657c0af895ea18e6648075d15ed20183fd4c33185230c860a8c32983930d061f8c3390cb0ff21084c7d98fd32081264a2d8ea81f286428c871598⟩,
⟨623,0x1baa08083e41820700348184092005,43,0x5b382ab90902aa82f34b780b6b2db4428021205ce04de432c3fc842131f663f475b8ea510801264a2d8f9432083c0c776190a1db25cec78b190e153a3bb8acc15ed2bd40cf0c86190f322864706398ea8⟩,
⟨1408,0xce809281fc0fc07002000e20690308124014005,31,0x34b457f8d52129a35b44a286eb13d21aac37617e32f4860647b20f5d2ec45d90bb01766010e16bc2b2874a31fa38f861c191d18da2dac4e716f0⟩,
⟨1797,0x1baace883c00d2049,9,0x190e18ce642876b19043218643cc8a191c⟩,
⟨2968,0x38011408003901c40d4069030812404001b00c8050014006,16,0x3d41488286825d047c1bb4baf17602fc2396862e8c581870316816a85af⟩,
⟨3428,0xdd4e7404cc24b10203f81f80e004001e80c2058028008002e014,11,0xe381a80f570c4a370c28686eb0dda5f84bb685e1⟩,
⟨3429,0x37539d012584601fc0fc07002000e606102c014004001900a0028010006,19,0x3d90bf38afa0dda143028681ea2eb460646b209ce04ba08f82f091e5272035dc7838f08⟩,
⟨3434,0xdd4e74049611907f03f01c008003081600a0020,10,0x312865d0d381bac37617e31ec83d74bb11766⟩,
⟨3444,0x22c05f01b006c02e006,3,0x7a82868522⟩,
⟨623,0xdd504041f20c10348184092005,47,0x2b68c098f5d2fc45f9c3768d742eb435907638ec417302a6054609ce1aca0974023823e1ad447942d782d501f84e402f085650b001d28c7e8705323a30e071f0c6d04de3dacaf695f02be257a819e190c321e6450c8e001d⟩,
⟨1408,0x12588141fc0e004001a00c205e02c0140092036010005c010005,23,0x3d9057d19191e103c1c69a8d2f0a1817f80f501b10a400b200dd17b32fc65f9c376801d0bc24e40c0c975a⟩,
⟨2968,0x1baa133092c1fc0fc07c83c01700610288124080028,29,0x10cb1d62516c40287c81ef061a43068eec321463946450ed91e2c6438ad093a927725ccc6780a9d1ddc30e861a0c38186417848f29390⟩,
⟨1408,0x92c1fc0e004001a00c205e02c0140092036010005c010005,3,0x5f842c006ed⟩,
⟨1408,0x375424b08c03f81f80f9078038017008003401840920400140080032005,31,0x3c206990c8a0362301016401ba00c45ed0baf975d1ae8148830b05801730273812e823e003a17848f2939001f80b5419e190c321e6450c8e05af⟩,
⟨2933,0x369db22d63892c1f80f006d01a00c205a0280124032005,11,0x351c0660d4a16ea36b82e702d506786430c879914⟩,
⟨1876,0x1baa12583f81f80f0070030417008003c01a00c20490140084032005,58,0x4a7890c15f23704bfd981330323d907ae97e42fc45f84bf386130c30185430b0b75161a2d3cc3f18670e98400c7610c381e4e6448b9a8eee32223fd4c870f79321463e840388031dac64103a307480e801d242c687540eae6404c86190f322864702f08bce23ca4e402e705af⟩,
⟨2933,0x375424b08083e41820610288124032005,43,0x1fc85940aa920384a7886a0ff52b5e2b300a908051f286410776190a1e2c6438aaa0cef08042a747770b981868121461c0d2a2eac5e44bb185800ea83cf009805ce179c09bcaf515f12be057b47b59598⟩,
⟨304,0x1baa12584041f20c10308124032005,44,0x19f63d900fc99191d1e34d469901b118041bb416401ba16ea1808bf197b42f565d94bb117632ec05d982c00754026016bc16a85ce1e7856607b595ed2be057c4af5033c3218643cc8a191c003a09bc2f08bce⟩,
⟨1408,0x3755b2107801cc0c2018,9,0x18fd32081594c850e3e321c3ad87888ec6⟩,
⟨1876,0x6ea7645ac707f03f00fc068030817c0ba05a02c0140092005,7,0x300869981ba1aa45edc7ab8f64⟩,
⟨1876,0xdd56c841fc0fc078026c0d006102f81740b0050024806c030005,21,0x6560a5034cc34e0d6d0ea86438c85190431fa159471f0eec0b006464c80990c321e6450c8e0616⟩,
⟨2933,0x6eab64024b07c8304050018,30,0x9bd11a5213263e8758856531f615102b384072b5e63f44028f941db06410c85190e2db61264b9c9911322c6430c87991432382f388f29390⟩,
⟨1876,0x3755b2107f03f01e00e004d82000d006102f81600a0049010006c030005,16,0x1aae13040d880ff1a5a35b47b20f5d2fc65f84bf386eb0ea81600c8c8616⟩,
⟨2968,0xd9005840d005a02c0140092008,7,0x5ecc16717e32fc46428c871911⟩,
⟨3428,0x41a072034017c0b40580280124010005,6,0x69781b118040b200dd17b3⟩,
⟨3429,0x3640148034017c0b40580280124010005,5,0xd350362300816401ba⟩,
⟨1876,0xdd5092c2020f906081840be0580280124040005,40,0xbc6197434e8f5d2f6e3594bb48d640dd62e60c900acc1d743b60c820e3e32142d0c16b0874321c2dd478a19110ea83dacaf695f02be257a819e190c321e6450c8e026f272004c030b05e1⟩,
⟨3428,0x6ea81e006102d0164092018,11,0x1594c7e8e3e32083bb0c850580321c312c624991c⟩,
⟨3718,0x1baa12584041f20c10308144092005,30,0x9bd0fc11f5a3eac7fa128d084263ec5a185672db463f45ba8f9432083bb0c85173b1e2c32a8c870a9d1ddc121461c0c321a545660af68130⟩,
⟨3760,0x3755b2012584041f20c10308124040005,22,0x3768754173035906df190432140b58c870b7532223dacaf695ea06786430c879914323809bc0980e86⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨343,0x1baa12584041f20c10308124040005,75,0x2c345a793ce15ee61f829a0c071d16619c1a80e682006151403a815d0a7401a40b1809f12183b0879397fb2f665db8c0c8f641eba055cc8917352fc85f8cbf117e12fce6438376990a0ea8201c4018ed632083590c7e85500ac215942aa8b431c7c3bb02c019191d603cf0acc0f6b2bda57c0af895ea31fc6404c86190f322864701378bce23ca4e400980e86⟩,
⟨1876,0x6d3b64216107f03f010007103401780b005002480f8048005,15,0x2be06038e8b1cd006e80ae97b330323d907ae97e32fc45f84bf39919⟩,
⟨3760,0x1b22d7a6b1c4960f004c01680a8005,3,0x3306a38d33⟩,
⟨3948,0x369db2110e83d81dc0e8053013c092047,4,0x28ca3a085fa8c08⟩,
⟨4183,0x6d3b643ac810e86402c00fe07e03e41e00e8070035c1a20bf05d02c013609104402000e206102f01600aa0500248084036018,33,0x3bb1ed853fcab68cff2034406c8100ced22444b10be58ca81eae3d7465b8d52079814a068685f532021d5cc8c85553218643cc8519040e9438f8c3b18c9⟩,
⟨1876,0xda76c8759021d0c803f81f80f907803a01c00d706882fc1740b004d824411008003881a00c205e02c01540a0049010806c030005,6,0xb197b30ea85f8c82b8b0d⟩,
⟨1408,0x1baad90892c2020f90608184092005,81,0x131a22065b34b9f162925ae4484891154025de4c989f6101827e2198033b05280bf237603aa169b1ab03ac05a78fa130fc6290c1c986630ce61a0c32986420061d307610f2732245cd4c87190a1b5c3fd440388031dac64106b207480e801d282a805610aca15545a18e3e1dd8160079e15981ed657b4af815f12bd46404c86190f32286470639826f0bc22f388f2939002603a183ab8157⟩,
⟨1876,0x33a024b0d483e41e40da05c0280132088,5,0x114726f46110c349868⟩,
⟨4183,0xd90092c3300f905c0280132088,11,0x5a749b990ac228e5b6cc8b19041f286428c871911⟩,
⟨4184,0x37520fc03401840b00550280124010005,7,0x355c7ae84c62f6e0b200d880ff⟩,
⟨343,0xdd5092c2020f90608184092005,70,0x6e812081a1a48702fc93910cf047309f8954425b45ab897a8d4920b02d3c7d5187f30706134c1518463088610cc20984020ae2e60c900ff4251a36b46b20eba0e8a36f8ad78f941db0641071f190a16860b58c8716db16ea516cc8899160b001d5c0ab8e86026047945e713900bc256607b595ed2be057a819e190c321e6450c8e026f⟩,
⟨1408,0xdd567402020f906a830416e0b004c81c00d004902080dc052005,54,0x14c01b0181034a865501fe22484488373094114962940c3392d7308661048d00fc121585ab897a93712d52566000e8c7317882f345e609d702be0b5819e190c321e6450c8e173b28b6403083f8ff4084212647760f16153a63ecc7e8f943214643877715ed⟩,
⟨1408,0x1baa08083e41b40c10308124052005,69,0x13f80cf04c1833d91030d5c58a4bc6912422440c3c02b06e61282619cc22984331443f0489e0fc42ada4dccb4e959818e62f105e68bcc05ac0cf0c86190f32286470b9d945b32403ae876c907f1fe8108424c8eec1e2c2a74c7d98fd1f286428c870eee0b0038f85b895f12be057b47b58b432aa82738b7815ea2a7c2dac0ab826f⟩,
⟨1766,0x6ea76400fe07e03801b608003401840b00500248080010005,10,0x7b217b71ada359469e06ed20b02e60c8b0dbc⟩,
⟨1408,0xdd504041f20c10308124052005,66,0x2b06b112601940b67063b0d1444f07dc067130846148c1b9835224440706778caa186830c83730d640e7836f02c00ff4084241fcc9004991f283ae8776190a1db23c58c8718fb153a3bb8c7e8e3e0b9c2dc45a182d61ed657b4af815f106786430c879914323809bca9f0bc4179855504eb89ce2de057a85b58157⟩,
⟨1766,0x1baa07f03f01f20f0070036c1700b0050024410e08003801a00c20490140080010005,25,0x1124203860e46779868186834a886586e61fea3ac4c900c4b28b6201475d0eec32143b6478b190e153a3bb86de16d6⟩,
⟨1766,0x1baace803f81f80f907803801b60b8058028012208704001a00c204902080a0010005,34,0x67d8f6403f264647478d6500ce1bb40dd0d0e2fc65ed0bfd97ab2ec45d8cbb0176600c8021c2d78565187038f8373073c06786430c879914323800746de18fd⟩,
⟨2883,0x1ba9cd104041f20c1038818409204101b8044014005,9,0x17a40d5c5d90bb300870aca11d871f044c⟩,
⟨1766,0x6eab3a010107c836c1820870308124010005,29,0xed91d6c2a745a18499084249f837318fb31fa56607b595ed2be057c419e190c321e6450c8e026f2a7c2f105b589ce2de0055caf50580⟩,
⟨1766,0x375410107c836c1820870308124010005,40,0xdf81bb44860d6d2fc85ff07b20f5d2f685ed4bdb8d3300d241607610c3818923c14c890f101ddc6444c87190a1dac64103730dbc1ed657b4af815f12bd46430c879914323809bc5b58157⟩,
⟨2883,0x19ba08083041520980438184082021,6,0x80c073b0e201c28c7f0bcd⟩,
⟨2929,0x6ea769db2107e02000fe07d03881a00a004101f00e0060020,2,0x35c090c⟩,
⟨3428,0x37adb4ed9167441fc0fc0700278100071034018409e04902080dc040005,35,0x312433d05fa2fca175033b181d3034159457c8087158027804bd892016e233fc67d89e91ec83d74c80833c3218643cc8a09d732223c14788190e3214641071f0c38⟩,
⟨3428,0x369db22ce883f81f80e0048823c10e08003881a00c204902080dc040005,24,0x189219e81d586760aca021cbf3977a2ecc3590676901c20300f8cc80833c3218643cc8a190e3214641071f0c38⟩,
⟨3429,0x6f5f645ac70700330100068030814009a0490100030010005,10,0x63d83730dde32e862480622fce5f10bdb81b0⟩,
⟨3429,0x6d3b6459d107f03f01d00e005802a414c0a0048821c100071034018409204101b8080010005,34,0x6e08ac0302c2480be10b7117a427a46620cbd1ec83d746b281b0073e32a088891221ac860e4c3411571fea6430c87991413ae64447828f10321c6428c820c38⟩,
⟨3718,0x34dd9d107f03f012008003901c40c204902080dc062005,14,0x43856313c010844900476067863f8c808f05321c6428c820e3e⟩,
⟨2929,0x3753b4ed3767444940fc07002000fe0710340140060020,19,0x227043e06b00d62233cbd3090a1eba1ae05b889e913ae2738b780b6b32226438c851904⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3429,0x1baace889282020fe07e03c01c00c104381e00d006102480a0010005,42,0x44488a80d62242457017fe2f4c3d5c7b20b711d0c35945a18ec2187038f87938f0532243c40b9a8eee3222643886a190a10063b58c820f6b32026430c879914323854f85e2155413ae2738b780b6b⟩,
⟨3718,0x19d007e0380100071034018409204101c0028010005,31,0x2b802580f5d12fa3c18c8c80671a6a36c00d881620dd61bb41640d0e2fc65ed0bfd97622ec65d84bb30064010e16bc07e05650e9430e071f18fd⟩,
⟨1766,0x1baa08083e41820870308124010005,62,0x8910caa0b3801884f497b42ee83d90bb197602ecc021c2d7856530723fd48501868084250b875890d432401264a2d88051d743bb0c850ed92e763c58c870a9d1ddc3a18c7d98fd1aca1b9879e15981ed657b4af815f106786430c879914323809bca9f0bc42aa8275c4e716f02bd42dac0ab8580⟩,
⟨1766,0xdd504041f20c10308124010005,40,0x12182480bfd8f641eba2780bb19766010e15547610e86187038f878299121e203bb8c88990e32143b247ca06e61ed657b4af815f106786430c879914323809bc4eb89ce2de057a85b58157⟩,
⟨3429,0x6f5b753b4ed37674449419007f03f01c00b0050024411c08804001c40d00610280134088020,13,0xdc1302c2b00be1092017a42dc46620cbd1ec83d745b59122⟩,
⟨3718,0x6ea769d9bacd1892844819e0b803f81f80e0068833c17c0b0057829814008e04382000e2068030814009a03e,17,0x6760d1233108620e821a1e59e4a860ee624962738b781911321c6428c8218fd⟩,
⟨2883,0x1baa12504041fc0fc078038018208803c01c40d0061024811005002400c0040018005,62,0x47e8b7112785340743121c0a6822240a5036d2ffc5dcc6b29629195044908889122314860e4c29186630d061906b2115d1d843c9c78299121e205cd4c88990e16864350c8508031dac641021098fd0ac615942aa8c381c7c3dacc7f19013218643cc8a191c18e654f85e20bcd16d62738aaa16f0⟩,
⟨343,0x6ea82020f90608184092005,35,0x5b382ab909008421594c7d98fd100a3e50c82190a321c3bb85a1807400ee01ec03c007105f21b982c01554179a2f10b78153e16d6055c1378f3c2bda57c0af895ea⟩,
⟨623,0xda66bd358c24a07c83c81c00bc05c02c01480a004c82441100800308120082005,48,0x2fc41bbcbb7069602941950338873c0c76306897992f525b432a85268a5020983038677958c30706148c4815692e0a3e787f91844308661008d390361f40429c9b7107f1e7863f4c82100c1f286428b290c2d321c2738aaa16f0⟩,
⟨675,0x3641a6c11608743200f407703a01ca0c905f02c01500a605002580c8061026810406e02900e8064010005,22,0x918143c12c457d81519249224844440fd814a0ae00074a2d8421083c63ecc7e990420183e5024c815f⟩,
⟨675,0x6c834d822c10e86401e80f207703a01ca0e006b032417c0bc05c02dc1640b00530280130096035019c0c204d02080dc014005,30,0x13c03172ec014142c802c10ce236f0b4e92f90c760a8c16a015f20be1f9c96d186828b6108420f18fb20183e5024c856531fa64107381852⟩,
⟨1766,0x668813006702080ec06e029012007c028008,4,0x4f014141390565⟩,
⟨2883,0xd90674043a0fe070035819c0be05b828010e01e,11,0x59d480b10180ce619e021098fb31fa1264c2918b2⟩,
⟨1766,0x3641a6c04c019c082037014807c014005,12,0x10340a70373027205a8057c4eb80fc0aca63f4c820e70⟩,
⟨2929,0x6c801c008003081780b405001b808003e019,5,0x17e62eca1bb42bc85bb⟩,
⟨675,0xd9069b043a19007f03e41e80f207803a01cc0e507003581920be05e02e016e0b2058029814009804b02000d4067030814009e04d02080dc014005,30,0x811854d22de5a686de0b7130ce46c03f388050dcc1a585a1988f305a0a8cb3b18c928b6107880605650e94413821098fb31fa641024c8f94⟩,
⟨3098,0x43819007a03a01ca0d506482c01480a004a824411c088,5,0x14382238580497c9829⟩,
⟨675,0x1b20d6306402020f907a03c81d00e607283581980c906082c814c09804b01a80ce0610280104014005,49,0x15f6287007f4a6f9854243819c4976169d1834449080c066e0cf01b983f392d6318661901518caa2b303dacaf695f02be20074a2d841e20182f345e609ce2aa85bc05e715ea19de413821098fb31fa641024c8f94321464385e40bc4⟩,
⟨675,0xd906b1832010107c83d01e40e807303941ac0c906082c814c09804b01a80ce0610280104014005,24,0xc7648742b8101222444af41518421083c63ec8060f9409322f105e409ce2de02f38af5056531fa6410c85190e⟩,
⟨3098,0xd9069b03220fe07903a01c00d806b032417c0b7058028013006702080dc014005,16,0x16861b988338805311a4568c1b983508421078c7d98fd320840307ca0499⟩,
⟨675,0xda66c8358c10107c83dc1e40d8064830413006a0308104014005,41,0x63b0ae048746551124202432b46950cef0546413860d17051d085cf85268a50148c55d4ab695f12ca4108420f18fb20183e5024c8bc417902f344e715542de02f38af5056531fa6410c85190e⟩,
⟨3098,0x6b181f20f607403941b00b804401840a2048,8,0x31bc623cac60c0e2e1c3e50c85190e⟩,
⟨3098,0x1b4cd6303f81f20f607903c01b00b805b82c014009104401840a2048,18,0xa7f901a21fa6324892104e311645b88b691022e0a30686950f9432145948616990e⟩,
⟨3428,0x3641ac60e483f81f20f607403801b00d606482f81700b7058028010006102800dc040019,22,0x6de169d16e21a58b570b4319de563082718de3074623cc4598901f281084c7d98fd32086428c870499⟩,
⟨3429,0x6c833a021d0c803f81f20f007383801ac0ce066032417c0b7058028010e080030814009e04d02200dc040019,21,0x3732f7e0e7cbf1111118ec32e8371101a16e21a58a7f8b4321fa6324210841e31f663f48060499⟩,
⟨3718,0x21c07c83d81d00e406c033018a0b8,5,0x16ae2b185814c6d1881⟩,
⟨2929,0xda66c8358c0fe07c83d81e40f007203801b00d606482f81700b7058028010006102800dc040019,31,0x5ab8b4a957c1b7860e85b886961aca2d0c7430caa17e24af48b4916d22045c1420f100c19de419c6b216521f281084c7d98fd32086428c870499⟩,
⟨1766,0x1b4cd906b181fc0f907b03c81e00e006c03581920be05c02dc1600a004c02000c205002080dc014005,27,0x1b983f38b4330d26368c6f958c1cd45c3873f0b7120ce3590a2d965208421078c7d900c1f2812642b298fd0e946410c85190e⟩,
⟨2929,0xda6674043a10107c83d81e40d806b83381920c105f02f016e0b00520280130091044021c06e006,26,0x911066e25da4b6cc1d18db2af855a4b870a4b2e0a07ec7cc123c20301a8098498522b3057c4af516522d4a5ae08809084⟩,
⟨3428,0x6d333a01c808083e41ec0f206c035c1920c105f02f016e0b00520280130091044021c06e006,11,0x55a474318da16e24af48b4916d20ce5660b291101⟩,
⟨2929,0x36999d008083e41ec0f206c035c1920c105f02f016e0b00520280130091044021c06e006,6,0x8270b713074622cc480d64⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨675,0x3699b20d6304041f20f206c03040d40610240104014005,32,0x16e21b9860d02a32bda57c400e8bcd139c5550b78026f17982f205e20bce083c40307ca0c2d084263ecc7e99043214643824c945b322c57a87b59598⟩,
⟨1766,0xdd484642020f90608104060020,8,0x2f481ab8bb21766139c5bc05e715ea⟩,
⟨623,0x3753b4cd916c8358c10107c83c818206a0308120082005,43,0x4424402819502301b98b4e894a2c7658e4b670da605461d282b2826f2aa82738b780bcc17902f105e715981ed657a819e190c321e6450c8b145b2ca4108420f18fb31fa64108060f9432141264616990e⟩,
⟨2929,0x6d335e59d008c04041f20f607903241820bc05b82c01480a004c0244110087030816006e005,12,0x16e258ec9f88d630cf01b40088801d20181594c7e874a⟩,
⟨3098,0x1b4cd63092c1fc0f907b03c81e00b805b82c014009104401840a2048,10,0xb1f8fad183434a86168f942db46410c85190e⟩,
⟨2929,0xdd4ed335e5ac612584041f20f6079030416e0a404c024411006102c012006e005,23,0x41184028b71026435a860d15981ed657b4af815f12bd430b47ca129e256856bc2b298fd0e946410c85190e⟩,
⟨3428,0x1b20d79092c1f20e806d0358130005,3,0x17c6b1969d⟩,
⟨2929,0xdd4ed335e5ac612584041f20f206b830416e0a404c024411006102c012006e005,2,0xab68b71⟩,
⟨3429,0xd9069b04cc24b07f03f01d00d806482e01600a9,17,0x15a1258263948b1148c08421078c7d98fd20183e5024c96da15522b30ad79904⟩,
⟨2929,0x3753b4cd906b1849610107c83c8182098030812006e005,43,0x45b87af8d2a1ec83d746b5176602a020146b2955416e2166cacc0f6b2be057c4af5145b083c403094f12b42b5e1084c7d84990e9416ec2b298fd2c7644046b20dad1b7c5b68c821652185a3e50c85190e⟩,
⟨2929,0x1ba9da66c8358c24b08083e41e40c104c0184090005,39,0x35a80a8059118342014ab68d65139a27385b8963b1ac816ec3a505652b303dacaf695f02be257a8b29041e20183e50616929e256856bc21098fb31fa12646d68dbe2db46410c85190e⟩,
⟨623,0x6ea82020f906081c00c2005,56,0x14a655504e70b4f25823ea8ad0957c305663947f918401f823f087e210a91f68415c60b8b7125684a78b6d15af27202dac137841e084263ecb29100c31fa648075b84991f28641075d0f031dd830b4c850ed92e763c58c870a9d1ddc3cf0acc15ed2be057c4c8e0157⟩,
⟨2929,0xda6092c2020f906d03241820b704c0184090005,31,0x455087c10d420be357cab6963b1b085a946b20dad25682dc46df15af2bd43c54b29173908421078c7d98fd320840307ca190a321c644424c9918⟩,
⟨675,0xda604041f20da064830416e0980308120014005,12,0x2d3a58ecb1c82a316d62dc476c190a321c5ce4c889918⟩,
⟨2929,0x1b2007c83681b20c9,3,0x5a74b1d9639⟩,
⟨2883,0x1ba9d9009282020f907b03a01b40d6064830416e09804501c404000a,38,0x14406e605a82d0c4ae07e7209c63688d6986930745630abe15982be254f85e20bcd16d62738b7815ea2e72516c7ca056508421078c7d98fd32086428c87191109322dc4b57169d⟩,
⟨3098,0x1ba9d9009282020f906082dc1500710100064014005,25,0xf80a320a90bd08ae004b81ab87ae86e605160b500af895c100a3dacaf809d7139c5bc0af50b6b32146438c8880fc⟩,
⟨2883,0x1ba9d9009282020f907403681ac0c906082dc15209804501c404000a,37,0x102322de1534c1596fc28bc2934528157516865ab8b4e8bc417982dac4e716f0083c4024acc186720be57a87ca1739084263ecc7e990432146438c888499312046b4a9f145b⟩,
⟨2865,0x6eab64024a08083e41b40c906082dc0c2005,43,0x52707f88b4331be46b482f8c1a16e210782108b310aca63ec761074a31fa3e5076c190432141038781990e0932516cb9c8f14322264741518e3e04de055c19e190c321e6450c8e0b6b2a7c2738b7815ea⟩,
⟨2883,0xfc06a41f20d706482dc152087,6,0x87c15692c765af8b5294b5⟩,
⟨3098,0xd3603f81f20f207003681920be05e02e016e0b00548280130080038810406e00a,41,0x2850cf011d81689016084259d42a6863b2200408c9e5916f289455d0528157c2d5c5a58c7d856531fa6410c339890316c6148c32182a30ca60e4c340b4331be46c080611571ffc52d486a0f94⟩,
⟨3098,0x3753a6c12504041f20da064830416e0a90388184014005,28,0xdcc06504a085c12a965cc860d11b021a852d4acc0f6b2be254f85e20bcd17982dac4e716f02bd41d288060f940aca63f4c820e3e⟩,
⟨3098,0x1ba9d3609282020f906d03241820b70388184014005,25,0x2912f121458bd1025c0d5c1b9814582d402be25704028c1a01f815943a518fd32083dac71f09d7139c5bc0af50b6b⟩,
⟨3428,0x6ea449410107c83040600290100064010005,15,0x5e8cbc506ae0522045c0af851604b803f04eb89ce0dcc2dacb7815ea⟩,
⟨3429,0xdeb6ea449410107c83040ec06102d80f8060020,15,0x606457d17a01b6636dc3570f641eba3dacaf815f116d62738b7815ea⟩,
⟨3428,0x3753b22d63e74049410107c830415007103080c0010005,35,0x2bc04678f570f662b8044e06b10d60607cbd30d651ac8147c2928d3304b80b007b595f02be26430c87991413ae03f008f06e616d62738b7815ea0aca63f43a50e3e⟩,
⟨3429,0x37afba9d3767404ce24a07f03f01500800388184074030014005c020006,28,0x301a5d385528f5303ba2bc058003b215d8233c7ab87b315c0227035885160a3e149428289d7139c2dac3a5056531fa38f8bd3181f⟩,
⟨4322,0xda76c874dd9d00bf058028011e070032416e0b0054028012208804001fc0e206102d810407403701800a002c006,22,0xfd0d2a2030420437786781b6413a046387b32204436044e0e820d62281c6d989e913ae1d2871f07e5⟩,
⟨3429,0x1bd7dd4ed3b645b21d63e74049411807f03f01c00c905b82c01500a004402000e206102b00c005002400a0040018006,29,0x8c10f661ac41b58ae01eae438869985b409343594358181f2fce5e98bbd190c321e64504eb89ce2de02dac3a505651c7c1084c7d98fd⟩,
⟨4322,0x6d3b64217e0be02000fe07d038816c082037,3,0x39a05cd8a07⟩,
⟨1766,0x1ba9dbe6c8b6439d012504041f20da064830416e0a80388184060005,48,0x980355c6a905c61a6636b8871181330325e84bd006ae1ec83d746b28ec20fc40b4403b007b00f001c417c8d64023c1b987b595f02be20074a9f0bc416d62738b7815ea321c642860d033c3218643cc8a074a01f81594c7e8e3e⟩,
⟨3428,0x1b22d7a6b1c1f20e006082f016e0a002b0104062019,4,0x2ada24c06b085c6⟩,
⟨3429,0x5fc1c008003e81e80e206102f0170062020,7,0x251c3778dc12fca604cc0e981a⟩,
⟨3429,0x1bd6dd4ed3b6420fe07e0380100071030816c08203e01d80dc062020,12,0xdde5f944a41816155c43886b28db31b622b007b20f5d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1766,0xdd4edf3645b21ce809282020f906d03241820b705401c40c2005,48,0x12902ab83778db312ce3d5cc0f97e70d9035946d70d641d841b404bd80f60fc4403048f0897125a24a840f88bc12a41b9807e05650e9463f47b595f02be238f85e20bcc13ae2738b7815ea16d66438c850c1a06786430c879914⟩,
⟨3428,0x1bd7da76c874dd9d1125038010007103400a4040005,18,0x1b3887c1cd01e4803886b00eba1d6c12017a62f1a0cf04eb89ce2de0057c40f8b6b⟩,
⟨3429,0x6ea769db21d37674449410107c83040e206802d80a4040005,17,0x10e230266064bd097a00d5c3d907ae8d641ed657c0af889ce2de057a840f8b6b⟩,
⟨4322,0x6d3b64217e05b82000fe07d03881a00bc05b02080f806e029,11,0x1e04bc487a8302839a057d10e2140e275c40f8db7⟩,
⟨4322,0x1bd6dd4ed3b6420fe07e02dc10007103401840b604101f00dc052024,12,0x1cd01d745cd97893026606cc0d10e21b663d907ae881f⟩,
⟨3429,0xdd4ed3b643a6ece889282020f907903a01b40c906082dc0e2068030816c052005,41,0x157c04003c7caba9102096a3a083d207b000ea1d743ad82402f1a438880c10811fec1554388070a0e021c0c2c30d652b303dacaf815f1067863f8c80801d1c7c275c4e716f02bd4057c40f8b6b⟩,
⟨3428,0x6f5f69db21d37674449410107c83c81d00da064830416e0710340184052005,38,0xabe02001e3e55d488104b52030420474107a40f6001d417c85550e201c28380875d0eb609000418d642f1a5d98acc0f6b067863f8c80801d1c7c275c4e716f02bd4057c40f8b6b⟩,
⟨3718,0xda76c841f20e806c03241700b7058028012c091047021c0cc006,13,0xe8622d24af4c4581fa1f3055d488110d81cfc3a087340ff6⟩,
⟨3718,0x1ba9da76c874dc0fe07e03e41d00d806482e016e0b005002000fe07103401840820370148090042006,17,0xa090e5c606448697870ebc3a1880c10810aaa1c40385058631fc640471f081f⟩,
⟨1766,0x6ea849410107c83681920c105b82a00c2005,56,0x1f039a03d200750eba1d6c12017892f445e843570e8615c03d907ae8d642c8636b86b28872103e057c76108031dac1b98acc0f6b2bda57c0af8801d2a7c2f104eb89ce2de057a85b58b312e6a6448b28190e32143068c8e82a31c7c055c137833c3218643cc8a191c⟩,
⟨1885,0xdbe6d3b6420f907b03c81d00e406d03601920b805802a414c08a,7,0x43e0b5710e42af83dcc8d81460⟩,
⟨3428,0xd4e69b4116071030812006e005,4,0x1e247e4206990c⟩,
⟨3429,0xdd4edf369db22d90eb1f3a026707f03e41e00e807003681b00c905f02f01700b705802a41400980450184082005,39,0x66821d80b2202c1084b3a854d0c76440081193cb22de5128aba0a50297c5ab8b4d8b4331ba623cc1518b230a4619cc34186530c840247ff10e41ef263e82b298fb31fa275c4e71735⟩,
⟨2620,0xda76c8b643ac7ce889282020fe07e03e41ee0f007403801b40d806482f81780b805b82a414008a,42,0x30f85df2706405851e16750a9a4400811916927963ff8c3396d01ee650b8c4818e231686120c159854306e5804527144a23605178b80969b149a2940aba956d2e7c6430c8799142a7c2738b781735⟩,
⟨3718,0x3e41ec0f207403941b40c905c02c015208a,4,0x235a55f0a25170e⟩,
⟨1885,0x1baadd4ed3b643ac712504041fc0fc07c83c01c00da06c032417c0bc05c02dc1520a004c02280c2005,13,0x14700eba5c007430a3c1aca2daca9f16f02e6a6470c891650⟩,
⟨2620,0x3645ac707c83681b20c9,3,0x5a6cb1d9639⟩,
⟨1766,0x375424a08083e41b40c906082dc0c2005,72,0x33410ec0591016084259d42a6863b2200408c9e5916f289455d052814be2d5c5a6c5a1982a30a4637cc5b189030ce6194c3211b00aca63ec80490d021a83ff8c7e8ec91dac3b083ae8a3c1ac81b98b2819122e6a6438c850c1a1662275c4e70bcc179a2f10b78153e16d65660af695f02be257a8c8e82a31c7c09bc0ab833c3218643cc8a191c⟩,
⟨1885,0x1baada7eb1c4960f907803681920c105b82a4130005,25,0x169b16863560c6f8eb02360455c6d707e321a83ff86df15af1d923b5876119123218643cc8a191c23ca4e4043a14b5⟩,
⟨1885,0xdd56d3c2020f906d03601920c105b82a40c2005,64,0x6a05db87ae80942ea85d6431d804e1f3811cc1689574084252f859096ae2d2c2d0c69518df314a6240c33986530c843b48d8115701f81f20c7d90d41ffc1510ad78acc0e9463f47ca1904321464383ae8b1a296a21d079e15ed2be057a8c8e82a31c7c09bc0ab833c3218643cc8a191c179c47949c806e6⟩,
⟨2842,0x3753a3e08883f81f80b703c01d00cc05601900c005202000d8064010005,24,0xf2235d028a025f110c0110148889e2ec45e2425817ff2eb460647b20f5d2eaa5d50ba99759003a057c07e0591⟩,
⟨2849,0x6eab753b7dd63092c4600fe07e03e41e40e806d03601aa0c905c02dc10007103080c0052005,53,0x1813303437045760cbd19883d907ae8117022a32a867792c1257a419c0270d2a21fc5804b7e95752b4255f0c7298901f283c1c7840b1a12fa3c187478d771e060b5019e190c321e6450c8e0aa9159856bc2b298fd0e946410c85190e1c7c178479e16ae⟩,
⟨2865,0x6ea758c24b0c803f81f80da06482c014009104001e80ec07103080c0052005,26,0xc09981a1b822bb065e8cc41ec83d7408b81151e8633bcb3b8caa209c40e09c80f940e9456bc2b298fd32086428c870e3e⟩,
⟨2865,0x3753ac612588c41fc0fc06d032418209104001e80ec07103080c0052005,7,0x4adc598983a253c6410c85190e⟩,
⟨2842,0xdd56d3f58c10107c83681b00c906082dc0c2005,56,0x2ad23fb47858fe916425938c6f9890310c2cc47fb0054163425f47840f071e0c3a3c6bb82d41e0636b855485651d8436f8ad78acc0e9463f44ad8805183c3e5076c19043214643879e15981ed657c0af8991d054638f8137815706786430c87991432381784373075d⟩,
⟨675,0x6eab69e10107c83681b00c906082dc0c2005,36,0x1b823548c098f5d2ec25d981600eb00b220b506d705651b7c63f43f10ed61d8e3b10761191216341d747b595ed2be064741518e3e04de055c19e190c321e6450c8e06e6⟩,
⟨675,0x3755b4f08083e41b40c906082dc0c2005,35,0x5e28040976310d604c84ad880516b63c0c7858dae0aca3b087618dbe31fa3b60c82190a321c28f0b1d96391b4c0a8cc91033c3218643cc8a191c1c7c09bc5e706e6⟩,
⟨1766,0xda704640e20300148064014005,9,0x8531cb60204096178a2eca5d8c78b0ed9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1431,0x6df369da6cce8092c1e00a80388184052005,20,0x2f16165c69885bb05800c0409906e612b636f83a500fc05a80cbc2f085910aca38f8c7e8f16⟩,
⟨1431,0x3755b4ece8092c1e00a80388184052005,32,0x6442034bb1808005640b00439026b1d606444c87190a0b2e3c0c76c973b1e2c39485660dae32385b686df074a01f80b5019785e10b22159471f18fd⟩,
⟨675,0x6eab3a024b08083e41820b70540184052005,7,0xa8c617059704de055caf696da⟩,
⟨1431,0x219094049816e07101d00e006202900b8028010005,8,0xa2807cc1920055101a2088407801d⟩,
⟨1431,0x364612805b81c80e205a02b015007402900c805c014005,12,0xa2807cc14880820b2e5e146990d31003a057c16a0591⟩,
⟨1766,0x1ac7ce8092c2fc12808c02dc10007f03e81c40ac054014806402e005,18,0x57d050d04c0189432884bb1e103c1c2cb8d3302be2b306df00fc05a80cbc2f08591⟩,
⟨1766,0xdd5e7404960fe07e03681920c105b82a01000780388184052005,47,0x4b04ad08fe931c060e8c1a8f5f1d504ad094f0ff6022e020402a095b183c6428c8706e61b4c01101600f79060204c82c882d401f863e82b298fb0e9456bcc7e832f0bc247949c80f5e1eca5d64bb3178d303e648c6398e3e⟩,
⟨1885,0x37afbabce884a02300fc07002000fe0710308150060029010006c032005,29,0xc8919e033045760f081e0e020876b190c321e34cc69a06f504be045c148812c02be6438c851904060203f002202d4065e1644bf3981f⟩,
⟨2842,0xdebe74449612805b82000e206102b0150062029010006402e005,25,0x175f1a6407a825e05fb155a2074c86190f1a681bd428a051600aa20889c8001d02be03f016a032f0bc21644bf38e52⟩,
⟨2849,0x1bd7dd5e74425011808083f01c00710308150060029010006c032005,24,0x2be22d9c7b286b60eba097c096029102be01102c882d410d80204c86190f1a681bd408b8f6b2fce0c0419780fc⟩,
⟨2865,0xd3767442800c004000f8060020,2,0x3618b67⟩,
⟨2842,0x37af9d112584a023010105b81c40c20540148080032005,31,0x2c84af8191c16626430c878d331a681bd4436025f022e0a44040812c16343dac0af990e3214641018080fc00880b5019785e10b225e98bf38e52⟩,
⟨1885,0x37af9d109404602000fc07003601000710308150060029010006c032005,45,0x187531be26f4ab905140f20227825284bb1e0c02087b28b311dac1d747af190c3238643c6998d341ccc1bd43d8085310d83aa012f811705220204096015f321c6428c82030101f8149802202d4065e1644bd317e7⟩,
⟨695,0x1baace8892c2500f002b0150052019,18,0x76102b71dac6430304190f1a666450c89191c27206438c85190405a80cbc2f08591⟩,
⟨2849,0x1a6ece8892c25007d038816c0b205602a00a4040019,33,0x6ef1a3838ec7290c102fa8396442988431e780204096008400340c18c7d081d1b7a182030c06150c2c36d819785e123ca4e40bf39923056e3bf4c808ed6⟩,
⟨1885,0x1bd7ce8892c25011807e036016e07d03881840a80300148080032005,5,0x75d163438ec72905e1⟩,
⟨132,0x69bb3a224b09404601f807102b01500740290100064028005,54,0x7b28791137a35d0c3a97ff2ebe637cbe897d62acc30406f0875d02522d9c3c8087c15c022783d804bb1e1a210c754025f1e780a440410081025802100af801d303e648c76b0da60a4c09706998b2104d40b5019785e10b223d7815b8efd321c6428c82081d⟩,
⟨132,0x34dd9d112584a02300fc03881580a803a0148080032014,56,0x1b501974ab28ad70d4a3dac78415720ee41dfc3bd085a10d83aa069e85e705220ab84e418db1b5e63e81120228044a3de07ba0f920034000000c8084103a47949c80d3e2f4c6060c9199011dac09706d30d33164209a816a032f0bc216447af02b71dfa6438c851904⟩,
⟨132,0x1a6ece8892c25011807e01c40ac0540148080032014,36,0x3d45d6c153085a1a5c397025e00f902be007400d18fa0bf62b2c3028aad010834cc590825c04d447949c8190e3214641016a032f0bc21644c918f5e056e3bf4c808ed6⟩,
⟨132,0xd37674449612808c03f00e205602a00a4040019,53,0xf6b15b43c20ab788a81b4c3970733087c047834cc429886c1d5008b82f38acb1b7a272014f8291053c63e811589521ef03e4800d00000032132807e04d809a213540420ed6320247949c80874321c6428c8202d4065e17842c8981832463d7815b8efd⟩,
⟨300,0x69bf37624b03880e8052019,7,0xc2042e09251daa0cbc2f08874⟩,
⟨695,0x34de12807e01c40d405902a00e805201e00c805c014005,27,0x304077a0e3b1b6a070472e02a603d45d6cbe88320063e2034040008210b80b507870d341b0a3d78c8e1914321e643000e815f⟩,
⟨1885,0x10007f83841b40d806783041740b80580280136096048821c0c0040,12,0x279c4e445a812443100612cc2b98bc1c485a0080e12c7⟩,
⟨1885,0x1a6fce8e5d849612807f83e41b40d806082e810207a03881a00c806002f012808002e0148078032017,50,0x7071846307460d4809039f00465d3c0d812c503b832287a183bd2cee1d74616164f2b1e63702108b4e0a2c25604a4845f12c60154040887405a80cbc2f0859132285cdcc87990c1ef200740af80fc003463e88f293900a4c3dac7179598⟩,
⟨300,0x69bf3a224b09404601f807102a00a4040019,63,0x38806fb16351e804e8cc70184b31b4637c1830c2c2b16563c41108431d501d74acc08791e6a38bc77d0bb01de838ec7b58dc01cec233845382b71b4c011008c0f79003463e83120dbd02583d78c9186080bfc186030a86160c2419706de191c1a683614b9b9914321e64308f2939005a80cbc2f08591⟩,
⟨132,0x33a224b09404601f807102a00a4040019,27,0x216814f8dae12a43e48b4f04d1003235f4180807f1b0835b06bb80841dac64040960874321c6428c8205ce05a80cbc2f08591⟩,
⟨300,0x6f5c0d0030014808003200a,11,0x97011404d100000ab814f80812f1a5d9816a0591⟩,
⟨695,0xd916bd358e24b05402600b4054,3,0x351c6be8d33⟩,
⟨1885,0xdd56b1f2ec10007c83601ae0c905002280c0010,17,0x16ba1c485b08c5d18de311c623c89792bf083c4404b280f7931f41084718191c⟩,
⟨1936,0x69bb3a012805882a00d004000c8040014005,3,0x2042020963⟩,
⟨2842,0x11884001b40c105c02c0080021,14,0x9f7139123964f38a768b5428282d40c40184b0eae1d349c80b6b⟩,
⟨2849,0x11283e41b00d70500264122087,4,0x1f883fd0b5c16be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨3098,0x12588c038210007c83a41c20d706403041780ba0500270122087,36,0x28fa5160b8992d82bca5b8c9e012cc1c1e5508aaa0e241c4c410c9fe939125dc5a949c818b131786308c6f9852308c3948a5115982d7061ecc3e171b2d7c2c84b5b187d⟩,
⟨3429,0x46022508003e41e80e9070835c1900bc05d02e0150094,12,0x28b051f496c17132a845648ab598c231be5ad8b8d96be⟩,
⟨3686,0xf007042000f607083781b00d706302c014009d04d824410e060,9,0x11111ff2407491393171c4c61ecc1c987f⟩,
⟨3429,0x24b0e084001f20e106b83041780ba0580250122021,49,0x120a2438473098695542cc05684b3b93332d4459f0733162528f051f4b2f97202e1c5cfca2d154c1aca4a003a696a531786308c6418e530fa61c0c268e5229445ad8c3d987c2e363068948139028205af858d0bce1f125ae0acc0757⟩,
⟨3098,0x12587042000f9070835c1820bc05d02c0122021,21,0x16ba1c4c564897b93011aca306894814102d6c3948b5f13901f121d5cc5e18df16342f38b5c1598⟩,
⟨3429,0x6740130090034012406002900a0030014005,17,0xbdc049a09a8bab976400445e2cbc400810b221d482b2815f05ac1084c7d98fd⟩,
⟨3686,0xce8092c4601f80cd04a42000f905c028013c09502480e0032014,28,0x1c4c369cb5d0d492b2456082d785ac1b4c098c97b92f90cf04e449c815af1b7c5b6816a832f0bc25d90bc5991c32465e3498098bc⟩,
⟨3718,0xce8092c25209802a8124052005,15,0x881cb81b10b5803f016a832f0bc25e20bb2178b02be16442b298fd⟩,
⟨4322,0xd36092c23009802c00f4052008,13,0x6250bde09cc08c05e123ca4e4007e001c0b221594c7e9904⟩,
⟨4450,0xdd4eb1b4d824b09483e41c204901e809003c019,41,0x122e19304fc0c4c9891310063a4c7318eb2bce53c8b380caa03602fc4b9f889300443d74326038d0ca257a8acc06250cce19e0b6d190515522b30ad7990401f8007016a832f0bc25e34bc40ae7⟩,
⟨4531,0x34d80c105d02c413006802480a401800a,8,0x1aca4ad04b180fc0aca63f4c82001c⟩,
⟨2395,0x1a6c12584a418209802b012405200c,67,0x4a006b28e66308e256c75b171b309a6200c3e18dc16a02d38a0811b32bd450845e715981db056bc7868ae70d4018ec2f711621e6816c06d385af1a7e646469a939017be43882580f0612fa34c0bc505912ec85e2c65501b0004403f00af82d50aca63f419785e12f100adc743001c1b5c6470c91978d2db421d06df1904⟩,
⟨2395,0xd36092c25209802b012405200c,72,0x317663a871195ba258a53c8b9f8425112635947ae808e11381af840d0ae016c616384ad93d5195406c05ef8022320a2aa456615af2eae5e88bc48ae71b4c18ec2f711621e6816c06d385af21c45d90bc582d5065e34fc2580f062f1025f4698178a0b2203f0c8c8d35056e3a186d7191c32465e34b6d08741b7c057c00e056527201784c7e9904⟩,
⟨3429,0xd7a04001fa0f907083681b00cd05e02e816e0ad04e81e80ac054,17,0x13d12c1255d07a08d3b2b2455c4ab598dc31c063a0c7315ba29e45cfc9ef9557⟩,
⟨1468,0x19d012584a418004901c00a4032014,82,0xa74101231ce60e8c5c18bc1c464b1c21296770d8a02587a18caa1aca4f7c4e689ce0c76224c7ae82720ca02270570066715ce12c035f039f12fa3c207830f3412b634c0c8c85a8103416c02d685af0b783698c828b630b1c04f4554990a321c0adc6d7191c2f445d5cbb219231d0c5e28bc4978b2f105e346398acc2b5e36f8b6d0f7910e8057c00d18fa31f663f48f2939005ac0cbc2f085ce⟩,
⟨2395,0x8c02000f907403681b00b7,4,0x2b2255bcc6f9557⟩,
⟨3686,0x1c80d406603201680ac054,2,0x72c8d30⟩,
⟨4322,0x10007c83a01c20d806b833c16e087,7,0x4c5c881967c31b45b08842156d⟩,
⟨4450,0x3755b2107c83c41d2048,3,0x30b8b25171e⟩,
⟨3761,0x37540f907482a40e006a,4,0x2e723ad875894c9⟩,
⟨1385,0x1baad4de7404960e90540124082019,71,0x62ecc6f0e2416f44a84b3e16b61ed638c02b48c33187016104ad0eb62e1c5c7879a17001d8404f07488e8a1a5433b467801f905900b1809d98092f685eacbb217632ec05d980d8801d03425a6c00d05ac1a943560c7d02b71b5c63ec2c496da1b7c2b30c7e85ce1d506448c8c9911321c17845e711e5272031cc16a833c3218643cc8a191c⟩,
⟨4531,0xf083f41f20e106e03601820b7,7,0x5570c7398dc317062e4c5b95c2⟩,
⟨576,0x4a00d003801b80c0052008,8,0x1cc21e543ba033c066a0ab814f8240⟩,
⟨4534,0x334809804800a4012005,4,0x842158c0398076⟩,
⟨4537,0x11603e817c0bc05d82dc13e09d,3,0x4e1c9ca1546⟩,
⟨4546,0x11604001f20f207083601920be05c02dc12c087,5,0x16fb20fa55f8c3a18de⟩,
⟨5271,0x4620e1064827c132021,5,0x108c1ef061143ab874d⟩,
⟨5481,0xd37892c1b40d903000c0052005,10,0xba8c2c1bca38a8bc6992332386450c87990c⟩,
⟨5521,0x1ac911804001f80e106f03681b00d4050027c138060,6,0x9e016651c4c385cc5e18b1⟩,
⟨2351,0x32ee24b06002a00e2031,2,0x49c892f⟩,
⟨5714,0x359224b06002a01300710248104074031,11,0x24740d1976632466470c8a001a31f424bc8f29390⟩,
⟨5859,0xa401a00aa050024811003200a,3,0xb202d602d5⟩,
⟨6436,0x4620f906d03601740a004d8264122087,3,0x3ed07fa135e⟩,
⟨6438,0x6c8f4800a803901c40d2049,3,0x1f8462f0843⟩,
⟨6440,0x37af9d012582600ea0580220050010005,5,0x27072e1dfc54c1766⟩,
⟨6441,0x37ae05d02c011003a01b00c8050010005,6,0x138305071c17c01979766⟩,
⟨6443,0x353ba40ce8092c2900dc05401c40b00550248060010005,32,0x31726108711113c2cf83fd06770d2a08420b1816400e70aba4d48c93169c0aa638c4c8a190f1ab035540d896da1c7c15947bc98fa31f663f48f29390⟩,
⟨6444,0xd6483841b80da06a034019e0a004c822010e060,8,0x308a62f089e0e22210059f0705169c⟩,
⟨6445,0x8c017c0b001f00d8064028008,3,0x97428685f9⟩,
⟨6446,0x8c016007e01f00d8064028008,3,0x9742fc050c⟩,
⟨6447,0x133092c29007a03401740b0055024811003200a,5,0xd1819e05b8c16302d5⟩,
⟨6448,0xf006b03481740a2049014007002000d,9,0x174c2fda0e0c3ed039a1876229c73b0e8a⟩,
⟨6449,0x2e81620a904881ac08003a,5,0xaa111004a9c45388ce⟩,
⟨6450,0xe805d02e01520a0048823811808a04381ac08003a,7,0x60e4c341111200664c47fa8ed4⟩,
⟨6451,0x12583a01b40ba05402740f006b0300100074028010807c032010,17,0x1410279c15d879a991407fe643c5508e2f32181f843f10aab114e233876a0757⟩,
⟨6451,0x33a024b07402300d604001c808403e019,43,0x334490513cc289032282d10fa1238c59dcc33186530c8407080d1003326464c47fa99330ea41d2821807570b9c2b30ad796da1ef24794c7d18fb0c7617b89c805e131fa2a6c2c885a1139c166c7638ed4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6452,0x19d0133092c1d00b0054828012208c0358100072019,32,0x19a232282d1120a27985120b3b91c62722407080d101832642afc7639865308c61907d0986620063b5054d8ff51ef263e8c7d98fd23ca4e40b6d15af⟩,
⟨779,0x67404960e805802a414009604881ac09204001c80d8032005,42,0x69a014b0616643c31d8e2f321848704c791b221a807ec7d60d052cee33c02d11215244264d07d0983930cc61a0c3210031fea00740450ec71da856bcb6d0dbe1ef263e8c7d98fd23ca4e4054d89ce⟩,
⟨6453,0x34dc0bf04f81ac080036,4,0x27e22da04c78ed7⟩,
⟨6454,0x1e00e006b0348100062028,8,0x2f265fb43d887da114e233873b0e8a⟩,
⟨6455,0x69bc4cc0de06d035c12c07803a01ac0d205e02c015409204001f00f00500200088038010005,32,0xdc83794b6213152d7e5d0c7b28adb15ea2538c9b0c08058602882438ec41d8e3b505b58f352d4a06c4bac97b72fce607cc91991c3228643cc860ea8⟩,
⟨6450,0xd37e7401f20e8050027411c08c035816009204001c80a0020005,41,0x15952d6e06f8ac40e2f30f861ecc6f941016a02ce454b93ce07fe2a843f099320842229c4670ed4155656bc55f8f7923ca4e40c7d18fb31fa2a6c6b10daf2db436f85b58d8532386450c87990c⟩,
⟨6450,0xd37e7402300a004701ac0b00490200080032005,61,0x67a1c5e2538678167c326c32281de9937014400d42439932079264b8c968ea80c761894c97838e073e131401397e72f6e5d64c9181b11e6a647069a0d621b0a6450c87990c1cec3b1c63e98fd0bc236bcb6d0dbe02300c14045052604ba03f05460a980b42011c03b89ce023647949c80b6b⟩,
⟨6456,0xdd5ec8b3a024b08c030416e0a003581600aa0490100064022005,42,0x579956e1e4225289e7192e014418ec31283db180864a4161969b098a06c46ac190e32143b602f08a98008e63f4b6d17592f6e121c6781677191400d4c9180fc060a022803b89ce023647949c80ec7⟩,
⟨83,0xd3704601f00e803581800b00490200080032005,40,0xa6351c699993808420c2ca108dae1e04379879a8ec6323c3b64c87190a1db01738293025d01f8168402380770fc4263c08d96da1b7c63ecc7e87e32b5e3b585b40ed7023047949c80b6b⟩,
⟨6456,0x1a6e07c83841700b705802a40d6040,17,0x10ea299861985a88b4c169c4378af514211da82da076b8ec92b5e5b6876b0b6b⟩,
⟨6457,0xce807e02000f907b03a01820b805b82c015208702000d8032017,15,0x54108d789830a0e5714aa606782b2a26088f293900a4c4350ad78b6b⟩,
⟨304,0x49610107c838018206b02480e4032005,5,0x130116a2a5c76a0ed9⟩,
⟨6457,0x1a6e08003e41d00d405c02c015206b02000d8032017,27,0x55b4c9c969a31be46b4a240ecf2a08260c9e7063b0bdc19e04c10ed40bc247949c80526131e2da076b8ec931fa5b6876b0b6b⟩,
⟨6458,0xd3704001f20b805802a40f006b02c015409204001b006402e005,25,0xe708425edc7750b3932465324a660f271d5064e40d88d581d8c3b50c88990e32143b605b58b681dae63ecc7e8ed6⟩,
⟨6459,0xd3709981f20e907002a40d6040,34,0xb7181b11d6030ac2a20d1c1c7c643cbdb8eea1c6036b8c8a1923296a5324a668f271d503b1819a8ec71da86444c87190a1db05b686df0ed616d600647648f3c⟩,
⟨6458,0x37afa6e07c82a40d6055024810006c019,34,0xc99825d073e64e801381300ef2098c3129929098a64a0bb305e11e7864ecc9c07e310e856bc76b0b6b131e56605b40ed7139c173807e00770362006476485ac⟩,
⟨6458,0x1a6e07c82a40d6055024810006c019,40,0x2a0846bc4c189ba2b8a5530a6789b7210855b40ab969b116a6470c91993a1ab03b5076c990e32143b608f293902db4006486a0ec9327664e03f188742b5e3b585b5898f2b302da076b89ce⟩,
⟨6460,0x3645ac712583e41d00da04c01680a8005,4,0xbe351c6998dae⟩,
⟨2488,0x19d012583e41d00e006a83201820b705482980d605401b0064010005,34,0x57989b8325c14980f50d7413120974bad98030b721d286970d311a565ab83820ec61d143b502f0801d1e7803f0bb31923323864f02e70dbe2db46438c850ed8⟩,
⟨304,0xd3703e415206b024810006c019,39,0x64e4098025d04ea16e43a50da81a8e26e0bb31923323864f0c9d007718e66438c850ed831fa5b686df10d4327664e03f188742b5e3b585b5898f2b302da076b89ce0b9c03f000c8ec9⟩,
⟨2488,0x1af607c83a01b40d405b82c015208a04381ac0a8048,11,0x2d0cb4d18df23604340615990f1a903b6076a10d4⟩,
⟨1796,0x334426612583e41d00e006d03041740b705802a413008703581680a8048,39,0x3e70aba06e5219c55f0c52989030ce6190af815ed2c7241588d810d01ffc46f4615990f1a563588b5707042d4a26e0bb31923323864f076a190e32143b608f29390003236bcacc10d4⟩,
⟨2488,0x3e41e40e806d03501920b705802a4114087,6,0x5a1969a31be46c086810d4⟩,
⟨304,0x69b81f20a9035810006c019,56,0x1518014856a807b1aa4131c6ab8f5e0b06637c4db85ba0e944210ab698182ecc38c46b11923321e30b861589b81a943560382013001f817387620ec71db03b5076c91e5272063f400c8daf2db436f886a0ec9327664e03f188742b5e3b585b5898f2b302da076b89ce⟩,
⟨304,0x34dc0f905481ac080036,26,0x9bd1099234a159c2b28130327664e03f188741da847949c80ec92b5e5b685b598fa31f663f476b159816d03b5c4e7098f⟩,
⟨1796,0x11803e41ec0f207403601700b7050026410e036,12,0x137461c086c18402df841b0b8713012a985630c6f907f⟩,
⟨4182,0x46022c11088742020e506c03541820ba05c02dc1640a604c8258114036,8,0x25bc4d4c8d715c02a0826e497a9870⟩,
⟨6456,0x1c007b83041700b705982c0140040,3,0x2d3caa39549⟩,
⟨4182,0x1a6e11803e41d00b0035810006c018,36,0x29da2d3c767947621ac4158c9c119f30886104c2012f521585bf0b4d15752ada1c109ad937a20fe159c2b28ed423ca4e4076498fd2b5e5b6876b0b6b2b302da076b898f⟩,
⟨6456,0x19d012583f81f80f907803a01c00d506082dc15008003580a4032005,22,0x8c17600b721b983a50ef0323834b4695993c10923560763190e32143b608f293902db436f879e05ce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1766,0x33a024b07f03f01f20f007403801820b705402000d605602a00a4032005,20,0x2305d802dc86e60e943bc0c8e0d2d1a5664f0763190e32143b608f293902db436f879e05ce⟩,
⟨6457,0xce8092c2020f906082dc15006102a80a4032005,7,0x5d98c9182c0054617382c88076⟩,
⟨1766,0x33a024b11803e41d00e006c030416e0a803580a4032005,29,0x62504e6352c32c18182ecc37007af1923116a64e43730d842d3464e0af695f11ed65790ab78ed41db263f4b6d18df0b9c03f02c88076⟩,
⟨6456,0x6eaf3a024b07e02600d605802a80e0028008,8,0xc4a09cc32c18182ecc3d78c9198fd⟩,
⟨6458,0x33a026612588c01f20e807003641820b704c01ac0aa0380148050010005,38,0x6e384c01eba3c7c6b517612ecc5654160074a036230e82c008b5185c64e0ab40f400b065ad4ab6969a1ab03b1c76c991d1cd43a2873b15af2b30637cc7298f11b4c58fc76a16da⟩,
⟨4182,0x1a6e11803e41d00e005801ac080036,32,0x1afa351c6958da802645d98c91991c327864e86d306e600ec164407e05ce20ac6438c850ed816d03b5cb6d0dbe1dac2dac00c8ec9139c263c3f10130⟩,
⟨6459,0xd63e7404960f9074038015005802a00a4032005,12,0x1afa351c6958da802645d98c91991c32785b686df05ce⟩,
⟨6461,0x6eaf4dc23107c82c00d605802a8100052019,20,0x16340460af817663270648c8f293902db43b585b5959816d03b5c2e700fc0b2201d800c8ec9⟩,
⟨6462,0x34dc0f907403801b20b0035810006c019,57,0x4b60c50354c37606ea18083228161803c1538121cbf197b4084206c4bb117632ec22ce461702c005461d2851e08b5323864f4c9d8da6157e229c7638ed41db26438c850ed82db42dacc7d98fd1dac56605b40ed7139c263c0af90560b9c03f02c880760fc404c000c8ec9⟩,
⟨6457,0x69b81f20e807002c00d606102a810006c019,80,0x1a164c54b3b81f918103228161951e153803a024381b131a2305077618dd10445b0817f8294210855b40f9969b32281084bf597b42f7e5eacbc0991c16725d8cbb09760327a09acc9c82c00b681d287630e76066a3a287620ec718fa3b50c88990e32143b60b6d0dbe16d663ecc7e8ed6003a3cf0acc0b681dae27384c7815f20ac173807e059100ec1f8809800191d9264f86ac0d4a⟩,
⟨6463,0xdebec8f591a6e11884001f20f607403601a80c906302c012c06b022010006c019,54,0xb0894641ffa3270af98d0b1fc83420b45967719e04e5c6540c8a27226238c4b80af27406374c6d98da08424c54ab90b3916943b1c76a190a1db04e40ad796da16d663ecc7e8ed62b302da076b89ce131e612cc40039f004e03f00af80760fc404c000c8ec9⟩,
⟨6457,0x34dc0f9074038016006b02a810006c019,39,0x3700af80f6b327e44046158d4b0b582fa0842156d327a648c6b0990f116a38c06d40e31327235286ac0ed41db26438c850ed816d03b5c76496da1b7c3b585b5898f0fc404c082b193e⟩,
⟨6461,0xd63e7404960e005402600c0054,6,0x6be8d471a5636a0b6d0dbe⟩,
⟨1431,0x1a6e07c83a01c00b0035810006c019,41,0x5503e63050bf617850b2e34c402205b70b5e1d28c9e978d2ecc648cc8e193b327864e403b05910b9c2afc7630e76066a3a28c87190a1db05b686df0ed616d6007400c8ec91e78263c3f10130⟩,
⟨1431,0xd3703e41d00e005801ac080036,33,0x193513724e447fe92fb0ab0156496893792bda2d3083f85670aca165cc259875308a4158c87190a1db04e4076498fd2b5e5b6876b0b6b2b302da076b898f⟩,
⟨4182,0x1a6e11883601700a004c81ac080036,21,0x193513724e447fe92fb23483ed0968984b30ea47949c80b681dae56bcb6d0ed616d641fc764898f⟩,
⟨1796,0xd3703e41d00e0035810006c018,28,0x1c7c3bc06d40dae1ac255b4382105626f2159c2b28ed4321c642876c0ec931fa5b686df0ed62b30263c6c18ed10b2e2dac5b40ed7⟩,
⟨6457,0x19d012588c41f20e006082dc16208703580d8052019,48,0x15e626f445a89891ae8097c231804405806008baf17641a5c5e10bc2978203e21ec017f826b08421d4895b98751d8c233819a8e8a1da83b64c87190a1db01784b6d0dbe31f663f400e8f3c02be258c6c185ce01f8164403b0019⟩,
⟨1431,0x69b81f20e807001ac080036,24,0x327664e86d306e6327201d82c880fc0b9c1c102cb990e32143b605b58b681dae3b5800c8ec9139c263c3f10130⟩,
⟨1766,0xd3703e41c20d9035810006c019,36,0x1025e34421896332463bc08e90b4c1e645a6cb4c969a2d6c30bcb5383351da86438c850ed823ca4e40ad796da00323b2479e098f0fc404c0a108ed616d657a85b40ed7⟩,
⟨1796,0xdd5e7404961b607c830416e087035815806c0300148080032011,27,0x2bcc4c48d7430045d78bc21785137a097c0f887b00522118c022178d2ecc648c4670e8a0bc2007479e015f01f8164403b0019⟩,
⟨1766,0x69b81f20e8035810006c019,50,0xbaa8023086206d004b0c8a2cee43886b08d331b5c3bb8c8e070408421d4895b8ed11b06258c5a618752aca1b9803b00fc0b9c3b1c76a190e32143b60b6d0dbe31f663f44e7098f02be1f8809800191d92508476b0b6b2bd4165c5b40ed7⟩,
⟨1431,0x34dc0f907401ac080036,17,0x135b20ac4df42b286e62bd450842cb8ed431fa5b6876b0b6b2b302da076b898f⟩,
⟨1766,0x17103581a006c0300148090010006,6,0x14901f32f125e04bfd17f8⟩,
⟨1796,0x133092c2e007103581a0060011,5,0x90809283b107628ec7⟩,
⟨6457,0x32ec24b0fc03e41e00e106d03201820b705882640d606802d00d8052005,36,0x1a960b2056893620362121c546156d18560a7c6b0990f2f6e5e346998dae3228648c7780eec0e081b980398421251a360c4b18ec61d8e6444c87190a1db000744e7015f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6457,0xd3708c01f20e1035810006c018,33,0x156b26025a6883610ac30842d38c9c95ea2b5e36f800c8ec931f656604c787e202603aa02b38b681dae637cb27137a0aca63f4b6d0ed616d65c6c76a0597⟩,
⟨6458,0x3f010007c83681b00d706082e816e0b0050026410e040,6,0x836130130844d685a71598⟩,
⟨6459,0x3f01c00c804001ac0ac048,9,0xe311ab2643c6e00f5e185630b876c0ed9⟩,
⟨6462,0x6eac36c10107c83d81820b704b01ac0d005601b00a4010005,22,0x4c48b0030042c34bc209bc03e21ec002a981f2f1a3d9454b9923119c3a287628ec7003a3cf07b595f1⟩,
⟨675,0xdd5674049610107c83801820b705401ac052005,4,0x54622d476a0ed9⟩,
⟨2711,0x1a6e11803e41ae0b0035810006c018,51,0x1960697063b2f0415600f8984400aa61d0c0c178d327c3d7854b9923054601e4c9d8f6b32745794ab68d841d8c233874515af1b7c007400c95980fc404c0754056716d03b5c83f8ec9131e637cb27059726f41594c7e8ed42db43b585b59939⟩,
⟨2711,0xd3708c01f20b0035810006c018,53,0x122b24064e448e61935137851e0b7e15fa2c204b946e80dc0054657c0b910f6b167a6118c38119e30846104c2012f521585ab8b4d0a9723ca4e40ad780192b301f88098056716d03b5c83f8ec9131e6218b27059726f41594c7e8ed42db43b585b59939⟩,
⟨2711,0x69b84600f9035810006c018,54,0x82c15e51892121cab68c2b1ac2643c6998e301b5c645077807040dcc01cc210928d1b06258c54b99392e364de8b2718df1d8e3b50c8e8e6a1d1439d8c87190a1db02da076b96da1b7c2dacc7d801d139c263c0af87e2026000647648ea80b2e1594c7e8ed6⟩,
⟨2711,0x34dc0f9035810006c018,19,0x5c7c9bc937b20ac2a5c2b385651db46438c850ed831fa5b6876b0b6b2b302da076b8597⟩,
⟨4182,0x70036811406b03401680b00360148080032005,15,0x5e040f8976000aa046013588ce1d146438c850ed8003a03f02c88076⟩,
⟨6457,0x34dc24b07c83a41c00a8035816006c019,33,0x27072e06c4bb30c2b3246593cc87993d116a38c0718874a20ac3b5076c990e32143b608f293902db436f876b015f1d50173807e059100ec1f8800c8ec9⟩,
⟨6458,0x33a024b07c83a41c00a803581800b2019,12,0x185616b0b27990f327a38c07188ed4321c642876c05ce⟩,
⟨6457,0x1a6e12583e41d20e005401ac06c019,13,0x164f1a6616dc2dc85b4327464e476a190e32143b606df0ed6⟩,
⟨6462,0x34dc0f906481ac080036,28,0x1025e344b1992316985940b2703351da86438c850ed82db40064764898f0fc43aa0a108ed62bd464e454b859702602dac5b40ed7⟩,
⟨6463,0x7e036c10007c83841ae0b805b829810e036,5,0x154c137455ac842156d⟩,
⟨1431,0x34dc12807c81ac080036,43,0x34c44248d582d3464fcc3918df2f0a2d385a601f10f60258c02a80811d8c233819a8e8a1da856bcb6d0dbe003a56604c78ea80b9c164403b07e200323b24a108ed62bd464e454b859702602dac5b40ed7⟩,
⟨304,0x1a6e07c81ac080036,23,0x3a1815b8dae185c6470c91978d0b2e64f82e70a970fc404c076c990e32143b60b6d0dbe1dac2dac00c8ec9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7a00f001d803a007200e001b8036006a2a70c9b8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xf446d803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c64160031006100c0017802e805c00b6016802c805800ae015802a805400a40144028004f009c0134026004b009401240240047008c64ac02280443250010c02119290082010001f803e else 0x17602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c021404180820102020003f807e00fa01f03c8007b)) else (if page<4 then 0x1fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0196032806480c8018e031806280c40186030806080c0017e02f805e80bc else (if page<5 then 0x27c04f409e013b027404e409c0137026c04d409a0133061604c8098812f025c04b4095812a025204a00938126024a04900918122024264c80298120023e047808e811c0236046808c811820ac045c08b01150228044c08901110220043c087010d0218042c0840106020a041008181020202040007f80fe else 0x1d0c05fc0bf017d02f805ec0bd017902f005dc0bb156902ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a30144028605040a0013f))) else (if page<9 then (if page<7 then 0x37a06f00dd81ba037206e00db81b6036a06d00d901b1036006bc0d701ad035806ac0d501a9165a06a00d381a6034a06900d181a2034206800cf019d0338066c0cd01990330065c6b20196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a0a8c0c20580030606080c08180 else (if page<8 then 0x3e807cc0f901f103e007bc0f701ed03d807ac0f50d7403d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da0dcc07640ec01d703ac07540ea01d303a41b940e881d004de02a0066005f039c067c0e60eb03278072c0e501c90390071c0e301c50388070c0e101c10380055c0df81be else 0x46808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c10302050408080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fb01f5)) else (if page<10 then 0x4e809cc139027104e009b8136826c04d609a8134826804ce0998132826404c60988130992d325c098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a09101218242048208fc11f023d047808ec11d0239047008dc11b0235 else (if page<11 then 0x5640ac415802af04800ab815682ac05560aa815482a8054e0a9815282a405440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a1414202830a840a08140828004fe09f813e827c04f609e813c827804ee64e013b0275 else 0x5e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf17300b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8056c0ad415a02b3)))) else (if page<18 then (if page<15 then (if page<13 then 0x6600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d061864bcb71830a06120c20183830602580c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f3 else (if page<14 then 0x6e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc1990331 else 0x75e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c28384070664c01c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b90371)) else (if page<16 then 0x7de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0 else (if page<17 then 0x85c10b4216042b085410a42140427084c1094212042308441084210041f083c107420e041b08341d7420c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f0 else 0x8da11b0235870408d411a4234046708cc1194232046308c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0433086410c4218042f))) else (if page<21 then (if page<19 then 0x95812ac25504a90950129c25304a50948128c25104a10b78128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e else (if page<20 then 0x9d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad else 0xa5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed)) else (if page<23 then (if page<22 then 0xadc15b42b6056b0ad415a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a98152c2a505490a90151c2a305450a88150c0a285410a8014fc29f053d0a7814ec29d05390a7014dc5ba85360a6814cc29905310a6014bc297052d else 0xb5a16b02d585aa0b5216a02d385690b4c16942d205a30b4416842d019340b3e16782ce859c0b3616682cc85980b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205820b0215fc2bf057d0af815ec042057a0af215e02bb85760aea15d0c9985730ae415c42b8056f) else (if page<24 then 0xbd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c0d985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df993a0b7c16f42dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae else 0xc5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then 0xcd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d else (if page<27 then 0xd581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d else 0xdda1bb037586ea0dd21ba037386e40dc61b8837086e00dbe1b7836e06db0db41b6436c06d70dac1b5436a06d3324a1b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c416621b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad)) else (if page<29 then 0xe5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e122c6838407070e0c1c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc3770d6a else (if page<30 then 0xeda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eb81d6c3ad07590eb01d5c3ab0755292e30683a987520ea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e else 0xf5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e))) else (if page<34 then (if page<32 then 0xfda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f8264d83e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af else (if page<33 then 0x105a20b0415882a105220a04138826104a209041188221042208040f881e103a207040d881a1032206040b8816102a2050409881210222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee else 0x10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e)) else (if page<35 then 0x115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f else (if page<36 then 0x11de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a08b3116422c445808af else 0x125c24b4496092b125424a44940927124c2494492092312442484490091f123c2474b29091c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f0)))) else (if page<43 then (if page<40 then (if page<38 then 0x12de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b424bc4ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930 else (if page<39 then 0x135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982026064d44c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b88970 else 0x13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44db89b6136a26d04d989b2136226c04d789ae)) else (if page<41 then 0x145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef else (if page<42 then 0x14de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3b147428e451c0a37146c28d451a0a33146428c45180a2f else 0x15622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e32622a6c54d0a9915302a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a70))) else (if page<46 then (if page<44 then 0x15e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab2 else (if page<45 then 0x166a2cd05998b3216602cbc5970b2c16562ca85948b28164e2c985928b2416462c885900b1f163c2c7458e0b1b16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af2 else 0x16f02ddc5bb0b7416e62dc85b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36)) else (if page<48 then (if page<47 then 0x17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b79 else 0x17f02fdc5fb0f6c17ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba) else (if page<49 then 0x186e30d861a8c34186630c86188c3022c430bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60c8c18182e305860a8c1418263048608993b1820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf9 else 0x18ea31d0639870518e431c46380c6f18dc31b46360c6b18d431a4634192618ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38)))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then 0x196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c76 else (if page<52 then 0x19e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337cc950cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6 else 0x1a6634c86988d301a5e34b86968d2c1ccc34ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf5)) else (if page<54 then 0x1ae435c46b80d6f1adc35b46b60d6b1ad235a06b38d660212358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8064f415b8d3f1a7c34f469e0d3b1a7434e469c0d651a6e34d869a8d34 else (if page<55 then 0x1b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c400ea1b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d73 else 0x1be237c06f78dee325837b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db3))) else (if page<59 then (if page<57 then 0x1c5e38b871688b51c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c70915911c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df2 else (if page<58 then 0x1ce039bc7370e6d1cd839ac7350e691cd0399c7328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e30 else 0x1d623abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b01071d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e71)) else (if page<60 then 0x1de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb2 else (if page<61 then 0x1e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc54e8ef2 else 0x1ee23dc07b78f6e1eda3dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f31)))) else (if page<68 then (if page<65 then (if page<63 then 0x1f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f72 else (if page<64 then 0x1fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb2 else 0x205e40b8816902c205640a881499242050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c8051009137040208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff2)) else (if page<66 then 0x20e041bc837106d028441b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a0b21206640c88189030 else (if page<67 then 0x215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e91c220f841ec83d107920f041dc83b107520e841cc8391071 else 0x21de43b887690ec21d643a887490e821ce439887290e421c61b7408510e121c0437c86f10dd21b8436c86d10d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0))) else (if page<71 then (if page<69 then 0x225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511090a9a44208839106220a441088191022202440087f90fe21c443f487e10fb21f443e487c10f721ec43d487a10f3168643c887890f0 else (if page<70 then 0x22d645a88b4916822ce45988b2916422c645848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a410570ea8451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d else 0x235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b0a6a46688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c)) else (if page<73 then (if page<72 then 0x23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238247008df91be237a46f08dd91ba237046dc8da91b4236446c48d811af235c46b48d611ab else 0x245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef) else (if page<74 then 0x24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f else 0x255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then 0x25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af else (if page<77 then 0x265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef else 0x26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f)) else (if page<79 then 0x275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f else (if page<80 then 0x27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a46e49e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af else 0x285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee))) else (if page<84 then (if page<82 then 0x28d651a8a34946828ce5198a32946428c651880e6992728c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e else (if page<83 then 0x295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d149929305258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c else 0x29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad)) else (if page<86 then (if page<85 then 0x2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed else 0x2ad655a82c195682ace55988d995652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d) else (if page<87 then 0x2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c44ad95702ade55b8ab6956c else 0x2bd457a4af401cf2bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac)))) else (if page<94 then (if page<91 then (if page<89 then 0x2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb else (if page<90 then 0x2cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b208b712c8028f0b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b086c962b else 0x2d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb351669)) else (if page<92 then 0x2dd25ba0b7396e62dca5b90b7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a9 else (if page<93 then 0x2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea else 0x2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a))) else (if page<97 then (if page<95 then 0x2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a else (if page<96 then 0x2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa else 0x305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea)) else (if page<99 then (if page<98 then 0x30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a else 0x315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a) else (if page<100 then 0x31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa else 0xc91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 58, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6458) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6436, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank47495) j)) : ∀ i<6458, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
