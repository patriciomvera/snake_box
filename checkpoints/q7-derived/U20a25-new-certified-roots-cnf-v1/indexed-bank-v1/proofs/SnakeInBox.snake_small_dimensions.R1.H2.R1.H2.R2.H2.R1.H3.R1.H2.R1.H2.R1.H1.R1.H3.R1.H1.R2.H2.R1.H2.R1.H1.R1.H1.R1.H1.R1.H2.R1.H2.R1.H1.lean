import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<101 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x32dc01c0160a10010e070303c520020518031d0704041802951c0341531d040309042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a010703bc04251003090602308903880403411e0409020b06030c09020214080f13045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,526) else (if page<2 then (0x39d300c03240502328c08670303202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070232d35720030732d367104039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040701990f09030735b902100107050435ad01940709030507070301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c0300f031e050230a102bb01801f10410603318a018040200404318a01800206018802ff31a4020460411f1809032d02a530e62f100839600804019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c02019061106025d702f8502836c343719030c31100c022f32ff55018b100807320f090201e01807030e050204872f8503b3231d1430070303c4041c1904032f9902891f09030520100f0a27130425100f0336fa0514270202050c080230e002cb20510f07290703018732ff38019f09110e0821090402e933b40c022c300f0a07020e0b041c0f11030d0f0903050900,582) else (0x19f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510040331863b040801991c0c070301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c0502380102202002021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f050201c0200f10030c06025b019d329b7c1118060301c020180708070602019e31a877094028270906050a013c04050300,533))) else (if page<4 then (0x801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233d16122030333fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040301e333c620205009112e080331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d0803041806022f8501eb443c631c090107300a0336ff010806190504019d5b30e672020c2f180f0a100b032d30d002bb2f10080199070533b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b20240c0c050a00,596) else (if page<5 then (0x189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f04033384502047091728070202b3433d411727060201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e12022f8502e33807090a0526220907031d0d022f8502b301b7092f050336d7071110012e06032d33fb01b73018050333ac097603020211070301c0011f010e050336a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf08210603019f31b878122313060632d620107d0b080f0920090301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030406501f030e02220d080432f004b702052f85028b02160201a61a2511090504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040401c02117030436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023010050300,600) else (0x2f8502a20191430c2006021f01402830050332f003a641071424060331b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da2503350403601f03060b0c21070332a55940241b091803180901039538040612030315080104872eea1c03a90188050202b3433d38093e060231b8019f18030431e740300e0a183014050900,578)))) else (if page<9 then (if page<7 then (0x1e12d33f25a1c090f070201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c06035b34d60702077e0a20080231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205022f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050103da2f8502ca08191f0a0f3d420a0230a502f16011013e060235a9083860040432f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d2024050800,612) else (if page<8 then (0x1b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060102860332060705040291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f5c060102b343020402db1b020402d211133d41050201b632fc2040180f13070202f63d380952050102ba33bd1453245006012e2d30fc02db5805045b30fc02d2110e423e064f090132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050235a9083860040333a34c030c1018060201b52d33d0040194090f44050900,588) else (0x20010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630061500,365))) else (if page<10 then (0x2ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806032f8501ad0186191e20211236201f0b0310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920030501d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f080201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070800,580) else (if page<11 then (0x2d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721060101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e090333df01dd020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d201806022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a8100a0e050332d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060103db2f8502cf642d13031d24090231bc03ee0f022c040f05100902318a01804020180c0c080800,586) else (0x20043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f32080721080800,437))))) else (if page<18 then (if page<15 then (if page<13 then (0x1801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a011b028301ce120b05030c080401e0130507052b06025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e090400,491) else (if page<14 then (0x3d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331861f1c04019c21060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b844230301220b0200,469) else (0x3a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c0201003030d020c0c08210c0c030901400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0d00,424))) else (if page<16 then (0x318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6300e0109180e0700,406) else (if page<17 then (0x2008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa081376050101e302d130f60721010e29162a500b012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908090232f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a2207108100700,556) else (0x19d3390020432fa010432a96707092005011b01db01ff060338060201f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f090137090233946d13601f03152908022e01b501f72f8501db30480801852a210b022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af0103400808110400,495)))) else (if page<21 then (if page<19 then (0x70801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab070920110500,484) else (if page<20 then (0x180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0510140b00,416) else (0x1c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011110160700,442))) else (if page<23 then (if page<22 then (0x4001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df020230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b2806012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a0403400907730204180700,529) else (0x20e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f13160502028f01cb2f8502e2415f0828080132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020801022eea1b02e33807090f05212b07200c012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101cc2f853a02c920181f0948090201c1010501c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c003034001032001032f8502e35c212b0718020802028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111304190700,524)) else (if page<24 then (0x1c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020434d43503091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d4503031808020213374903032f8502d21009383d0b0708020233cf019e030332d4516e030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f30190a00,418) else (0x39d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c02021b0400,408)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x2bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09151c0700,502) else (if page<27 then (0x19d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701308501f601f1182711070504200a000180010132e102cc01850e4c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a31681e0700,524) else (0x180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac01804708350503432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c4738110502019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c03f0a0710200800,593))) else (if page<29 then (0x40c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070101cb2f8501eb01800f020649080532e601800f0838111f0901370a010180601f03020c060201eb01e01f060b050203d92f8502b21b021c601f090830200c00,422) else (if page<30 then (0x34e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a06780501018a01c107180a1605020a1f700b012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e30210400,458) else (0x1001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09032120240700,355)))) else (if page<34 then (if page<32 then (0x31c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e0701080502290f09060131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050270300,495) else (if page<33 then (0x1f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663280700,444) else (0x34b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f0701039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c210e290a00,426))) else (if page<35 then (0x338a010432c901044532c70878082e060031bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d31040290400,416) else (if page<36 then (0x30e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c2e0600,509) else (0x38b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c601053291183730040330fe038b181027280807080232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f11300600,526))))) else (if page<43 then (if page<40 then (if page<38 then (0x3d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010333ae01042eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac35050517481710310900,446) else (if page<39 then (0x1c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b71829060121060331f202b8070a310707130f090201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b020711270302050707220903071127090107070a090f470b0232f5018e020333af20342b0a050132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d60403330400,554) else (0x35a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e52360b00,520))) else (if page<41 then (0x1f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a3070f120f080a370800,552) else (if page<42 then (0x5a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad01810411310501080103021030370400,518) else (0x1b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490710055b080231e037091808510602090818262b063a07000180010171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c07110e0220380b00,496)))) else (if page<46 then (if page<44 then (0x35aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f050101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc03111304190601019e2f854601c518186810084f050b0136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e02043b0400,503) else (if page<45 then (0x2f8502cb030902020f05100b1107180d0230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae181008500501010e300504080109184e0a015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c02019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006013291552b03012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c1020060102ea09033d41170601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f061d3e0d00,597) else (0x19e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a0f060203d930d90180030531a831080199040301f90611110e050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f06030815060202d0071909080f065b080133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012901fc03040503090c1b070a08080c540f012f851a02b13f09081f0702019d3091180e01b20e110807110a032e338f0803032eea1b02d901090e1911071851400c00,546))) else (if page<48 then (if page<47 then (0x2023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d8510193041808410700,533) else (0x100e0202180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f043c410600,362)) else (if page<49 then (0x1001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f06011c184815150e060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a01802012001020801020210020160200202700103101002021008080301018001032001031004040301101002470400,422) else (0x1f00e020201fc02014b04000180010103d931e101870302019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c0403101008490400,377))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301701002020c02024b0400,503) else (if page<52 then (0x10100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f41011620044d0a00,440) else (0x5b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e024f0400,344))) else (if page<54 then (0x21010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b0103120601039801050394010503910105038d0105038804031110050101f72f8502eb3810380c07012e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0233f403041807020b1102030a1023240e0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef0402540400,402) else (if page<55 then (0x1e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01804808100f1003060b012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d1041040107010441010310311f03022eef02b33d43081722070106022003011c010135aa2020480e140601411f0f130401081010570400,405) else (0x33e8071119070315070301a001901f090f19100f0803030d0f0702030c0d0209110502080a0f021f050c010e0a170111070a0233e805020604012f071109035b319702c80e113806041f050202081606081f090308130a10050a0901270c0134c20103135a020231ba1f0504083f070426090135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060101fe01090b0d5e06000180010104021e0301040802020206180301181b02d1018d040204100202020e100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e02045b0400,448)))) else (if page<59 then (if page<57 then (0x338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b0708210702030319090305141c080206070a0705040818180902010e09070908011f080302cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c240802031c090305032d070301e01f090b042903070231e901e01f09083001023d0901319902b0041b030402043401033c0c0101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040230fe02da1902151117390801338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070230f61f0502020f0f0a10050a0b0208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010f0907090308130a10162a0b011f0302043807030e2809011801c80f090709030c2909030711070903050711180903180705040807190709190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c18071227600b00,630) else (if page<58 then (0x265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b0804020206020204041803012801020712160302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70180600400,343) else (0x35b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c0102080802020404650300,395))) else (if page<60 then (0x5b010334b301025b34b1020201e333d70180030132eb0e122049080601018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e040130a302da30104605017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d5020180040235914039066a0500,386) else (if page<61 then (0x1e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c40080134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102025b01032d34df0180700400,438) else (0x1c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051780700,482))))) else (if page<68 then (if page<65 then (if page<63 then (0x1e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050102cb26190908101a070103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039301020a201107071108060401860a00,521) else (if page<64 then (0x1b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080207070a100f121e070420010707050b050c0101870a00,525) else (0x2ca3f070307110604100f3803051220060106050301d70a1a04040302d90804200c04060402ca460307110505019401c0042c010303070302b81f021e040602b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f070302d90107028908300708050507010401010e010910080304050a0a260b0231e801e10f2116020f0703019f2911080404070a0e060b1206052d31f202b8030e2a060107071f0b02090709030c1907031c090202c9100f11080710070333c907210f110117070f09027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f410101870900,473))) else (if page<66 then (0x19f2237030407111335040407052b030501b201bf1029040401b7180821040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c001370304081c0c190404018801b60a300807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a02510291100f30050301af121f030431d0281703070717070302ac210137040402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080a01870b00,524) else (if page<67 then (0x1c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a07070302ac070711090f0b0601210a0201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a07050d01870900,450) else (0x33c907110e11050402bd100206110e0208070504110707020b041907032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c110304030c09030920040808032d32f901df030531c401b60a1f04050a0e020807120604070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a1805021a02b118270908070a080201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139071201870800,501)))) else (if page<71 then (if page<69 then (0x19d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0134a307050218021e0a071f0a0201a7013711031c0602318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060107110709010818070202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f08024f01b0220e12050301b728080a040302b1070831040402b8081021090e2201870800,537) else (if page<70 then (0x1b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d1120703021329080331d501b3019f4104042f8501a201b007182206042f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180901880900,573) else (0x2bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b3370920040213029d0e01091b130a1f0902319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b00080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204033e01880800,427))) else (if page<73 then (if page<72 then (0x1bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e02040705021a0f050407240c030402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115018a0800,477) else (0x420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a1814018b0600,402)) else (if page<74 then (0x1c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2021040401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021020018d0300,388) else (0x40010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e31003050719100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f070232900104101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040801900700,435)))))) else (if page<88 then (if page<81 then (if page<78 then (if page<76 then (0x2d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d06022f8502cb1f09030c08111f01910a00,424) else (if page<77 then (0x8041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d438040301950500,396) else (0x20010308010333ef010401b53393020402af1801100402020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e030809012f8502d208190f1811070801400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11090502070101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140041c01970400,450))) else (if page<79 then (0x1e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f8070305283001990700,385) else (if page<80 then (0x808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c042908021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e0105041724019b0800,446) else (0x35b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021010019f0400,413)))) else (if page<84 then (if page<82 then (0x1c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0803010605020a010315090e120b0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a40700,409) else (if page<83 then (0x31c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f8110106091706032f8502ce0b1118081107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e02023801030808020238010308060201a70400,431) else (0xe01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff030213182001a90700,410))) else (if page<86 then (if page<85 then (0x1f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c0702030c0913080408110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041001ad0300,432) else (0x1f80705130a20060102130a061d050101fb04030e27050201ff05011b1d050202041805011a060232ab01ff070a0709060301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b10400,431)) else (if page<87 then (0x1fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f80704055b31cf01f80106110e0703019907070a07070220080102b00711030502b007070a0707041e080101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060202a5071f04020b110701328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d070132ab01f807070a10060201f906051309050202b0010631d101f80711040402b007070a0e022107010801030220020210102001b70400,497) else (0x8180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f8503900201020240030104010302202001bb0400,460))))) else (if page<94 then (if page<91 then (if page<89 then (0x1e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c2001c10400,323) else (if page<90 then (0x41c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020234a7010433d001045b33ce1f030302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e01805021101c80600,332) else (0x1c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a103180904030801cd0800,325))) else (if page<92 then (0x80810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011801021c040803010601d50200,372) else (if page<93 then (0x121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c1001df0400,316) else (0x1f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c03010208020204040801ef0400,297)))) else (if page<97 then (if page<95 then (0x1cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5029b0200,278) else (if page<96 then (0x19f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d002c50200,280) else (0x18f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a402e90200,280))) else (if page<99 then (if page<98 then (0x188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c0101019701010194038d0200,268) else (0x4f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b10200,217)) else (if page<100 then (0x2b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015403d90200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f03fd0200,257)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6458 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6458, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6458,0xdd5674049612907c83040d605501b80a4032005,34,0x1f0bee0c700398057842a2bfe50cc720165b059830d4bbd017f2f425e7877391f627426444c8985e00b56057403d0dbb1b965ac86b396f132646490c900ee6⟩,
⟨6459,0x19d012588540aa0370148064022005,12,0x4a02645f7063801cc02bcbbd05e001fc16ac0ae807a⟩,
⟨6460,0x7842000f907403681b00b8,5,0x159d31e46338c6798cd⟩,
⟨6461,0x1baad6387e02000f9070835c1920b8,4,0x2e2c5b48ac99668⟩,
⟨6462,0x1ac8d4de7404961e008003841b00c905002740aa0370148064022005,16,0x4406d804d977719640674711062c0be84e842f000fe02ba01e873104aa⟩,
⟨6463,0x37559d012584001f20e1064830410e06b02a80dc052019,42,0xab3964b2b023d409930e3326484248a0793a2327c63d8c3098f031ea64f421514331cc43b5477111f62742570c00c9911322664a888996b21ace64f0b2d8dbb3264372cb34192432403b98ad616f1⟩,
⟨6464,0x1bd6d37047022010e08003e41920a0035818408002000e8050022008,34,0xac818962eaa2d644b98f6c06c00780060809911bc3b88c998e791d303a1400e80191dae56b05b88ee52cb636ecc9919391b965bc4772192432403b9832d8b74⟩,
⟨6464,0x37ada6e104844021c10007c832414006b03081600aa0400100074028008,35,0xd7c0518f6c09a65d547970b3c0864650033499331cf23a6074293a116e23b94ae180191dae6444c8996682cb636ecc9919391b965bc47720b74324864807731784⟩,
⟨2883,0xce8092c46210006082e0122040,2,0x9640b43⟩,
⟨6465,0x3755ac7ce804001f20d70648304122040,17,0xb4331ea5b64b6997162e482cf09d095c32b5859a0b2d8dbb3264372cb788b74⟩,
⟨6466,0x37ada6e0e005c023c11008002f01700a00358184080029010007c02c011,30,0xabb0f732ace393064a091f19f6128421c8efc01982c6c76f897316c22d6876a99331cf23a60742992432403b985ba0b711dca006476b9939⟩,
⟨6467,0x7042000f907403681b00b8,5,0x159d31e46248c499891⟩,
⟨6464,0x6f5b4dc10007c832414006b02a8100052019,48,0x32844f8028c064e0c70650007f007a0eb81780bbb978a2ec65dd8c08976c2ef204c871e0ee71dc41760c9f899300323b5c21919412d64359cc8899133286596c6dd99321b9659a0c9c992432403b98ad60b711dca5bc47720b74⟩,
⟨6466,0x1baad6387e02000f907403601ae0b8,4,0x2e2c5b4cacf16d9⟩,
⟨6468,0xdeb07f03f417e08003f81f20e006e03681780ba05401ac06e01f,18,0x7b60e522ba02c1c34f0f500d603dcc7698ed5326639e474c0e851c783b9cc9c8ee2⟩,
⟨6469,0x1ac812587201fe0f907403601ae0c9060821c0d604e,13,0xf522ace3fc884a100726485a5067c0cfb1daa64807731113⟩,
⟨6468,0x37ad9a212585f829c10007c83801b40d806b83241820ba054028410e06b02300dc03e011,32,0x78a0f4c354849f328a65109d413e00c9c18047698c870be84e84c9519321c783b9c77118f631e063f4c7898a431e66508b3419392b586490c900ee6⟩,
⟨6464,0x1bd6d3704001f20c905401ac080019,67,0x25cc5b3836003c04ec004c868b0c706510ca0194308646504101976c2f085f04bb197db305e5de4bbb977602641d702ec0e3c327e23787710ee7326639e474c0e852742570cc889913003a56b05b88ee5132603f803d07f400323b5c6ac96b21ace35342f00c7d2cd0596c6dd99323272372cb788ee416e86490c900ee6⟩,
⟨390,0x6eab3a024b08083e41820a803580a4032005,29,0x7001a4e559c099075c1df817600c30e3c2c0a5808aff96061ef43b547710ee7326639e474c0e853248648077305e01b7664c86e596f1⟩,
⟨6465,0x1a6e125858029014608f04300fe06b03081540a004901b806401a008,23,0x10e434f0518072618e066086690df8341810202cf11703a6000e8d590368006476b85be1cc41d702f00ee4⟩,
⟨6468,0x3755a6e08003e411806b0308144092040,33,0x184b204246bc5a192af2e663b7c2190cb21df4125c61d0c401a6a3b5077119273248648077311f627423b5cae18b743222644c77215ac16e23b94c951932⟩,
⟨6469,0x37adba910483e41ea06102c0154088014,5,0xd611ed8134cbaa8f2e⟩,
⟨6465,0xdeb69b81f20a80358184080019,85,0x3cc07a61aa4b4d06382a6200f8075843231ce2d0cc798f3f2b526514b6b0edf1ee6081075a0eb732820b3c18c9944075e5fe4be500222ebe5f54be0978a2fb65de0bbc97772eec04c81a20ed21da6321cc998e791d303a14c889913003a3d2cad6099301fc057403d1928324a64a86ac96b21ace06d02df0c35328006183fa00191dae2dc47728ee71a9a36ecb788dcb1dc81780c9219201dcc64c8c9c8b74⟩,
⟨6468,0x1baad3704001f20f1070835c0d6040,14,0xc79194216d25ccc76f992432403b985ba0ee42b582dc477296cd⟩,
⟨6469,0x11903401980b00560248110010006,7,0x81016902d12f945f04bbc9776⟩,
⟨6458,0x6f5b4dc0f905401ac080019,62,0x69a8e3305a8503cbe4068b0044012c1d3994531a42d0c219047005763ad077e19442d9a50cc72019410b7c06d061a9940030c64e8b590d591ace3534c928dbb325464a0c9919391d303b9cc9219201dcc5bc46e58b743222644c772001d2b582dc477285e001fc16ac4c9815d00f41fd000c8ed7⟩,
⟨390,0xdebeeab3a024b07c830415008703580dc052019,24,0x74e007c2df0c35327e39001660d4d1b760618c990ee73248648077316f11b96178007f05ab02ba01e800c977c⟩,
⟨6463,0x37af9d012581540920380120064010005,7,0xe9c01385be0368178007f177c⟩,
⟨6464,0xd3703e415006b02c0154080019,51,0x5b38ad48b3c1d6e0a8429204c82d6263d43010bf016865814baa8638004e10c8141004b01080e9c08c00e606883b882fa11f62742570cb789911322656b02f000fe0b56057403d00192ef85e8c0c3193a0fe8264c76b8ee416e23b945ba0d67⟩,
⟨6465,0x11804001f20f207403601ae0b8,5,0x17122da65678b6c98f5⟩,
⟨6468,0xce8092c23003700c804401a005,3,0x18e00578099⟩,
⟨6470,0x1a9dd37092c3c0100070836014009103581800aa01e,10,0x96b0e2602941a2c31c0ee400323b5c6b39925⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1488,0xd3704001f20a80358154080019,53,0x76616b24f80024064e0a301804ca30c3201021740b330eb731a46504b588b4306883b9877105f42742570cb7895ac2f46359c16605e0327e16ac6d992af086465100138bee328003f80ae807a0fe85df0c9d099300323b5cc8899131dc82dc47728b74⟩,
⟨1488,0x69b81f20a80358154080019,15,0x3734b028f7a0ba03568ca0018632741fd04c98ed71dc82dc47728b74⟩,
⟨6464,0x37579d012584602020f906082a00d605401b8064010005,16,0xa3018e002406700eb837347b68d4e2c0a57fc7bd192432403b982f005ab⟩,
⟨6471,0x34dc0f906e02a010006b02c810003e019,57,0xd711b2233e0b6803cc1ee84b6069a8e35160638c86a718d207b818302cd8b43009010280ce8518015e09a830086b31da6321cc9219201dcc17d09d099131b785bc46e595ac0bc003f82d597e1306a65002e801862ef864e803d07f41326006476b8ee416e23b945ba0db3⟩,
⟨6471,0x34dc0f905402000fa06b02e8164080019,58,0xc9e0e352e6a2c3077f05251a3401645f28be21a7e3058a198027009001586a7039e0c0619c03458638328e3b507690ed31dd06490c900ee60be8644cb788dcb1e9656b02f000fe0b560574bd19814328017400c3177c327401e83fa099300323b5c7720b711dca2dd06d98ddd⟩,
⟨6472,0x1bd7cd101f40f007403901800ba05a02c815006e02900e806c032005,18,0x1508be50a483058264002700900158332039e0c06178007f05ab02ba01e8bbe17a3⟩,
⟨6473,0x6b240b4054,2,0x6a00d91⟩,
⟨6471,0x34dc0f906782a00fa06b02e8164080019,39,0x38c8c6912d8168606743598638286665206a70ddb1b40651c6ee8ed43248648077305f43226372c7a595ac0bc065002e801862ef864e803d07f41326006476b8ee416e23b945ba0db3⟩,
⟨6472,0x1a6e07c833c15006b02c810003e019,44,0x2d624fa4b498e321c664b606a718d20b362d0c024040a0c9c067428c00af0c021acc771192432403b982fa13a132265bc4ad605e00b5665002e801862ef864e803d07f41326006476b8ee416e23b945ba0db3⟩,
⟨6474,0x6f5f3a024b080030415009f04c021c0f006b03001640ac054027009003a008,18,0xab38e02192832340278c161a9c3b5076a9924003236cc67d8cf83292372cc900ee6⟩,
⟨6474,0x34dc0fc07c82a00d605902b0138080019,43,0x2d0cac801da0b9665287970ae30cc819cc34586383290651c67c0ed21daa3b88c900ee632263d2cad605e002ba60b8ca0177c00f40064ca485d01b9636cc7b6818632741fd04c98ed71dc82dc47728b74⟩,
⟨6471,0x34dc0fc07c833c15006b0308164080019,35,0x2d0cac801da0b963b9877119131b9656b0ca005d02ef801e800c8db30ce63cb857186640c70652076a8ed2328e3db40c307f413263b5c7720b711dca2dd0c17193a⟩,
⟨1429,0x34dc0fc07c833c15006b02c8158080019,51,0x3bf82ca87642e6a3adc5a1993c31a438ccb3c8cb2009e31f4a061433182c3538ca3868b0c70652077416f11e9656b02f0015d32800618bbe193a00f41fd04c980191dae2dc47729925329236cc69f992432403b9869e0dcb1dc82dd076a05d0⟩,
⟨6471,0xdebe7404fc24b04801e80b204901b80a4032005,19,0xa845f28529004e3250ca20037009010c83b219113226178007f05ab02ba01e8bbe17a3⟩,
⟨6472,0x1a6e13f04001f20e106c02440d606002b0150098040,35,0x223caec98952afe618069c15671c384b587078c9419643b5045c08de1daa3b88c900ee627425bc455c15c3159a65246e5943331a463d45a18ee416e856b05b88ee5⟩,
⟨6471,0x69b81f20ce05401ac0c005902b013c080019,42,0x1e603dc0c18012028c0638009e30e4ca41947182c353876a0ed31daa321cc9219201dcc17d06e58f4b0bc016ac0ae97e1328017400c3177c327401e83fa099300323b5c7720b711dca2dd06d9968e⟩,
⟨1429,0x1a6e07e03e415006b02c8158080019,40,0x182079831c03c90a30080c02405c10eb8651c2ca994a2f845d9069d0ed411bc3a607698c871b9600742f005ab00f40064bbe17892fc217407b6818632741fd04c98ed71dc82dc47728b74⟩,
⟨6471,0x1a6e08c04001700a8035815c080019,17,0x71a2d6202146c78d891b200d107710b711dca5bc47720b7400323b5c2f007f4⟩,
⟨1894,0xd3703e415006b02c8100042019,53,0x16c12b965ab83b3172616ae2d68b9480812bf23adcc8098f516782d0c6a707640b3611043b503441dc43ba09d095c32de21780bd18d3f324864807730dcb1b665758baa8595328e65002e8018600f41fd04c980191dae3b905ba177c327456b05b88ee5⟩,
⟨6472,0x37afb23ce8092c46010007e83e41820a803581640a802400e8064010005,27,0x5a1cae58cb22e4c013c6a717291864172cafc95f82b206404c7a8ee21dd06490c900ee62b581780c9299491b9636ccaeb1755⟩,
⟨1429,0x69b81f20a80358164080019,46,0xf0194412e610c8a010b43312c652034586380a3001203b315d60b2a2378c889913003a16ac0ae976f1a7e6490c900ee62ec834e8ca39940030c01e83fa099300323b5cbbe193a2b582dc47728ed40ba0372c7720b74⟩,
⟨1894,0x26012803581000700290130090020008,6,0x20d0834053c0a8445c08de⟩,
⟨6472,0x6eac26010007e03841820a004f825811c0810358100062010,10,0xc4a8b5d30d8501892a8f09083425cc45c08de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨390,0x34dc0f905401ac080019,75,0x5b3459e0f0e1d6e0aecca40dce1ee4354c79704c70a481d983010603204e2d0c34586380a721da82190d4e0096021008c00e602641654bd299311a7c34f469d0d3f328e65002e80186305c5e8cbbe193a00f405743fa0ed41d0a0d107690ed51dc46490c900ee60be847d89d095c32de2372c5ba191132263b907a595ac16e23b942f000fe00323b5c2d58993⟩,
⟨1429,0x1f20da06082e81600a9048822810e06b03001680ac054,11,0x4044ad394e02bfe34fc69b0ee23248648077315ac⟩,
⟨1488,0x8003e41e40da06082e81600a9048821c080021,10,0x808987c29be2d5c38d11f627422dd0ad6076a⟩,
⟨1488,0xd3704601f206b02c0100032008,34,0x1410e3c2c0a57fc2e805950a381d70219026800ae03987710ee723ec4e84b788dcb3222644c2f000fe00323b5c2d589930fea22140c30b711dca570c7720b74⟩,
⟨3406,0x69b82320f905481ac080010,43,0x247c77e0d352c043de87d78b5b312861f0c3e901120064abc2068432117023788fb13a11dae5bc4c8899132b581fd44428b711dca570c7720b7430225e9cbbc8f3632725df07a58ee2324e6490c900ee6⟩,
⟨6458,0x33a024b08c84041f20c10358160040011,20,0x9421c0077e0e3c2c0a5808aff96061ef43b8877399331cf23a60742992432403b98c9c977c⟩,
⟨6464,0x1700b402000f00710358144050011,8,0xfd0249824c048a1d0a3a607690ed3⟩,
⟨6471,0x674049610007c83c81d00e106082c0152087,7,0x43e8ad394222866570cb7895ac⟩,
⟨6464,0x69b84961700b4058029014607002000f007103581840b00550140080022008,19,0x19a431c06fd0d1a081013281b40fd03468ca00e851d303b487698ee4003a006476b8d59⟩,
⟨6472,0x33a024b0b004401c008003081540a00300100044010005,7,0x18e01ef009901501be012b85f4⟩,
⟨5723,0x6eab5e80f906d02c015208703581840a2011,13,0x165b21fa30d424b8d351dce3cd87a58ee2324e6490c900ee6⟩,
⟨6464,0x1a6e0b805a02c01480a304c02200e004001e00d606102c01540a00400140080022008,9,0x7c23290650045c08de16e83b9000c8ed7⟩,
⟨1166,0xdeb69b826010007c835c1520810358100062011,45,0x48e2a3a51685b391c2312c5388b6b17552bac3dcc7b60e4c1c961f0845c08de326639e474c0e8523ec4e8455c0acd2b5838f0ca38f361e96649cc9219201dcc1fd444295c31dae3b905b88ee516e83b9cc9c8ee2⟩,
⟨1166,0x69b81f206b02c0100032008,67,0x405c61a9567059e32501020cfb07a618e004d8099014602a012b848e3280596c71e1947327411046a716b21ab2359c0e78dbb1e6c64c8bfc98012f4e5db0be518112f8264e4bbc17792eec5df02e80e981daa3b8877399273248648077311f627425bc46e5801d00323b5c7a585e00fea22140c30b711dca570c7720b74⟩,
⟨1488,0xd3703e40d606102c0100040019,54,0x38317f80cce2d6cbea8cb230f80e1889a9011201e40608e514c81864649409c0ed2190e3b88c900ee623ec4e84b7895ac0fea2214ae1830600ea020003d92af16e23b9431c0b74204e1a2c25709931a9c061807f00191dae10c816f048e06886444c898ee4⟩,
⟨4119,0x2020f906081ac0c005802a808003a005,8,0x28e64e47b68e3c2c0a57fc7710ee7⟩,
⟨5723,0x33a010007c83c81820b0054824410e040,12,0x202261f0a6f8b57168647d89d095c32de256b09578b74⟩,
⟨285,0x69b81f206b02c0100040019,31,0x405c2ca86380ba0047425711f627425bc46e5899301fc00646a7165b08640b7824703443222644c3fa88852b862dd00c30ed71dc82dc47728ee2⟩,
⟨285,0x34dc0f90358160080019,49,0xfaf070c61f061910112fb46494a7019391c82390071e075c023a57fcb2d92af08640b7803d808000ea0c1824703441da4321c7710ee73248648077311f627425bc400c8ed73222644cad605e00fea22140c30b711dca570c7720b74⟩,
⟨468,0x12584041f20da06082a413006b03001680b2005,17,0x1d41aac34d86ad14e01b9a39006da8e3c2c0a57fc7bd0ee21dce6490c900ee6⟩,
⟨1166,0x674049610007c83a01b00c105802a413009004381ac0c0037,16,0x33a4358bbe14ce3272390071e19471dc43b9cc9219201dcc5bc400c95ac⟩,
⟨468,0x34dc0f90358180080019,33,0xb5b28665c3cc488e4029b05358a6f14e0091c596c0ea0ee23248648077316f11b96006476b95ac132617803fa8885030c2dc477295c31dc82dd06d9811d⟩,
⟨1166,0x364610007c83c81b40d806482c015208a,5,0x11c228d853388e814c8⟩,
⟨285,0x1a6e07c81ac080019,43,0x3bf868d16021ef412383f40d352ffe603c69f90fd299034e82e085c90b9617180ea0db3023a1fd444281861da83a1474c0ed21da63b88c9219201dcc47d89d08b711dca3b5cae196f11b963b905ba0f4b⟩,
⟨390,0x1a6e07c83681820ba054828013206b,14,0xa700fd321503f843fa90b020102214771192432403b9876b95ac⟩,
⟨468,0x34dc17007c836016008803881ac0d0040,28,0x8643ec42450d35124c34687bd0b4730ac15a07e90fd11da43b4c77113a11dae570cb7899110aee644c2bc811d16e83b905b88ee5⟩,
⟨1429,0x1976094026411208703881a006e029,6,0x238043205764008183083c⟩,
⟨1488,0x3647a6e07c83a40d6040,35,0x10c806a129e12e607502ca98142f463bf89c519392e6a64c8774192432403b9800c8ed7322220f03fa01860af215dc08e99132de2570c7720b7416e23b944c98eb7⟩,
⟨3406,0x34dc24b07c83a41820b104c81ac070029,26,0x24c0c35123059a077e181032725e7cbd180d408644a7876f89731da43b4c773992432403b9800c8ed73222644c7720eb7⟩,
⟨468,0x69b82e00f907481c40d6040,38,0x48c0498090230c82191009200407507690ed31dae6444c8e0ab8159a3adc9c6192432403b98c92992a0ba0353841e09930fe806182bc96f12b8615dc08e99131dc82dc47728b74⟩,
⟨4119,0x1baad6383e41d2070,2,0xb998efc⟩,
⟨5723,0x1f20f207883a41b40c105d02c0140040,6,0xb878b572e505c7cb0115ac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨6458,0xdebebd35399a211283e41b40d805c028010e06b0120060022008,19,0x9c04c81b4186413b83270d56201241e82b510bc1fa46160771192432403b9800c8577⟩,
⟨6464,0x6eaf4dc0f907482400d6040,52,0x13ea2c6c6a58b581ac2076c7b68dcd1c803dd0b0295ff2c0c3de85a39893327401dc2190ed327426444ad6015d00323b5c6dd8dcb27186490c900ee6324a64a82e80d4e1078264c3fa01860af25bc4ae18577023a644c7720b711dca2dd0c1a9939⟩,
⟨6464,0x3757a6e07c83a40d6040,52,0x1a9627d46b08b1b1eda37347200f7416b05814aff96061ef441085a3984130ac15a07e80fd21fa24008ca0183532723b4c77113a11dae56b06dd8dcb27181740c9219201dcc353841e09930fe806182bc96f12b8615dc08e99131dc82dc47728b74⟩,
⟨468,0x1a6e07c83a40d6040,37,0xfd20b2a2d5cbcf95ff302039000ea0e4e1df86500b2d8d4e2718174075b8ee2324864807730ed7322256b041e07f4030c15e42bb811d32265bc4ae18ee416e82dc47728993⟩,
⟨1488,0x67402000f907903a01820b0050026410e040,11,0x4e1085f16ae31e461609b90b572b865bc45ba15ac⟩,
⟨388,0xdd504041f20c10358124052005,5,0x1841c783b8877395ff⟩,
⟨388,0x19a212588942020f906d03041400870358168052018,27,0x34d833501da1eda37340c20c180c9c363480490020ad442f07e918581dc40064ad60f7a2bfe58149c51602324864807730577⟩,
⟨3406,0x1bd7d646a6f34419c060828013207d02e8154052005,15,0x1dc2190027245c0ebc90a064e196419a85f78cc2020264440ae8ddd⟩,
⟨5723,0x37af9d00cf06701c00c1050026410e08003f81f40d606002e816806e029,21,0x1254205c423867c068b1a06379434f0b1b1bbc2c2c5178d361a9c3904c9219201dcc644c00c9835⟩,
⟨388,0x3757a6e07c82c00d6040,48,0xd362c6c69f863816b03bf86b086701c923938b2d8f6d1b9a3dd0c9c8ed31daa6490c900ee62b58264c7bd16062bfe5808b02986a30c8624c0c205d003a83b883fa01860aee570c2bc811d1b965bc4c898ee41dae2dc47728b74⟩,
⟨388,0x1a6e07c82c00d6040,22,0x7270e3c1df80610b0115ff0ba03b88773992432403b9876b8577322615e408e8b741dc82dc477281d4⟩,
⟨5723,0xdd566881f20f007403681820ba054028013609904381ac0b405601b80c0052011,30,0x1f179e03680c8475a0c32212c192cca095ff1c8035c0c928e4e1a7e36ecc950efc325064c81a20ee22b5805749c5192432403b9803b8019⟩,
⟨6464,0x37af9d007c83c81d00e106c03041620870200090030008,39,0x512cb8814fe17ee4c709da80270d1642f45b080990cb663ccc7898f026164c3898904ee0c9c401c85f107a0ad415acca1959b2bfe4e84b7880192b5815e45ba0432253c15dcc889913⟩,
⟨6471,0xd2005c01f20f007403801b40c105d02a014009b04c821c0d606903001680ac030,21,0x91f1ef434d4ca090b9212c30c8c928d7018e03bf87208db51c803b5077115ac27146490c900ee6⟩,
⟨6472,0x1babd64668833810107c83041400990358154052005,8,0x1a9c3db46e696051ef464807731939⟩,
⟨285,0xd3703e40d6040,60,0x1864038c84b11b932826520c32193a1ae0649469f8dbb32543bf8727194732800350c0a17a32ede64e4b2d807708644e2894f0edf1b1e25cc0c201d4107805743fa01860af215dc08e89932b583b88c9219201dcc47d89d08b711dca5bc46e580191dae6444c898ab82b863b905ba0acd⟩,
⟨388,0x36459d012584401f00f0074035c1700a004c821c0d606903080c0052011,27,0x62988be8fc22c22444c80490b9186430b4659085601983bd83ab8e4e1da83b88c9219201dcc4e84ae196f1003212a8c92992a⟩,
⟨390,0x359014c07403841b40d806482e014009904381ac0aa011,13,0x383036c026c65916441a6a42e47690c871dc464807730019⟩,
⟨468,0x37afb22ce8092c1f00f0074035c1700a004c821c0d606902a80c0052011,19,0x3bd80b98855186406187200e1703083b50c9219201dcc5bc400c976f2f465f68c92992a⟩,
⟨468,0x1bd7d9167404960f807803a01ae0b8050026410e06b02a80c0052011,14,0x23e09df1dec20f006b80d403a83b50c9219201dcc0064bd19814⟩,
⟨2451,0x1b22d36e740496198060826410e048,8,0x201215ac6190c2d2de21780c92992a⟩,
⟨468,0xdebec8b4dc10007803a013206b02b0100052011,35,0xe6416a0027189021580da099330b02d5c236097303a804046b80d3f1b762b34c9219201dcc570cb788dcb16e804745a48ee426dc2dc4772815d00ee006476b97cd⟩,
⟨5723,0x6c8c2500f807800a4022005,4,0x1bc21fc77f0f44⟩,
⟨468,0x37afa6e08003c01d00990358100052011,87,0x51d0b8915b62d14303cab387c12b9e5738c7e98f6065803c802c8f6d312c6248c488856108a03445ad0ef61870125c0ed87571c9c363807596bf27864df070b93811b66264c83d1858260c2d5c6ab0d8f1b2035640ea0dbb3254596cbfe97e12fb45f34bd19789159a3b5045c08de06883b487698ed5190e3b88c9319273248648077313a13226570cb788dcb16e804745a48ee426dc2dc47728885095401dc00c8ed7⟩,
⟨468,0x1a6e08003c01d00990358100052011,41,0xc352172126069a891830205e7c06a0e1710f6120472708451df83d0cc99193903a83b487698ee21dce649cc9219201dcc5bc400c8ed732382ae0ae18b74159a04745a48ee426dc2dc47728885⟩,
⟨6458,0x1b22d3706601e00990358100052010,67,0x409c9d11135252c613cc31985c312a6248c4894211ee83db47280e4f146007f8bcb97a419641068032805905586084be697a3327221584228efa1dec393803e8e17132664a876a08b811bc649cc9219201dcc4e84ae196f11b96007408e8b4926dc057400c929e1b6615ac5ba0b711dca4008219191132263b9076b85e0⟩,
⟨6471,0x1c10a403681b20ba0580280136099048821c0d60680300168092008,15,0x6d016a0d3600e234d49c28fb231223b88c9219201dcc00648010db3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨6472,0x37560c105e81e40e206b,8,0x15ce3ca87818f6d2bac2bd4c171939⟩,
⟨468,0xd3704001e00e804c81ac080029,42,0xca3807d18644decc490b5a3290649470c17cd1c9c21fcc9c8efe1e8864c8c9d056b30b02d5c94f1002086407507730ee22742570cb788dcb16e8006476b9911322604742f00b491dc84db85b88ee5⟩,
⟨468,0x69b82000f007402640d6040,16,0x215061f0c2c0b570fea1fd00ea0ed72b865bc45ba0b491dc84db85b88ee5⟩,
⟨6474,0x6c8b53614806882440d005a02c0124010005,6,0x69f81b400e20b50c920d35⟩,
⟨6475,0x6b204cc24b06882440d604c,7,0x5a3896a8c9419643b54c900ee6⟩,
⟨6476,0x3645a6e133092c38214c0a403f41600a004c824411006b03401840b0049,26,0x32712960cce0e0c1c0994b010065280520d351f643b4864399201dcc4e84c8995c32de2372c77200191dae64a8c319892⟩,
⟨6476,0x1a6e11283c01600a904c81ac0d0040,52,0x3680b5069f8078093203c8219194c28423dd07b68e501c9e28c0c1097da2f9a36ccc9c937c1c2e264c4d095670ad63be877f0ef6214a40202ab8ed41daa649cc9219201dcc5bc46e58b7400323b5cc889913023a17805a48ee426dc2dc47729858⟩,
⟨6476,0x69b82000f005802640d6040,24,0x2d5c4de49bd056b20125250ca618d530b02d5c7710ed72b865bc45ba011d0bc02d24772136e16e23b9475b81d4⟩,
⟨6477,0xdbf6c8c1f00f001800a4048008,3,0x21141568f44⟩,
⟨6478,0x37ae24b07c03c00d606801800a4022005,14,0x23e09df1dec20f006b82ac30285e8c76a192432403b980ae8077⟩,
⟨468,0x34dc10007802640d6040,69,0xe112d0e5a4c88a95821ee63db070b8cb219f0559c7820f03093c128069a847c124c2460c080e3c2f3e393806b8efc1e8664e4ca710901ae036ecc95194d00ee10c80ae929e0fea363c4b9994c1d6e07507690ed31dc43b9c77419331cf23a607429927324864807730b712b865bc46e58b7400323b5cc889913023a2d247720ee5⟩,
⟨6476,0x4960f807802000d606801800a4022005,14,0xc0997a2124c035c77e0f43327265387690ed3324e6490c900ee6⟩,
⟨6479,0x3755ac707c03c00d2029,4,0x10f63bf07a19927⟩,
⟨6480,0x1b220b803681700a004c821c10007103581a4060029,16,0x217234d46190e17124021547270ed21da63b88c9219201dcc6494c950eb7⟩,
⟨390,0xdd5ec882020e807083681b00c9060828013208703c81ac0b4011,10,0x69f81861b046490c900ee626dc64a8bed1939⟩,
⟨388,0x19d012584041f00f0060828013208703580c0052011,39,0x1c1022d0d7003081d5c7200d9e030c42e46168c3210ac3bd8ca818142ffa5dbcc9c994f1d6e6530c928dbb3254653476a0ee21dd06490c900ee62de2372c9b70f7a02ba12a803b8019⟩,
⟨390,0x1babdbeec8b4dc10105802640f206b0348100052011,51,0x277c5250dd016162c6c7ba0b58168c1c1837f81db0eae39006cf0d351fa0061885c9858201230b44c98c3210ac3adc76a8ee23248648077313a13226570cb788dcb16e8006476b811d16923b909b70b711dca3de8255192532545ff4c1a9939⟩,
⟨1796,0x1babd9169b81820a004802000f206b03401840b4031,16,0x12b426847980a301b2c076c6ce192432403b98c898ee400323b5cc109939⟩,
⟨388,0x69b81e00990358100052011,37,0xd5a1b9a2a0069f96002c0236087200704030c6084c9c88451dfa3be877f046c08e025cc0c204aa159a3b50c93992432403b985b88ed71b962dd008e8b491dc83b947bd01d4⟩,
⟨390,0xd3703c013207003581a0080029,60,0x1c804b7453989df1a7e292857e0b0b1ea03dd058d8b4616b03ec48211895309c6100c7b183530426160c2d185930ae6158c9c993a108a3bf477d0efe1dec3b5076a8ee2324e6490c900ee62742570cb788dcb16e804745a4936e1ef407508010ed7253c10c80c2191132263b905b88ee5⟩,
⟨6481,0xd9169b81e009903581a0080029,47,0x3158ca517c9327201f4c081814186434689680d351f6215a0c2b19251c80385cc9d192a1da43b4cc9219201dcc4e84ae196f11b962dd000c811d0bc02d247bd01d420043b5c94f043203086444c898ee416e23b947270186⟩,
⟨390,0x69b81e009903581a0080029,59,0x4c10893864e2460180476e868b2a2e3d484c909a113be34985250b0716163dd0af08b1b16b03ec869a8d1a306a6050ca419391e8864c8c989951030c3b487698ed51dc46490c900ee60be84e84ae196f116e804745a4936e1ef407508010ed7253c10c80c2191132263b905b88ee5⟩,
⟨6481,0x69b81e00990358100062029,50,0x4ad0a631b38559c4ef8b581bf43d3082d9840186415a07e8185b30ae6158c928c2d327464a842b0efe1dec20d076a0ed51dc46490c900ee62b865bc46e58b74023a17805a4936e20043b5c94f043203086444c898ee416e23b9475b8186⟩,
⟨388,0x69b81e009903801ac080029,55,0x2c2c5250b1b1ee8277c5ac0b461e98416cc200c320ad03f40c2c185730ac6494616993a3254215877e8efe1dec3b5076a8ee2324e4e84ae196f116e817805a4936e1ef407508010ed7253c10c80c2191132263b905b88ee5306a64e4ca78186023a6490c900ee6⟩,
⟨388,0x34dc0f004c81ac080029,23,0x3d10ca8087b03086544c0a1939329e0618c9219201dcc3b5cb788b74023a2d24772136e16e23b947bd01d4⟩,
⟨390,0x69b83520f004c81ac0c2040,42,0x4c9068b14941a885858b1b1ee82d605a3189430f861f477113a12de22d249b707f52b862dd077b011d1dfa60d4c9c8e4932263be82ab87f403083b902f01927324864807730ed416e23b947bd01d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨6458,0x34dc0f007402640d6040,31,0x615c7d290a8030c385c8dd0ee23248648077311f627425bc4c88191132262d249b707f516e23b94ae18b7420103b5c77f05570fe8061077205e0⟩,
⟨390,0x34dc0f006c82640d6040,43,0x4c2c8b3107921c826ec4d08f30030c28c06cb0e171b665bc46e58b4926dc3de80ea07f516e23b94ae18b7420103b5c77b011d1dfc6084c9c8efa0aae1fd00c20ee40bc0649cc9219201dcc3b5075b993a⟩,
⟨388,0x1a6e07802640d6040,39,0x28c04d08c541f9430c07e89351030c3adcc9d182132723be877f0ef62010155c3fa87f403083de80ea0ed4324e6490c900ee627422dc476b95c32de2372c5ba011d0bc02d247720ee5⟩,
⟨390,0x65201e40f106d03601740b00548280136099,4,0x29b24d448dd11f6⟩,
⟨468,0x1b22d3703a41b009904401ac092040,61,0xd7c305e3dccc0d9821150021147a186f91a7e019824b8757086431447d88e402c065810b538f7a16d22d1cc2c18560ad03f447698ed5326639e474c0e85324e6490c900ee61b9604742f0136e1d6e01f400c8ed70fe8061876f8b7103082d2477299103222644cb7895c31dc84e845ba0ee2⟩,
⟨6458,0x3645a6e112026412006b0340124080029,48,0x1af860bc7b9981b30422a004228f430df234fc03304970eae314472016032c083de85b48b471da63b54c998e791d303a14c93992432403b989d095c32de2372c08e936e1dbe06105ba0b711dca01f400c8ed708646444c898ee4⟩,
⟨468,0xd9169b81d20d804c81ac092040,55,0x81016882d218ac64e4be117c8004e00f80da0d901aac5ac804c930609dc193883d056a30b064e8219100203a801f474c192432403b9800e811d0bc04db86dd8dcb02ba1fd00c30edf16e206105a48ee532206444c8996f12b863b909d08b741dc4006476b8eb7⟩,
⟨468,0x6c8b4dc0e906c02640d6040,15,0x5984c2d8c32132607507730ee216e82dc47728ee41dae0610c92992a⟩,
⟨6480,0x101078838018206b03081600a004f02680e006e020,17,0xf66198e341837e86ff13ca64cc73c8e981d0a649cc9219201dcc3de8b021603⟩,
⟨6481,0x1b22ce8092c46010107c03c41d00e006c03241820a004c821c0d6029,33,0xcc71b9a3db47888d9e32a020f04ef8f52196433e0b4707572c8a591c69a907621723b5076a8ee232683b9cb788dcb26dc64a87bd16031c806490c900ee6⟩,
⟨6458,0x1b22d3708901320900358124080029,36,0x9345ff47b68f7432723c4442b193a08643b50c9a0ee73222644c08e8f7a2c08580c5a393a12b865bc46288e4016d23b7c9b70b711dca0610c9219201dcc372c7720b74⟩,
⟨468,0x6c8b4dc19906c02640d6040,70,0x6ee8d1824244c10354922d27441a2c4f2883c23ba500c67c156713be2d6096c8d351f7a41087d890023274314461919511c803de85b48b47312a6138c31984031ec6170c2d985830b46164c2b9856324e6490c900ee623ec3b5c6e5811d26dc6494c9507f4030c3b7c5b8818416923b94c88191132265bc4ae18ee427422dd077101d4⟩,
⟨468,0x3645a6e06c02640d6040,57,0x20405a20b4842b0c561e8664e4be117c8004e00f80da0d901aac5ac804c8432260c13b83271002060c41e82b509930ad607500ae87f4030c3a6077119273248648077313a12b86007400c8ed732206444c89811d0bc02d249b70edf03082dc47728dbb1b965bc47720b74⟩,
⟨2451,0x7903081600aa0490148074018005,8,0x9aa00906b286690368057403e80ff⟩,
⟨6481,0x6802c01400920440148074022005,5,0x17c805a800f80ae807d⟩,
⟨6482,0x37adba9ce804441e20e006a83341820b805001e40c205802b81400800370100074022005,16,0x2be62d787b60a3c06c00344bfd181d2f085db0bb5976a2b862dd007f8099⟩,
⟨6482,0xdeb6c8b4dc0d5066826412007903581a00ae04e02000dc03a008,48,0x2be62d787298360147828b0bc2181d2ec85d940f5025132a42378c998e791d303a14c9395c3003a04745a4936e16e23b940c20db3270e1d5c24b8e173248648061681d42de23b9807f865b16e80264219191132263b9000c8ed7⟩,
⟨6481,0x6c8b4dc09904802380f206b027010005201d,58,0xa068e51204a57ccc34190131222d545ae8f7a03066548a01956713be325065901b332a2355869f899310ac3b54c998e791d303a145a48edf03082dc47728dbb1b9636cc03e84971c2e649061681d42de233ec67c192a32403b9804c84323222644c00c8ed70d16196c5ba0ee4⟩,
⟨6481,0x3645a6e04e026412008e0358138080029,47,0x3558af981b401d62d78b0180272fb4076c0ed19391e22654404c80ff0c9c3b507690c8732683b9cae1811d16924db85b88ee5030864a86dd8dcb1c2e6490c90015d00fa006476b8c2d03a85bc45ba0ee608646444c898ee4⟩,
⟨6482,0x6eaf645a6e06782741320900358100018008,55,0x54d4c739712312c6250b458b5f16b23db46ee8f7a0dfc1bf037f967a07bc03ac12897fd2fb45dbcc9c8ed2190e3b882fa15c300323b5c5a4936e1dbe0610c950db3270e1d5c24b84323222644c70b9924324030b40ea16f11dcc4f805b88ee50c7019cc7720b74⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨6483,0x6f5f645a6e04e826412006b027010005200c,80,0x2e525248a3511e1288e62445300b5912b42d547bd156713be355837f967a192806d01ef00eb01d80b5012883242ffa5f68be6976f06883b4876a8c871dc417d08fb13a12b862d249b70edf030836ec6e58db326f84e1c4428757092e10c8c8899131c2e6354c9d0cfb27c02dc477286380ce6211442b0f4332a433e0c95007d00323b5c08e99273248648061681d42de23b905ba0ee6⟩,
⟨6484,0x3755ac708003f41e20d006683041740b8058028013a040,9,0x17162a6a2d7cb4593e831ce62505ac93e0⟩,
⟨6485,0x37adb2207e03e01c007903581a00c205a02c0140092038010007c010005,18,0xbfd86ff303e1aac5478d3f1e5401987b60e53326639e474c0e85324e6490c900ee6⟩,
⟨6486,0x3755ac708003f41e20cf06683041740b8058028013a040,2,0xcaa167a⟩,
⟨6487,0xd6403300d606802c0124022005,9,0x17c92fac03b00758cb21da4321cc900ee6⟩,
⟨6482,0x3645a6e04e826412006b027010005200c,43,0x6550b3d160332ae6554ca98856108a3d0cca919272b86372c08e8b4926dc3b7c0c20b711dca36cc9c3807d00323b5c3ab849708646444c898e17324830b40ea16f119f064a8c900ee60c7019cc7720b74⟩,
⟨6483,0x3645a6e080034019a0b704e826412808c0358140080008,41,0x661aac4fa0b5e92121d6e618c8f0989231222d545ac8ee2326639e474c0e8523ec4e84ae180191dae2d249b70edf030836ec6e58db31c2e6490c900c2d03a85bc47720b741dcc4f805b88ee5⟩,
⟨6483,0x1b22d3702641200890358138080029,56,0x1e223dd00c186af0d601bfc4f296041ef4654c41e156713be59e864a0cb201360ebcca906380ce665448cc10011da83b54c9a0ee7324e2dc4772811d030836cc9c3888500fa006476b8757092e10c8c8899131c2e649061681d42de23b905ba0cfb19f064a8c900ee6⟩,
⟨6458,0x1b22d3702741320900358138080029,23,0x325004d956732a43f1876a8b711dca006476b84323222644cc2c193a185a0750b788ee416e83b9867d9953⟩,
⟨6458,0xd9169b81320900358138080029,14,0x345902e0cb66544327193a19f064807730b741dae644c772192a⟩,
⟨2451,0x1f006b03081600aa0490148074018005,11,0x64e47888027132606d076a19341dce057403e80ff⟩,
⟨6481,0x37579a2078835419a0c105d02e014009c0480184080005,5,0xb5e2be6580c0ed81da⟩,
⟨6482,0x4001fa0f106a83341820bc05d02e0140040,2,0xaf98b5e⟩,
⟨6482,0x1fa0f106a83341820bc05d02e0140040,2,0xb019952⟩,
⟨6483,0x3645a6e133033413809904801ac080029,50,0xca90f6c03b20d80bc217c82f9a01a442b0f4332a23b54c998e791d303a14c9395c316924db85b88ee5030801f43ab849701fe34fc6ab0993013210c8c88864e322630b470b8db303a8047400c8ed71b76372cb788ee416e86490c900ee6⟩,
⟨6484,0xd6403300d60490120050022005,8,0x2fac02ac0758cb21da4321cc900ee6⟩,
⟨6483,0xd9169b813809904801ac080029,54,0xbed97c718700cb068b8856321a3d0cca9995132a82fe86ab0d3f1326026407f864e159a22e046f03441da6321cc9395c3023a2d249b70b711dca0610c950dbb1b9636cc442815d00323b5c24b84323222644c70b9924324030b40ea16f11dc82dd0773193a⟩,
⟨6485,0x6c8429e0f802c0140092029010004401c005,11,0x29042b02511e865db8be499392fc05f74bf0807d⟩,
⟨6486,0x1b22d37033c19a09d04c81ac0d0055028010001a008,29,0x19563272580cbe68066014864cc73c8e981d0a570c00c8ed716924db876f818416e23b946d98e173248648061681d42de23b905ba0ee6⟩,
⟨6486,0x3645a6e066826412006b02000a402800d,68,0x2a7032905af968b1bba3de87b686fc0d1a1368bfe99391e22215875b9956075e3b50c9a0ee72b862d249b70edf16e23b949be138700fa359c0da0d3f17f40f146e5967a0308337c68b83cc32aa1d5c6d9811d00323b5cc9386a907a618e033999531da6125c21919113226385cc921920185a0750b788ee416e83b98643993a⟩,
⟨6486,0x1b22d3703341320900358100052014,39,0x5dac011825132ac057403e81b41a7e2fe81e299550eae36cc08e9927092e3b4c3548e17190e0f4c31c067332a610c8c88991332746490c900dcb00323b5c61681d42de23b905ba0ee6⟩,
⟨6458,0x6c8b4dc09904801ac080029,37,0x195632a8040469f8bfa078a655435483d30c7019ccca9993a092e1d5c2190ed3190e649c6e5991132260474c950db31c2e6490c900c2d03a85bc47720b741dcc057400c8ed7⟩,
⟨6483,0x3645ac70cc03641a00cd06082c014009d04d8264122087,7,0x4f0c9a19033228a4c109b71002⟩,
⟨2451,0xd9169b819a0990358140080029,54,0x1ce06fd13ca20f04c9866913243de86ab0b5816b44c189871145211c4e88327195330b06170c26984b1f723ec896b99270be84e84c8995c3003204745a4936e1dbe06105b88ee51b76372c6d98e17185a4e1c0ea192432403b98b788ee416e84008c9d0ed7⟩,
⟨6485,0x6b030814009a0440120074010005,8,0x2fb200981c080a00cce03fc7690c87⟩,
⟨6486,0xd3705340e006b0248100052010,19,0x10680b98f432f525e7cc9c97d92fac5f6845c08de324e6490c900ee616e8006476b811d⟩,
⟨2451,0x6c8b4dc0990358140080029,46,0x8161124228a6138c2c186530c848506ee83af03920e0c982064e32aa06cc65909931da4321cc898b4926dc3b7c5b88ee53254385cc92192002ba01f400c90021dae6558255193a185a0750b788ee416e83b987860184⟩,
⟨2451,0x3645a6e04c81ac080029,42,0x5ac1403261c4e887df995330b06170ab3984d309632507dc8cfb19643ec861e0c3a1a6a264c801193a1daa4e8476b95c316924db876f818416e23b94c950e173248648061681d42de23b905ba0ee6⟩,
⟨6458,0x65d81e40f106d02e81700b0054828013609904381840a2049,9,0x106729b261f08208faf0864125c69a9008⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6483,0xf2078836819a0ba05c02c01520a004d8264122087,7,0x61f083394d91f5e410496b9008⟩,
⟨6486,0x22507903c41700b00548280132087,6,0xb8794d529ae42a0c3e1858⟩,
⟨102,0xd9103f81f80f807883a415208003581840b40580280124010005,19,0x35f469f8f0f32500198a6e8eb71da83b4c76a8ee2326639e474c0e85324e6490c900ee6⟩,
⟨6488,0x1babd9103f81f808003c81ac0c205a,10,0x6b08d3f1eda37346be8ed31daa6490c900ee6⟩,
⟨6489,0x1ba9ce8092c1fc0fc07002000c205d02c01540a0020,8,0xdfe5ff43578f6c1ecc18e06b08669⟩,
⟨6490,0x6ea73a024b07f03f01c008003c81840b00550280124040005,7,0x5fe437e84d432b235940da0101⟩,
⟨6488,0x3645a6e12584041e20e806c83341820a905002640f206b,56,0xd16423835591450dfe44744f290e513d25c584d091d6118a5afcb1113061aac34fccad195811bc64cc73c8e981d0a649c8fb001915702b346dd8dcb1b664e1c804193a185a6444c898f7a2c08580c3ab99531dbe4db8ae18ed727423b8870b96f11dc86490c900ee6⟩,
⟨102,0x1b22d37092c2020f8078836419a0c1054828013206b,41,0xd3f32b21be46e68f1132b0019803c07570864654c76a19341dce64cc73c8e981d0a372c00c8db3270e64e86168e17324864807730edf26dc6444c8996f12b863b9076b93a11dc43de8b021603⟩,
⟨6480,0x69b849610107c03c41c00cc06082a414009904a01ac0c205802b814009a020,25,0xcfb32a027a47a909a12ace2314a6e8f4332501be446f0ed5324e6490c900ee61dae2ae0ae18ee4159a3b7cb021603⟩,
⟨6480,0x1b22d37092c2020f807883801980c1054828013206b03081600a8050,32,0x118a559cb538fbd1f5e1d5cca813061aac34fc46f192427422ae0ae18acd1b76372cb788ee420106134c7c19561dbe4db876b8ee2196464a8c900ee6⟩,
⟨102,0x1b22d3702640d6040,46,0x26a0d652fac3d0c0e48dcd19820404ca801b319640198b018f7a168e6558c9d07f413264e1c6168e171b660750c950ee2324e6490c900ee62742570cb7880191dae6444c89811d16923b909b70edf03082dd05b88ee5⟩,
⟨468,0x6eac2020f106081ac0c2055,5,0xd611eda3734b018f7a⟩,
⟨2451,0x2f807d03c81ac0c2055,5,0xdce1c9e35847690ed5⟩,
⟨6458,0x33a024b11808742f016008003c41900b004001e40d606102c0154098029,23,0x18e0354866919f21bfc37e967a1a6a1d5c8f091af196630c842b0eb714e63b9877111f62742570c7310845⟩,
⟨6480,0x1bd7cd106703300c1050026412c06102e8154048005,12,0x4e0c181d7914524284c103270bef0cd237749b70101⟩,
⟨6483,0x34dc10007f83f419a09d04c82580d6040,26,0x59c8edd2002402c91e114524244fa09820ed730b02d5cae196f130c662485ad15d616923b909b70edf03082dd05b88ee5⟩,
⟨6458,0x69b81b209903581840aa040,72,0x93e094467c8757086440b881383f324a650189d11953196630c80da008001461360ca80f741ca064e8c31985c30d06258c49189116b457587b6899302ba4de884807f42d5c6558c2c0b5703a8072c6b281011ace3b9877113a12b865bc400c8ed73222644c5a48ee426dc3b7c0c20b7416e23b947a2011d2ede5ff4c10982e327264c80330db3⟩,
⟨1102,0x34dc13008704001bc0c604c82580d606102c012408001d,60,0x1604501858d86ff201461a01f48206312207a81f98b5a065809442270099092e11943e0841a00b205cc42b007d108a1fd0cab0b57159a22e046f03441dc4570cb78801d00323b5c5a4936e1e183b7c0c20b711dca3d1008e976f2f125e8cbe697fd327264c80330e620d16196c5ba0ee4⟩,
⟨1102,0x1a6e09804381bc0c604c82580d606102c012408001d,11,0x19c07b68dcd2c063de82270b711dca0610c990066⟩,
⟨6480,0x34dc24b0a4051822009904481e40d606102c015809201f,24,0x7a60810128832c0148215824b87f40eae10c88041002060c2b3445c08de06883a60c8899131dc8007400c8ed7⟩,
⟨1102,0x69b81b20d704c81ac0c2040,52,0x16361a885ac0b46312a6160c2d114532a04f80982064e0c701138be117642f4830c869d0d392d9858dc9bd10901b203b5077313a11dae644cae196f116924db876f818416e23b947a2011d2ede5f34c9c993200cc36ccc9299493274372c7720b74⟩,
⟨6480,0x69b8332099035818408001c,26,0x58d86a216b02d18c4a985830b44e84ae196f116924db876f818432643d10033011d0c702dd09f0064e32263b905b88ee5⟩,
⟨6483,0xd37033413a09904b01ac0c205e02c0140080020,15,0x654c7ba0f6d1ca03de837f06ff1e880474bfe9939326401987310b74⟩,
⟨6483,0x1a6e06c826412c06b030812408001c,45,0x3de32a60944052085601d6125c3fa0757086440208010306228a6540982064e0c703b4864399201dcc17d000c8ed73222644c5a4936e16e23b947a2011d2ede5f34bed1939326401986d999493274372c7720b74⟩,
⟨6481,0x1a6e06c827013206b0308124080011,33,0xb572d5c580cca881da01d612a87690c871dc4648077319132b865bc400c8ed716924db876f818416e23b94bed193932640198ca4993a1b963b905ba044e⟩,
⟨6488,0x33a024b07903c41ac0cd05c02c014009904b024411c087,10,0x8a2930630b05ac4c268fbb226a4b5cb789002⟩,
⟨6481,0xd3703641320960358184092040,38,0x5eb8c3a0cce06cc6591958204e10c8ca8868b0cb619ccca98ed2190e3b88c900ee600323b5cc88991316924db876f818416e23b94bed193932640198ca4993a1b963b905ba044e⟩,
⟨1102,0x69b81b20d404c81ac0c2040,29,0xd7d2c083de85a38d462d5c3b4c76a8ee23248648077313a12b8636f0b788dcb1dc83b7c0c20b7416e23b94c990f4400cc0474c9d044e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1102,0x34dc0d904c81ac0c2040,66,0x76e8b392478291065912142b9c0194c31945910ac01f4c4912e90fe82d785ac955532ac4f805ab864e147a18044d0868b211e4238849902c32a230c8b5f96bd26f24c182271925329264e86d98ee232403b982fa13a13226570cb788dcb00323b5c5a48ee426dc3b7c0c20b7416e23b947a2011d2f9a64e4c990066⟩,
⟨2873,0x44219e07f83c81a80c1050027c12c08e,2,0x9299406⟩,
⟨1102,0x34dc19804c81ac0c2040,47,0x5a209e815d32b9e3d4059c98c331ec61a0c49189116bc2d6434596030cb60768983130e262419388009002200e41e82b5056b1daa3b88c8995c32de2006476b85e016923b909b70edf03082dc4772993200cc39885ba044e⟩,
⟨1102,0x1a6e04c81ac0c2040,20,0xce03db46e696031ef42d1cca81858089c4e84ae196f11dc83b7c0c20b7416e23b94c990066⟩,
⟨6458,0x1a6e11202640d6040,56,0x1920277c67d8cc214941aa869b0b0b160e2bf058d863816b0181c57a8ae71e543db47ba0dcd2b66580cb020f7a16d22d1cc7c18931da63b54771192432403b982fa13a12b865bc46e58b491dc84db876f818416e82dc477299311e880474c171835327264c8033044e⟩,
⟨6480,0x1babd3706602020f10608280132079035818005201b,29,0xc32213021584d08a8f147a36cc2b5064e0c0e2b9c79519251eda39046e696032bfc3de87730ed732263b902f0136e304260b8c9c8845⟩,
⟨6481,0x1a6e133092c2900e006401ac0d006002c0124022008,13,0x1b41a6c0b5007904991daa6490c900ee61b963b9000c8ed7⟩,
⟨6471,0x1a6e04e82640d6040,66,0xca90d561eda35947950a8e0f806544075843200b2651c42b007d186436d49bd9385324a6248c488e181b662d642b513e01da4321cc9219201dcc4e84ae196f11b960064c8899130bc05e8cbe697da304264e442299500fe8655876f936e1dae3b88c2c193a089c3d1008e993200cc06105a48ee416e23b942fa0b74⟩,
⟨6481,0xd3703801aa0c804c81ac0b0040,59,0x3db4af98f2a32022a385aa87c02ace65442191002228a4c18b7899112f9a6084ca818580be84238345865b00b221584228f44023a5e8c659004f02ba64e4c99006600fa30c8c9280190fe86558c9d0edf16e806109b70b7116923b9476b8ee20c9c651cc898ee41c821138c900ee6⟩,
⟨6481,0x69b81c00c804c81ac0b0040,43,0xe7801384d8036835946ab195100fa30c8c9219201dcc17d07a2011d327264c8033015d0fe86558c9d0edf03084db85b88b491dca3b8807f864e328e644c00c8ed71b6a5bc46e58ee416e86494720844e⟩,
⟨6483,0x34dc0e006c82640d6040,10,0xb57137926f465446d98ee22de23b905ba193a⟩,
⟨6481,0x1a6e07002640d6040,24,0x189c654461910090ad6654cc928e41324864807730b711dca3b5c6e58ee416e817807a20066023a1138c2c193a⟩,
⟨102,0xd3702640d6040,53,0x16a32ace3d40719902616726344c7b1868312a6248c488b5920024c382b5907a281e4e0cb57131432a24238345865b0c9c651cca807f432ac6160c9d044e1e8864c80330edf03084db85a485e01daa3b882fa0b711dca3b5cc8995c32de23b905ba011d⟩,
⟨388,0x4cc24b0fd07d82000fe07c03dc1e20e106f03681b00ba05b02c014007a,10,0xc7398d02a7238ccb9597292d4655947a80e62⟩,
⟨1102,0x2000ff07083041600a004f825811c040,5,0x189516ba61b0a031255⟩,
⟨6458,0x4001c20de06082dc1600a004f823810e040,5,0x189516ba61b0a019026⟩,
⟨6342,0x34dc2660fb03dc1e20e106f03601a809f04e02240d6040,33,0x16f827a25a8ca9f95311c6638d4c7398c631a263e4c7d172b2e520610ab2993a089c57f876f8ed52b865bc408e8e6228663b905b88ee516e8401c8008ed7⟩,
⟨6471,0x266125878031010007083781b00a8050026011207a,9,0x118d2c8c4b60b470f522cf838cc71a8e62⟩,
⟨6480,0x26612586201f40e106882a0130089,3,0x4634b2592dd⟩,
⟨6481,0x99849621d07703781b40d0066031811c07a,6,0xb4712601ea459acc5398b2⟩,
⟨6483,0xc8034019a0b0056828012208e,2,0x918120d⟩,
⟨6488,0x34dc2660fb072031010007b83c01c20d806b82c0112079035810005201d,65,0xb0b1e083bf0c180f73327200880138bf72c1202648c6843232a66544ca80f502e565ca4ab2993a089c64cc73c8e981d0a6490c900ee62b865bc4c88811d01fc15dcc898306200e4034800815d00323cc0c2818f6319a2c6c76e9400201461b4c691947110a019876a8ed72866503c5b88ee50d16196c7720b74⟩,
⟨6480,0x1a6e13308942000e106c0350112079035810005201d,55,0x5bd4b4396ba32a25cacb8e92ec32a05554ab2954029fc51747a8102616726560a800edd28004028c7e98f630da6338c6698d2328e3b54ae1811d28662dc477290013076628c44292ff00cc63189951007201a3b5ca0796ae2de23b88345865b16e83b9033998ec⟩,
⟨6481,0x1baa07e03e01e008003c81d80d605a02b00e005201d,22,0x3320aea30523db0c0e182114e834fcca799321da43b5477119341dce64cc73c8e981d0a6490c900ee6⟩,
⟨6481,0x7e03e01e008003c81d80d605a02b00e005201d,7,0x2b9c3320f2a305c3db4c9c9951⟩,
⟨6342,0xd37099844a0e106c0350112079035810005201d,29,0x19512c003de8ca818c616e23b946e5811d0b6415dc033191331d836403398f302654503c345865b200e403476b96ae2de23b905ba0ee2⟩,
⟨6480,0x1a6e07883841bc0b704f82380d6040,9,0x193a2bfc3b7c76b94331dc82dc47728b74⟩,
⟨6342,0x69b844a0e106c0350112079035810005201d,48,0x1c3a4f4471a8f7a32a26540a1398cd312a630cc2e986d30d061b0c349403204c55a4ab398c61e604ca8a07868b0cb619cc9d095c31b960474731143316e23b942d9057700cc644c803900d20023b5c6c816ae2de23b905ba0ee2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨642,0x67404960fc07802600f20700358158028008,14,0x2e382821a7e3be877f0ed4324e6490c900ee61b9616c82bb9913⟩,
⟨6480,0x19d012588941f80f007083601ae0c604c025810207903580a4028008,24,0xb903cc069f993230424ca87b68f6c2da03c0c783087b050464cc73c8e981d0a6490c900ee61b9615dcc898d90⟩,
⟨6488,0x6eab4dc0f003e01e40d605602000a4038008,35,0x1ed02e4005909861324c0f97a00c765de8bbc97770096171c6b28d3f329e64c856688b8324864807730dcb023a03f82d9057700cc644c0ae80191dae18e07720b74⟩,
⟨6480,0x1a6e11283c01c20d806b8224102079035810005201c,37,0x42f2cb630c869f99250b84171c2e7826f2f465df0c9c99581ee46540c9219201dcc47d89d08dcb3222047407f00190b6415dc0331913060c401c8068ed71b2018e07720b74⟩,
⟨6488,0x37af97612583e011208103c81ac0b4056014807c032005,27,0x2bc0fe042f2f3001646190d3a324a36b82e105c70b9e09bcbd1977c1da8237874c192432403b988fb13a1003a03f82d90306⟩,
⟨6489,0x34dc22510486002fc0fd07883841b00d704482040f2074035810004801c,46,0xc2156731ec2d54c6698d21c6a4ca86f28b040d3c3dd45240b1f099218ec9f88f72159a22e07698ed52b865bc408e80fe00323988a1985b20aee0198803900d1dae63b031c064e32263b907bd0f0c1dbe2dd05b88ee5⟩,
⟨6471,0xd3708941c20d806b8224102079035810005201c,72,0x2c4c54e0c7396082c946340619194710ac3adcb8795670b905b50ac10f3026545b407b98f491ed86564c1c181f305e5de8bbb97760096171c6b299251a7e64a8c99193932b03b7cca80f7a1daa3b88c998e791d303a14c9219201dcc372cc88811d28662dc477285b20aee0198c898306200e4034c1d98a31b2022140ae80191dae18e07720b74⟩,
⟨6480,0x197612588941c20d806b831812c08904001e40d6055014807c032005,37,0x3c807a633e021796931bca080c619132a324a2158798192a151e2a48c99181f2f825f6cc9c977a2eec5df002585c71aca3a607698c8732403b988fb13a1003a16c81830d90⟩,
⟨6342,0x34dc22507083601a808903c81ac080029,60,0x1ee82c0c4cb05202bfc3b7c4d082662cb602bc220842f18641708137826a30605e74bbb1932324a34e869c8d3f32926540ca393e00c9c18e0c630ed43248648077305f423ec4e845b88ee51b96644408e80fe003216c82bb806632260c18803900b201a3b5c6c816ae2de23b905ba0ee2⟩,
⟨6471,0x34db9d0125846019009803c8080022005,6,0x9380e61b9616c82bb9913⟩,
⟨6342,0x1a6e11283841b00d404481e40d6040,64,0x31a438c88e0967e2bfc3ad875b8ddd328a134cc9281b401d664a86b28c3532645f5469c99390b9c5ddcbbb177c328e10c83b2100320181fd43fa18c61b205ab876a0e981da4321c7710ee73248648077311f62742570cb788dcb3222007408e80fe0aee0198c8980191dae3988a198ee416e23b945ba0306⟩,
⟨6471,0x69b844811907083200f206b02b0154080008,36,0x16b652e0aff07f50fe83ad842b1945036830d474c0ee73248648077315c32de2007400c8ed7023a50cc5b88ee516e8624cc92992a326464e4bbe05c70aee0198c898ee4⟩,
⟨6462,0x1ac8d3708901e20e106c035c19206b02a8100052011,28,0x274464f8a0789a11c662d4cb2515fe1dbe648077313a12b865bc400c8ed70aee0198c898e6228663b905b88ee516e86178c4998cf⟩,
⟨6471,0x1a6e08c83841b00d404481e40d6040,34,0x6f194f1df864f83fa100c085e651c6c80d562d6436ecc9519322f4064e4bbc977c3248648077311f627425bc46e58b7400323b5cc8899131dc8047418318c6⟩,
⟨6480,0x1a6e07083601a80c904481e40d6040,49,0x19d281e26847198b532c9457f876f965b2f3a34e469f8d460b8e1fd053f00e6201840102178ed43248648077311f62742570c00c8ed7322236f0b788dcb023a3988a198b711dca2dd02d9057700cc644c772185e3126633cc631947⟩,
⟨6488,0xd3706782300e106402240f206b02b0150080029,44,0x107e3c107ba041a03ea09ec0730268009605cc2e10c322ee25e90bce981b3264649469d0d391a7e652476a08b811bc6490c900ee61b96007407f001928662dc47728b740b6415dc03319131dc80c188008ed7⟩,
⟨635,0x34dc0e106c035c1a808903c81ac080029,52,0x2c004f447188e3332a64aec96e8edd2ace500082a100a281e19cc7a807640d1618e013d81180096171ccac0d901daa47d89d095c32de203f800c8e6228662dc47728b740b6415dc03319131dc80c188008ed7309a61a8c6218cf31f06318ca39950⟩,
⟨635,0x1a6e07083601a80a804481e40d6040,48,0x132e26484d08d82026e1a2ccac004b259064fc2e1118d327230c8c1e1932324a5ac4b5796b22d6c09ec0ae87f41dc46490c900ee616e23b9400c8dbc2de2372c5ba05b20aee0198c898ee4060c401c8058ed730d46318ca39950⟩,
⟨635,0xd3703841b00d404481e40d6040,18,0x9380570ec8400c13d9950328e3b986e58b7400323b5c2d9057700cc644c7720306⟩,
⟨2450,0xd3703841b00c804481e40d6040,61,0xe1c30ba652c659052930da61a4027876632b005743fa100314761d900fa863801cc0a00134004b0b8430c877113a12b865bc400e80fe00323b5c731143316e23b942d9057732260c18c9299492eec5e74bd20d392ee234e876a1939326434fc6b3992432403b986e58ee4163c09ec0330b74⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨635,0x69b81c20d804481e40d6040,46,0x25416082c943a40aff00b42cb605743fa100c085e2648c9c979d326434e469f9949163c359c13d900d1da83a60774192432403b988fb13a12b865bc46e580191dae644408e857700cc644c73114331dc82dc47728b74⟩,
⟨2450,0x3647a6e09404602000e106c03401920880358100052011,40,0x314645f8c678bf71c66009c9d99944033a26845ae8b55312c3fdc7480edf2cb612a874c0ee21dd04e84b78811d01fc3988a198b711dca2dd00ae807a0aee0198c898ee400323b5cc9c9932⟩,
⟨2846,0x69b84960f106c03401920c1050024411006b,7,0x3eec83b0edf1dc43b5cb788ee4⟩,
⟨2191,0x1b23d3704a023010007083601a00c905401e40d6040,46,0x7d593442da0503cc2591131c66223c6ff16b125802c847da0fb21f760204ca4087f1dfc2c782190992117023781a20ee227425bc400c8ed732222ae0ae18acd0aee0198c898e6228663b905b88ee516e809ec3fa1932⟩,
⟨2450,0x1b23cbb04a01f00e10688324052005,4,0x864596c968164a⟩,
⟨4800,0x34dc0e106c032415007903581580a8040,36,0x3fc0164522087f2c005804aff088f132464c8bcc179d2eec34fc69d0d391da86490c900ee616e23b946e58b743222007408e85b200f41fd02bb806632263b9000c8ed7⟩,
⟨3458,0x69b81c20a803c81ac0ae040,33,0x12e13425df05a98d823272624cc2f19322d5c5ac82e50d8f1b123640771192432403b98ae196f100323b5ca198b711dca2dd02d9057700cc644c77207f4⟩,
⟨2191,0x3647a6e08003841b00c905401e40d6040,13,0x88f13245e8cbbe19393264006476b991132263b9008e87f4⟩,
⟨5814,0x674049611808003841b00d706483041300880438160070008,19,0x4b207da18d21c664b40a0787640d160a0002593a12b865bc407f0577322600647311433⟩,
⟨6342,0x1a6e12584641f00c105881ac052019,14,0xca780871dbe25cc1a2192432403b9800c8ed732725df0bd01779⟩,
⟨6471,0xdeb65d82f012808003e01e00e106d03601ae0d005d02c014009b044021c0f206b0300154052019,23,0x38ccb680fb41ee610c87978a8f01bc1720ca78efc326639e474c0e853248648077300190b6435942e39939⟩,
⟨6462,0x34dc10007083601a00c905401e40d6040,48,0x327c628c2191181163c5994ca399272742570cc888e62286664a888997a02ef2607cbbd192832725df0c6316b62d64223cb788d673248648077305c72580360803d001904f616c876b87f40aee0198c898ee4023a2dc47728b74⟩,
⟨2191,0x1a6e08003841b00c905401e40d6040,37,0xde0864653c77e12d02c9464f8bd019392ef25df0b5b16b2111e6490c900ee616e23b94b788b74322204742d9027b00f41fd000c8ed71ace171c9600d820aee0198c898ee4⟩,
⟨2191,0xd3703841b00c905401e40d6040,43,0x18e0ca8804b14905de87b981e2303e6084547887b05045800b0095fe1ef4223c2e38d652580360803d015d0fe82378c998e791d303a145b88ee51b962dd000e811d01fc006476b85b20aee0198c898ee4⟩,
⟨4800,0xce8092c1e40e106c03241600a90500244110087,6,0xa630fbb20204b408fb13a1⟩,
⟨5814,0xdeb69b84960fe07e03c01c20d806482c015209804001e40d6011,40,0x2c8843bc65909a11d6e330851d0a8f1b9c607cc14977a2eee03982e381d01b7664a879519321ed864e47690ed51dc464cc73c8e981d0a6490c900ee62de2372c00c8ed70b6415dcc898ee4⟩,
⟨5814,0xd3704041c20d806481e40d6040,68,0x160e148058d863816b0181c5738f2a329037347b68f74326434fc2e3826601cc0a08c1a982e2ef80154b5b16012bfc3de87698ed5326639e474c0e85324e6490c900ee60be8372c08e80fe003216c8a4e11ca23ec4e84a5c076405bc10c896007f5110a570c447827b28662dc47728ed716e83b88c88857700cc644c7720344⟩,
⟨2191,0x69b81c20d806481e40d6040,22,0xb8790f323a261f05ad96b623941fd4a5c0885111e3b888fb13a11dae570cb7894331dc82dc47728b74⟩,
⟨5814,0xd37092c3500c105e82a411006b,11,0x438c76e91662a00519076b94b80fea2214ae18ee4⟩,
⟨6462,0x92c44a22110e87802000e907083601780ba05c02c01520a7050026010e06b,18,0x98192361e9a4ba490d97202e3c5554ab3970f28a2471c87210e51daa3b888fb13a1⟩,
⟨6471,0x10e83b81820b0057829813e087,3,0x49688169400⟩,
⟨6480,0x67404fc26612588c033819a08003841b00bc050027412806b,10,0x66a8e1c19283d4876a8ee22742570cb788e62⟩,
⟨6480,0x1a6e12588c03c019c0cd06402000e106c03201780b6058028013c09804a02200d6024,32,0x326464a8c9c80342ef80f4c16f019d08641d9070d8fba2d1c33ecca809a12ace0d10773191101fc15dcc8980191dae398834593a22742570cb788ee4⟩,
⟨2865,0xd3704001c20d805481e40d6040,47,0x4968818951732a0651cb948b312e243b74a2e145a0f244c2ca309166327c6344c278fa530c66170c4b1895312462445ad16b630f862205ab8ee223ec4e8476b96f100cc50cc13d888f29701fd44428b711dca570c7720b74⟩,
⟨6462,0x8741ec0ee06082e016e0b205802bc14c087,4,0x24b440c4a8b9886⟩,
⟨6480,0x69b41f00c803c81680b2019,6,0x61919250b84173cc921920⟩,
⟨6481,0x6eaf4dc24b08083841820a904c01e40d6058,37,0x168e1ea44158828064e1d6e10c83320af5151e43900730ae71e5426844ef982e30425df07b68a3b32723b5400c8ed7322250cc2d90577322652e03fa88852b863b907bd1600⟩,
⟨1037,0x69b81c20d805481e40d6040,47,0x103448400e62f4e6044ca2981e0368356454001d018e201ec6dd8efc186a64c8ca896002c0257f87bd0b31110a22e046f0e981dce6490c900b711dca5bc400e80191dae16c8ca8088f0aee0198c89811d1b963b905ba0ee6⟩,
⟨2865,0xdd567404960fe07e032013008003c81ac0d005802b0090010005,20,0x74e0088ca2981c03682a0069f8c3532643a60773992432403b986e5801d01fc16c82bb9913⟩,
⟨642,0x19d012584041c20c806082600f206b02c0158052005,18,0x5478f2a30423db4c9c8b3110f60a08b0016012bfc3de807f05b202ba01e82bb9913⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2865,0x2f807d03c81ac0b803c,4,0x15c63ca87690ed5⟩,
⟨6488,0x6eaf4dd9d008003841820a804f825811c07903a01a00b004000c8040014005,12,0x1ee811387978081151e2a38a198b740b645e8cc109939⟩,
⟨6489,0x69b849610007083601900c104882200f206b034815805201e,20,0x1f684b7076f99461dfc3500c951925186421ec42b0ee627423b5cae196f11b963988a198ee4⟩,
⟨129,0x6eaf4dc0e106c01e40d6040,60,0x107e3c100ff041a18645e6cbd319251a7a34ecca48f741aca1138cac0081010e0164cac90270d161d9029c804b01cc046004218212f465df0c9c8ed4117023781a211f627420074a1985b204f601e81410d820fe81034ca80577322604746e58ee6111e019800c8ed71dc82dc47728b74⟩,
⟨129,0x34dc0e106c01e40d6040,44,0xc0612d031c0021004c012c1d38118328a06d06b288561a7e30d4c99008100f405746c107f4081a654044785b21da83a60773992432403b982fa11f62742372c5ba001d023a03f82bb806632263b9000c8ed7⟩,
⟨635,0xdebec8b4dc24b05402600d6049,17,0x193f0b4405746a687f4324864807730dbb1b965bc403d80191dae15dcc898ee4⟩,
⟨642,0xdd5ec8b3a024b07083041600a904c021c0e806b0340160092038,32,0x1eda50805718fb20c04180cca510030c701d9002582761da43b54c900ee60be84e84ae196f11b9603f8a19977c2f9a60b8c9c807b003215dcc8994b8⟩,
⟨1037,0x6c8b5e9ac7125846013006002d0150032005,3,0x5086ab0d3f⟩,
⟨642,0x6eaf6459d012583841820b0054826010e07403581a00b0049,23,0xc684ef85ab05040d1076a97cd09b006d007f040d2ef864e46dd96f11cc415dcc8980191b966490c900ee6⟩,
⟨289,0xd3703840f00740358160092040,44,0x4e0ebc3c5858504de048431c0eb700880a0826c05f401fc01ec3fa888504f62dc477295c303681034bbe19391e2264d07738ed41b765bc47a2011d1cc415dcc8980661b963b905ba192432403b9800c8ed7⟩,
⟨289,0x69b81c207803a01ac092040,25,0x5be02421034bbe19391e2264d07738ed41b765bc47a2011d1cc415dcc89806600323b5c6e58ee416e86490c900ee6⟩,
⟨642,0x6eaf4dc24b070832418206b02e0154072019,9,0x149c0fea1fd056f85a215383b88ae18ee4⟩,
⟨2191,0xd3703841920a903c01ac0b8040,40,0x16b42bd47bd0adf1b9a4728a4e07f52970221477111f62742570ca198b711dca1034bbe19391e2264d07738ed41b765bc47a2011d1cc415dcc89806600323b5c6e58ee416e86490c900ee6⟩,
⟨3458,0xdebeb235379760e084001c20da06c03241740b005002741360600220090032005,7,0x32c80598e22086463449509895⟩,
⟨2846,0x1a6e07e03841b00c905801ac0b2040,66,0x78496d01dfa38687da0b1e25a010bc0ce80af134255a45ad0d820d66193831c0af51ef419ac56f8dcd1eda649c8fb13a12b866444a198b711dca3c3c771192a305c5ac86b38bee02ba1fd04478d5a081a5df0c9c8f1132683b9c76a0dbb2de23d1008e8e620aee644c0330dcb1dc82dd0c9219201dcc020400c8ed7⟩,
⟨5276,0xcbb04001fa0e106d03601ae0c905d02c014009b046021c0c0010,13,0x13a230b8503c9f8984b1c663ed0707112825a010bc21911f6⟩,
⟨2846,0xd3703841b00c905801ac0b2040,52,0x284055a46c109a10c9c651004c949c2c002c789d095c3322250cc5b88ee532545ac86b383af004e057407f007a0fe8223c6ad0bee081a5df0c9c8f1132683b9c76a0dbb2de23d10040811d1cc415dcc89806600323b5c6e58ee416e86490c900ee6⟩,
⟨3458,0xdebe74049607a03880e006002900c804401a005,15,0x12981d803d90c7004580240099088217d0c88191132265dbcbbe007a⟩,
⟨642,0x69b81c20d806481ac0b2040,55,0x37e8964042f0864360875b8efd010e3b7c4b98b1e004e01e80ae87f4111e0a085f70d5a06883b54c9391f627422dc4772991101fc3c3c77117a3081a5df0c9c8f1132683b9c76a0dbb2de23d10040811d1cc415dcc89806600323b5c6e58ee416e86490c900ee6⟩,
⟨2191,0xd9169b849612808c03241820b104c01ac0c0058,25,0xdfa259010bc3b200e61d6e04602d100870fea25cc1a2192432403b988fb13a12b865bc400c8ed7322215dcc898ee4⟩,
⟨2846,0x1bd7d37092c1c20d806483181600a004c01ac0b0010,25,0x2717ee0e9c8bd807a0b440574c5307f41f764b00968042f08643b888fb13a1322203f82bb99131dc8006476b977c⟩,
⟨642,0x34dc0e106c01d00d6040,61,0xf7a16642ba4872100c284047284d087f415542a70124811801cc0b782208b1e111e0a088898c3202420d107690ed51dc447d89d095c328662dc4772992532545e8cb590d67081a5df0c9c8f1132683b9c76a0dbb1cc415dcc89806600323b5c6e596f11dc82dd07a20081023a6490c900ee6⟩,
⟨129,0x1a6e07083600d6040,51,0x3ec83f807f525ac01e8183038c0864011c1d380e61eda2fc06ae8aa71acc3588141040d2fb45df0c9c8dbb32543c447a200811da864d0773992432403b989d095c32de2372cc88811d01fc15dc033191300323b5c73114331dc82dc47728b74⟩,
⟨642,0x37afb22d36e7404960d904c0180070005,23,0x11026c0638008e012c0da007b18641034c928e381b7664a8c9219200be85bc46e580fe0aee644c6d9977c⟩,
⟨1037,0x1b23d3705c01c20b005482440d6040,46,0x831946c21c82cfcab38f6d1ea43c0cb470d1a25b04b58b4e0d351dfc3ec8a6d8eb716b24044b5b187c16ae65447a219321da43b4c76a8ee223ec4e84ae196f1023a0198a198ee416e836cc04094b816e23b948018ed7⟩,
⟨289,0x37afb22d3703840d6040,21,0x121186416c85539925050438e0c95192432403b98b7880191dae15dc03319131dc839885ba0081⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2032,0x67404960f207083641a00c9058028010e010,11,0x3eecb58842f2c9c59408fb13a12de210c8c889913⟩,
⟨2191,0xd91e9b849610007e83841b20b005001e40d606902b00a403a010,28,0x31a263a071a12c22d0e5b300a50d711a80649461907f025b821fc42b0eb71dcc3b8800c8ed71b785bc46e58e6208646444c898ee4⟩,
⟨1037,0x6f5f4dc0e105801ac080010,70,0x6cb0a4a1e0807f820d17982f4834e869c8d6532b0021c02c888f1ee81138b000f6d1662409c30186020d1618e029c804b0230021003d07f40b64361c2068f44326464c4090982e30426050bd1977c1da822e046f03441dc46490c900ee60be847d89d08dcb003a006476b811d0aee0198a198b711dca2dd06d9808108646444c898ee4⟩,
⟨1102,0x674049609803c81ac0b005602a8124052005,27,0xc6825a17c80a520084013002202060e9cca2805910ac05fc0ae8ed406883a6076a8dcb003a03f82d90d6500f615dcc8981b4⟩,
⟨2191,0x69b81c20b003581a0080010,70,0x5958f7a2d0e3db0ca50a8f07182cc4be4181c2fac60a8269802c0c0618083458638009609d81d39945326639e474c0e850be8570c00e80fe28662dc477285b21aca01ec2bb81b420061fd02270c321c703988c92992a1a9636ecc990dcb2de2361c7a19939081a0474c93992432403b986d9808100cc00645ba04323222644c7720ed7⟩,
⟨1037,0x34dc0e105801ac080010,44,0x30f82da48088eb61d6e223ca5c07f4089c30c86a599251b0e38e06dd992a1e8664c8c9c840d08643b88c93992432403b988fb13a116e23b94ae196f11b96006476b991132263b9008e80661cc42dd06d98081⟩,
⟨2191,0x69b84960f807083641820b004c01e40d6011,55,0x63488e08e342cfc57f86ee8eb61d6e1fd0269994501d611380da16cc18646494b590e38325435946b399322faa34e4c9c97772eec5df007305b21b0e3b5074c0ed2190e6490c900ee623ec4e84b788dcb003a03f800c8ed71cc450cc6d982de0aee644c7720344⟩,
⟨289,0x1a6e07081e00d6040,8,0x327204847888f441da864d0773811d⟩,
⟨1037,0x1a6e07082c00d6040,9,0x88f081a2dd05b88ee5023a01980408121⟩,
⟨129,0xd3703840d6040,35,0x113861919251a7e38e0c95194d00f4057476f87f512e610346c381211b6602047310ee8324864807730b711dca570cb788dcb16e8006476b811d0aee0198c898ee4⟩,
⟨289,0x1a6e12583e01c00c105882600d6038,22,0x1660e401a7e653403d015d318c3b7c3fa8d8f12e63ba0c9219201dcc570c6e580191dae15dcc898ee4⟩,
⟨1037,0x3755ac70bc03e01e00790308154070029,4,0x14e63928ca78efc⟩,
⟨279,0xd9169b80f206b0340154080029,88,0x2d345a38aee8cb6280c50400db13a2007c19ccc82985f0c7c54ecb2684c61ee61f003da0f3008343940547008700b2045c53988b811bc0d1077111f62742570c07f01211aca5ac86b396f102ba01e808c875c2f4e5de47861665186411386ac9925325464a0c939603081a607cbbd19390b6404747b6099330525ddcc998e791d303a14bbe01321c80006476b8d9e01026490c900ee61b962dd02bb806632263b905b88ee5⟩,
⟨1656,0x34dc1c00cd04f826c11c08002f00fc0760358170080038013008003a00c,28,0xf2a2684ab49402131819e09d1035d0cb619cc56688de2742570cb7880fe0aee644c77200191dae04840408066023a2dc47728b74⟩,
⟨1656,0x3645a6e09f04d82380ff07e83c41d00c903f01d80d60550228100070026,53,0x14772e1e32b89f813e80c9c19e0805917c31466394c7316ce3128617cc7f9538203454ecb459645196406d85f780a317ee3b888fb13a13226570c00c8121023a64a83ae0e400102019888996b21ace5bc47720b74324864807730ed72bac580c5b88ee5⟩,
⟨279,0x1b22d3702040f206b02a8100062029,85,0x9852ace0ed464a051819f6130c26483c50c7618e01c78cc11ba2348401f002209a619e03d28419159a3b5045c0ed31daa321c07f075c1aca057403d17db2f545e28bd897842f4e5de410197c12eec00747b6099330525ddcb32840d303e5de82d9011d186411386ac9925325464a0c9c99271d62045c7b98e50326639e474c0e852ef804c872000191dae3678040992432403b986e58b740aee0198c898ee4⟩,
⟨1049,0x19d010484401fe0fd04081f00e806102c015408804001c00c00580270120050010005,16,0x19f632d81e987b60150130c1c9863b0c7033043348d210044134c5ba175f⟩,
⟨279,0xd9169b81020790358154080029,85,0x169a19e633e012b042f200245f0c5198b231cc6390b66153820345a2cb228cb2036c028c5fb8419053c045c7b98e5011703b888fb13a12b86644407f01211aca057403d01190eb85db0bbc91132d64359cb789665186411386ac9925325464a0c939603081a607cbbd19390b6404747b6099330525ddcc998e791d303a14bbe01321c80006476b8d9e01026490c900ee61b962dd02bb806632263b905b88ee5⟩,
⟨1049,0xd9169b80f206b02a8100052027,47,0x33f033e06fd0e0a181c32d863e098c1ed052401fe117017d000e80fe0eb835640ae97972fe65dd8bfc9778132660a4bbb8a92022e607cbbd01321c80006476b85b20aee0198c898d651b3c0204c9219201dcc372c7720b74⟩,
⟨1656,0x674049616007002000c205802a813c040011,6,0x31c06690d521bf437f849f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2191,0x69b84960ff07e83d81e20e806b834019e0c606082c00d604e,25,0x123c24404fa0b358edd274433dca8e94063164629caee98e4320a617ca9c953b2d345a5077113a12b865bc47721603⟩,
⟨279,0x6c8b4dc0790358154080029,77,0x1955036c127431f0c940992277c5240f73111e591c67c0cfb0cf01d9820c8f301524045cb32840d1ed8264cc9411132ff2607cbd39829327230c8bbc177a2ef25ddcbbe044e0264046403d015d159a22e076a99331cf23a60742992701fc006476b81210b6415dcc89811d16e23b946cf0dcb324a64a83ae0e40010201986ac8d652d64359cb788ee416e86490c900ee6⟩,
⟨1037,0x5300d606102a8134022005,7,0xe0404d8cc1036c12747690c87⟩,
⟨1049,0x1b22d3709f81000790358154080011,59,0x61f0876189331222d9cabb160706542c60ab389df19281034aeb0eb71ed82a485478993303e5f54c14977a2eee5df00730acd117023781a20ed5326639e474c0e85324e006476b81210b6415dcc898066023a39006cf0081324864807730dcb1dc82dd06b294b80fe8045c5b88ee5⟩,
⟨1894,0xd6469b84fc24b06b833c1600a905002440d604c,19,0x81884a10e43096559c7dc92d5192832c876a99201dcc3b9000e8019222a400c8158ed7⟩,
⟨2879,0xd4e03041520a0048823811408703581840a204d,6,0x619100f187434d47730ee2⟩,
⟨1049,0xd9169b8100079035815409c040,49,0x381167e0e9cbeb177709a8134c66081b60ecc40ac9578432083233e067d8ed2190e47d89d0991101fc006476b81210b6415dcc898066023a2dc47728e401b3c02046e5992532543594b590d672de23b905ba192432403b983fa0117⟩,
⟨3807,0x7002000e806102e01600aa05001c0080032005,8,0x4ec0200bbc04d32ff25fe037e80fe⟩,
⟨3807,0x69b810007403581840b0055028013c080038,26,0x264811006245de031d97f92ff01bfc35486381ac219a476f8acd11700d105ba00fe0aee644c00c8ed701021d700330ee4⟩,
⟨5276,0x6c8b3a024b06803041600a9048821c0d6048,13,0x1067186061f07dd8faf20064abc7730ee22742570cb7894b8⟩,
⟨1049,0x6c8b4dc08003c81ac0aa040,29,0x432093e527061e0d351dbe106476b9911024216c82bb991300cc04745b88ee51c803678040992432403b986e58ee416e835943fa0117⟩,
⟨3807,0x6c8b3a024b06082c015208703581840a204f,7,0x10c8a4e049f18786444c898d35⟩,
⟨1894,0x6c8b4dc24b06b83041600a904881ac0c2051,13,0xc3a0ecc52709578d3519f633e076f8ed71dc864a8c900ee6⟩,
⟨1894,0xd9169b82000d705481f80f806b02c0144080038,44,0x16ce55d8aeb156723943dcc7b60c9418645df024e849701cc10c83b30cfb1dbe3b5477119331cf23a6074291f62742006476b991132263b900908066023a2dd0720192432403b980409925325452e05b88ee5⟩,
⟨2191,0x1ac8d3704001ae07e03e01d00e006b03081600aa05002000e0050011,62,0x44796d42cf4445473a0cf821e40f4c6ee863809a6026405180a804ae32c8a6e99350f841034aeb0efa32505e9cbb617d51ee63db0c9c97792eee5df007302de1da822e046f0344326639e474c0e85324e6490c900ee601fc15dcc8980191dae0484040811d16e81d700330ee429701fd05b88ee5⟩,
⟨279,0x3645a6e03c81ac0aa040,47,0x500618101130f82d5c5a192af0864223c3b30e501c9e39287bd041929701fd008b96b21aca359c77111f62742570cb7880191dae644409085b20aee644c033011d16e23b94c950e401b3c0204c9219201dcc372c7720b74⟩,
⟨1049,0x1a6e08c83c41520910358160080038,30,0x4f20b5713be61f05a01011255e3b888fb13a11dae570cb788ee402420204033011d16e852e05b88ee529ba64a0c9c977c324e6490c900ee6⟩,
⟨209,0x19d012585802b811c08803800c205802b81500a00300100044010005,11,0x1bf01ef06440c70026c04c80a804ae03442fa0dcb⟩,
⟨279,0x1b22d3701e40d6040,66,0xab390ef192830c867d8d35093a125c24f80d105bc10c820c94dd0f8464a0bfc97a72ed85e10bf719392ef05de4bbb977c03ac22147860d871aac35340e80d3f022e1d70c928d9e1c8036ecc9508b811bc0d1076a8ee2324e6490c900ee62de2372c00c8ed7322204842d9057732263b900408066023a2dc47728b74⟩,
⟨1049,0x1ac7ce8092c2300e004c01e4022005,10,0x69b05d20b8e02c007304411b9616c82bb9913⟩,
⟨1894,0x358e0e003c81680b2019,4,0x1a6c17282e905c7⟩,
⟨2191,0xd91eb234dc24b06082c013009103c81ac0c2058,37,0x187c20223ebca6394b8070c02003fa0c320dd609d809901410eb83b486438ee232403b988fb13a12b865bc407f00191dae5f6895783a72ef864e4c9905b20aee644c7721925⟩,
⟨322,0x3647a6e12583801820b004c01e40d6054,23,0x35580a10d361b6a223cca496f108641064bbe19393264006476b99110ecc15dcc898dcb1dc86490c900ee6⟩,
⟨2880,0xd91eb234dc0da06082e81600a004d82440d605801c008003200c,29,0x187c1f5e40441c314c7297030c83fa007b01001bac08c02761da4321c77119201dcc47d8c898ee401fc006476b977c2fb464e4c991925⟩,
⟨3807,0x6c8f5900da05d02e01600a9050026c1220870358064018009,20,0x30f840447d794c7070c30c803d80801da4321c77119201dcc47d800c97da327264c8c929003⟩,
⟨3807,0x1b23d6467404960c105802a412208703a01ac0b005501c008403200c,29,0x12ce201e32c861901b60368136081386030d1618e01378edf29703b88c900ee60be847d89d095c32de203f800c977c327264c89579925⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨2880,0x3647a6e12583801820b004c01e40d6060,60,0x1d6e01648be07c1314c08147dd92ce204e32c8889842f0d1606d85fb8539186409bc0138084089c01e80ae87f41dbe2d00c928d701c8236d41a211f62742570cb78801d01fc5e8c95784320832006476b9911074e1d986e5992432403b98bbe1939326416c82bb99131dc835646b28142⟩,
⟨279,0xd3701e40d6040,52,0x132c581c35110e40a3e268429c8f6d0c70066c3fa04ac13260438447836802641d705a00d6702840e9c3b30432083260b8bbe19393264045c09085b21dc46490c900ee60be82dc477296f11b962dd0c88811d01fc15dc03319131dc8006476b8081⟩,
⟨289,0x36459d012585302300c105802a41300870358160070020,20,0x70c5270619043200f6020007303a704ec3b4864399201dcc644407f057732260064c92992a⟩,
⟨322,0x1b22ce8092c2980c105802a41220870358064018009,12,0x70c5270619007b01003b4864399201dcc0064c92992a⟩,
⟨411,0xd9167404960c105802a41220870358120072019,10,0xb4705b3259e4b38a4e0c321daa3b98c92992a⟩,
⟨307,0x1a6e04881ac08000c,53,0x14dd03a004cc0da0539004e099c0a1192701fc3c3c771031206880480957819b02425f683fa95c30fe804603ae0df323ec4e84bbe19391e2264d07738ed40bb036ec6e596f101026490c900ee600323d1008b811d0aee0198c898ed71dc82dc47728b74⟩,
⟨289,0xd3702440d6040,52,0x19f6325016900651d6e16c005183af00f604cc0cd92af1daa5f344ef812002421fd4ae187f4023047d89d080192fb45df0c9c8f1132683b9c76a05d81b76372cb78857732261d706f98081324864807730f44022e04740330ed71dc82dc47728b74⟩,
⟨307,0x1a6e035812408000d,55,0x25783e900c30c70029004c976f2f9a04608fb13a10dfe125c08402672ffa33ec64a003701fc0c48bbe02de068810c8090991113be04802ec0dbb1b965bc4c9c8f1132683b9c76a00191dae3d102bb99130eb837cc08b808116e80474c9219201dcc01987720ed5⟩,
⟨313,0x3645af4d63846013005a02a0100032005,4,0x272355869f8b74⟩,
⟨102,0x69b80d6040,81,0x99b30322c04be28996040604cc7bd03c504a219e024f826b07a633ec31c0c94021c10346ac8d670272042029c826705bc076c219012121c826844ef87f50fe8048008c17fd2fc25f68bbe176f0bb01d70c9c8dbb1be63c447a20117010203f82bb8066023a0074c8880191b965bc4ae199131dae3b905b88ed41dca0d1074c0ed31daa321c77119341dce6490c900ee60be847d89d08b74⟩,
⟨129,0x19d0068033c12c07803581780a004f024010007c036014008002200e,45,0x13242d282c044cd8aaf30321fccbe290fd040625cc1e280a7159a3a607698c872ede5f84c9c99322b86007400d11131ae236f06e58d911f0e6440c88991323ec4e8477016571e8864a8b788b7418666494c910066⟩,
⟨279,0x19d005c027412c078035817809e04802000f806c028010004401c00d,36,0x1c3464f0b4997071c7e3bf824f84a60102590cb470cb31928026c76a8d711b78372c6c8801a32206444c8991f627423b80b2b8f4432545bc45ba0c33324a648803309df⟩,
⟨285,0x67404cc0f906482300d605d0288100050010,28,0xfe62abc55592af224c4494815968e1ff4348c69a8acd1daa570cb788f8732203b80c92992200cc10c821791f627422dd0c889913⟩,
⟨279,0x19d005c02580f007403581780b004f024010007c036014008001c00d,52,0x1c7e072c21b0393224a5d887fd17c6259e40ac10183cc078a04742178432022e22e074c0ed3190e5f84b788f87003a3b807a20c33075e277c327039e09b0028c080801a322064448fb13a1327264c8c950d401b963644c92992200cc17d05ba1913⟩,
⟨279,0xce801e00d6058024010003200d,47,0xeb864a05b319f6045c1ec853904ce1614135826c0c70277c1cf05ab0b442aa826c0047074e01d405183af1daa17d0bbe19393264040400d19103222644c8fb13a11a80372c5ba0d911dc03d10c950c33324a648803305e0⟩,
⟨285,0x1a6fce8064019e0cd04702200e805802a8134020005,17,0x11330c9c10d83328e3f09b0072cc9c993232546494c910101036c10c8c889913⟩,
⟨289,0x67404cc0f906481ac0b004e020008003200c,57,0x430224c1fcc9170aaf0c9c57e01ae8adf1ac42bcc08e98f4314a40ac7fb8ffa1ff010bc2191643016606d87a90c94159a3b5477117892b863e1c0808d401b96364477016572de233ec67c831206880460bbe1939326464a8c92992200cc0068c881911322647d89d08b74⟩,
⟨307,0x19d013383e419e0c90358160080019,38,0x70890941dc2443cb231693086c039871f95810b5604e0ab389df2ef864e4c99192a0034444c6b88dbc1b9636447c399103222644c8fb13a11dc0595cb788b74324a648803305e0⟩,
⟨285,0x19d007c83240d6058027010003200c,51,0x2abc3f9807a25902aac0239023023a3fdc7fd102b1c7e10bc3b2075c08821da8b2181b602423d4864a013319f233ec5668ed51dc464e4c99192a2b863e1c080801a32206444c8991f6274235006e58d911dc0595cb788b74324a648803305e0⟩,
⟨289,0x34df9d00f003601ae0d006782600d6021,11,0x3b847198e312d2638fc3ae076a326464a8c929922⟩,
⟨307,0x67404620b104881ac080028,7,0x2abc3f992c815562b34ae18b74⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨289,0x19d011887803200f9068033c1920910358160080019,33,0xaaf255e1fcc82f90fd026604600908acd2ef864e4c99192a2b8635c46de0dcb1b223e1c00d19103222644c8fb13a11dc0595cb788b74324a648803305e0⟩,
⟨322,0x674046219007c834019a0c904881ac080028,21,0xaaf255e1fcc82f10fd02662b34ae18f8732206444c8991f627423b80b2b96f116e86494c910066⟩,
⟨289,0x67404cc0f906803240d6058020006402000c,39,0x9c03d015d028406d87a90c942d1c0484c6818a41fee3fe87fc0ed51dc464e4c99192a1f0e040400d19101a80372c6c88ee02cae5bc4c92992200cc10c821791f627422dd0c889913⟩,
⟨289,0x33a026607c83240d6058020006402000c,10,0xb470f52259e4b3809084321daa2dd0c889913⟩,
⟨129,0xce809980f006b02c0120080019,74,0x5b48aaf1c7e3bf8c5187f3093e1298b0410fd01020f4c135826c2c865a3831c0cb319280d740db0bef17ee14e44b9802715542a70133824904ac046018900e605bc11040908acd06883b542fa176f2ef85e24c9c99322b86040400d0d40222635c46de0dcb1b223e1cc881911322647d89d08ee02cae5bc45ba05e0023a045c7a2192a324a64886198066⟩,
⟨129,0x67400f006b02c0120080019,38,0x96813312e63eec7fb92d0085e10c821b00e61c7e16ac09c156713be0204771177c327264c87c3801a32206444c8991f627423b80b2b8f4432545bc45ba0c33324a648803305e0⟩,
⟨279,0xce804001f20e807083601ae0d006482280c0010,16,0x2da238ccb6c98d031e86290c529142086c10bc21911131f0e6440c889913⟩,
⟨285,0x19d00e484001f20e806c03400d60600220100022008,41,0x270132057432707f31c342abcb6895ac299a5b64ace98d031e86290c5298a231422b34c9c99323254570c6b88dbc2de2040400d19103222644c8fb13a11a80372c5ba0d91324a648871f8066⟩,
⟨289,0x67401c20df04c01ac080011,35,0x12701e68c9413be0f4c67c968e033a1a2cb49940f1bca3a1476a8c872ef864e4c99192a1ae236f0b788dcb1b226494c91006600346440c88991323ec4e845ba04aa⟩,
⟨285,0x67402000f906803240d606002e0110080019,45,0x384013632ccb0997152da64c9809090072c10460408e82de022e0d107690c871dc45f68c9c99323254359c6a0001a222635c46de0dcb1b223e1cc881911322647d89d08ee02cae5bc45ba19253244178071f8066⟩,
⟨129,0x33a00780358120080019,26,0x6598bd72c8834d408e8e3f1ab82fb86ad05c601023b4864397da327264c86a00dcb16e836446198f4432546494c910066⟩,
⟨285,0xd4ee5d81c20d106481ac0aa005,15,0xe0c04d81b6196610c8b2212d01da4321cbed1939326464a8c928d35⟩,
⟨289,0xd37e5d81a20c904c81ac0aa005,15,0x103465984322c8a4b4477f0e4e1c7e0474bed1939326464a8c929922⟩,
⟨129,0x19d003c01ac090040,49,0x174303b43bf89838e4e2b3a451871f84aa31e8616c9b18435314a6288c508ff721724330090900926de15bc2bb80812cae3b807a20ee2326464a86a00d711b785bc46e58d91324a64887c3801a32206444c8991f627422dd06198066⟩,
⟨322,0x67402020790358184080011,46,0x5490a4a13d2277c64a0cfb0cf05d147bd0ed51dc464c4bfe98211cc4072c6cd8d651eda264cc170d401b9636442328efe1c9c03d000d19103222644c8fb13a12ef864e4c990b741e966490c900ee632546494c910066⟩,
⟨411,0x67401a006b0308120080011,78,0xb8a93f027503ea0942126e04161f0414f0077108a05743f994a412e65458a9c169b02842abc8a7856b31fa61ccc2d98a231423fdc8b010cc2d16598c77f0e4e20124de884805e001e812a85668ee232486480773177c2f46570c00e9113186635c46de16f11f0e3d2c0e88e6200346440c88991323ec4e847b68993010260b8c9c8d401b962dd06c8993232546494c910066⟩,
⟨464,0xce803f41e40f106d035c19a0c905d026c132010,10,0x81b9076086a4de87c3991023ec10c8c889913⟩,
⟨902,0x2000f107603a01a00b00488238118088,4,0x224c6140c749538⟩,
⟨411,0x67401e20d00358184090040,62,0xba286a2070c147c3ec84ac026416c8815968e245c3250327063813be04380ce075c0aee0740b459663159a3b5477105f42ef8570c6b88dbc2de23e1c08081cb1b3635940e88e62003464407b68993010260b8c9c8d401b963644c99192a324a6488219042f033647d89d08b7418660198c889913⟩,
⟨411,0x33a00d00358184090040,43,0x1be069385200c70277c256010e0b6406703ae05771c943938781019b1b36398876a8ee80be839e07428e982ef85ff4c9c99323254040400d19103222644c8fb13a11a80372c5ba0d91324a64880330081⟩,
⟨464,0xce804001b80d806802801220880358180080028,15,0x63480998e321bf2570cb788f8732206444c8991f627422dd071f8066⟩,
⟨464,0x67401a006b0240100040019,51,0x3eec0998ff71d6e2a3c7bd01d01bba1360040027602303b88c108f87020235946a00d911c725bc42e78dcb0b6410c82178c33086c03d02f0001a32206444c8991f627425df0c9c993232546494c910b741e960204c9219201dcc38fc0cd8066⟩,
⟨1049,0xce803400e206b0348120080010,25,0xfbb02663fdc43d8eb71dc43e1cc8800811c726494c9116f1086410bc8fb13a116e830ccc889913086c38fc0cd8066⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨307,0x67401a00710358120080019,53,0x87026625cc7da18d21c5e3dd07bd0f2f151e2a3820c8436085e10c807a05b20b9e17801a2192432403b98bbe17a3304264e4c99192a2b86359c7c3801a32206444c8991f627423d2c6b280811a80372c6c88e3f1c72066c619992532440198b788b74⟩,
⟨307,0x33a00d003881ac090040,60,0x85c25cc25009261a3433e47bd10ca1c385ca4b0d17152c4a3adc8bd8ff731486138c4c185c30b66164c2b9856229e4d8c804856f0aee04cc7690ed31dc46050c9c99323254570c6b38d40222635c46de0dcb1b223e1cc881911322647d89d08e3f1c72066c619992532440198b788b74⟩,
⟨1049,0x6601b00d70500264110087,2,0x8a79090⟩,
⟨307,0x67401a00a004401ac090040,43,0x46c47d8843201e81064c28185b31423fdc7fc0ee232486480773177c327264c8ae18d711b78372c6c88f8700346440c88991323ec4e847a580811c72066cb788b742cc63bf8099992a324a64886198066⟩,
⟨1456,0x6b2758f9d012583e0192089,14,0x7a042f20125df0c9c993232543e1c00d19103222644c8fb13a1⟩,
⟨307,0x19d006801ac090040,18,0xe8055626c61da80998e3f033616c07a5808118666494c91006616e86490c900ee6⟩,
⟨129,0xce801ac090040,30,0x21912ce01e80744090811d02663d2c0408c3332486480773177c327264c8c950d401b963644c92992200cc0068c881911322647d89d08b74⟩,
⟨307,0x33a00d104c01ac098040,61,0x3508645a8896a8c94196635c46de16f104d62a702d105b20a720f3469a83d904ce161475b831a13be16acbe68ed506880ebc013878b0096321c13606380088136002381b40be80404bbe1939326464a82df0d401b963644c92992200f60068c88191123ec4e845ba00810aee644c7428066⟩,
⟨307,0x19d006882600d6040,53,0x12d81c7e10c80e5803702660f3469a8e85190e09b01ec82670b0a3adc18d09df0b565f3476a8344075e009c3c5804b2ef818e002204d8008e16f803d8577036802040808d401b96364400d19103222644c8fb13a1327264c8c951925324401982fa0b74⟩,
⟨290,0x19d004c01ac080010,69,0x184f30fc4498808900311221fcc557840a024440ac1e6839208642b3445c08de1d0a321c77115c31f0e09b055505a20b640f6413385851d6e0c684ef85ab2f9a3b541a203af004e1e2c025977c0c70011026c00470b7c01ec2bb81b4010204046a00dcb1b220068c881911322647d89d09939326464a8c92992200cc17d05ba0133⟩,
⟨53,0xce802600d6040,68,0xcf0257871f8cfb0fa45a4c64a03cd04ba00d401b849902440f6429c82670b0a3adc18d03af13be009c2d585b20b441e2c54e026b04d8012c31c004409b0011c2df007b0aee3a141a20ed5190e17d0bb7977c2f9a5ff4c9c9932325435c46de16f1020206d0040801a32206444c8991f6274235006e58b741b226494c910066⟩,
⟨290,0x34df9d007c83c81d009904801c4080031,15,0x1740aff9363127e38fc5938e4e1f0e6440c88991323ec4e845ba0973⟩,
⟨307,0xd37e7401f20f107403601ae0d00678264114060,6,0x8df0e332e0e4d8cb498e3f⟩,
⟨411,0x69bf3a00f2067833413207802f01600a0049020008002200e,49,0x15ce1e765a2c9f08ddd1ef43db437e06f8037e070073101332cf43bf8091064e01320974128976f2ffa35c46de04aa1d6e0b50be69939326406d06a00dcb1b2201e000d19103222644c8fb13a126de4e347a2192a324a6488b788b74⟩,
⟨290,0x33a00cf03c01ac0bc058028010002200e,60,0xba065000508f7a155e094848387f3024421545938f02026659e471f87570ed4066c9c68f44159a3b4c7710ee81cf03a1474c176f3028570c6b88dbc2de23e1c2f00035095403c475b82d42f9a64e4c99192a036835006e58d91324a6488033007801020068c881911322647d89d08b74⟩,
⟨307,0x33a00f1074037019e0cd0358180080028,43,0x54c459b936e2bfc1f1c55798e7312c1fccc6818cd31a440207188dfb26c65a4c70c0e3f1170237855c95c3159a35c46de16f11ace35006e58d91324a64880330f8732206444c8991f627422dd001a967a⟩,
⟨290,0x19d006781ac0bc058028010002200e,55,0x3290a9c03af2a4a5a2c9f0864e12e609447b68669015011940a101cb037e04ccb3d0ddd1dfc136063888561aca048875b82d42ede5f34c9c9932325435c46de16f11ace040463e81b41a80372c6c8992500f003c400d19103222644c8fb13a116e864880330081⟩,
⟨307,0xd6483841b80da06b83501a00cf05d02dc14009b04c821c0c0037,17,0x13a224a846e4c30986d14c663488008e111c6237ec8fb1090222a3860b49936a⟩,
⟨322,0x674019e06b02c0144080011,41,0xaf315be1360b438ddd02664d8cab389df1c7e126424b8d351daa64e4c99192a2b8635c46de16f11ace3e1c08081b41a80372c6c89925006a03c400d19103222644c8fb13a116e864880330081⟩,
⟨411,0x674019e0cd04e82380d606002f013808003e,41,0x152123b633c89728b013164619c79818d1319a63487088e3127ce4d8cb3c96931c3038fcc99192a2b86424088a8d711b785bc46e58d91324a64880330f8732206444c8991f627422dd09820035⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨464,0xcd104001e20ec07403701b00d005e02e81700a004c824011401c,22,0xa8b128623c6529091f98832d3654e0909185a30b26158c7491b30ad4192c7c3991032221780982064e⟩,
⟨914,0x1ac908003b01d00da06c835c1a00cf063026411c06b030813807c01f,13,0x18b231c833c8b4d969a0d443d10b66138d32643bf8727192a⟩,
⟨1413,0xf884001fa0f106e03501a00cd06402f011804c,5,0x15cc31fa3290c72968b⟩,
⟨290,0x674019e06b02f0160080011,83,0x3cecae6172516045c54b4d167b2d36161491a81d007244da8b3d15672d164f846ee8f7a1dfc32507b686fc0df0393820681bf1cc4066c32703dd07b818040f517682f8c081067d83eb07e6048846f0e981daa17d0bed17fd2b86359c00e8c7d006a12a807891151ae236f0b788f87059e3adc16a01422f9a64e4c99192a036835006e58d91324a6488033007801020068c881911322647d89d08b74⟩,
⟨411,0x1babce8092c1fa0f107403701a80d006783341900a104e81840be04c,12,0xb0a5a6cba2969a1ee81abc31c13a7246a19cc9d0968b⟩,
⟨411,0x19d006e034019e0a10358160080011,51,0xac04c86690c9c066c77f0f6d1c9c10340df8e3f26c65f686b88dbc2de2359c0808c7d006a03c475b82d42f8408106030122059e05080da0d401b9601e004097cd327264c8c95001d00346440c88991323ec4e845ba0e981b226494c910066⟩,
⟨464,0x19d0035817c0b0050027010003a011,41,0x2510e9000ac33d81ea0cf8026432d88de2ede60d408097c22ed05f18bfa97c304080b3c0da0d401b9601e004097cd327264c8c95001d00346440c88991323ec4e845ba0e981b226494c910066⟩,
⟨914,0x6bdb5920f207403701a80d006682c013a09904601840be058026012403e005,16,0xb0a54e8ba293e11ee83bf87b686af1c9c06fcc9c9932325435c46c88c7d⟩,
⟨307,0xce803701a00cf0358160080011,56,0x26638fc1c9019b1dc4570c6b88dbc2de2359c7c3803501e23adc16a064e075e25cc12e89df2ace325004d825107bc5dbc306063803a030182fa0c0b02440b3c0a101b41a80372c6c8807801020068c881911322647d89d08b742f9a64e4c99192a324a64880330ed5⟩,
⟨411,0x1bab06e833413a06b02c0154088014,6,0x5798adf09b04fa06ee9939⟩,
⟨914,0x6dfb6a3a6f068833c19a099,5,0xe4e1c7e3c08b3c967a⟩,
⟨290,0x33a00cf0358160080011,36,0xc9c07400cd8c06059e04cc09101422f9a64e4c990101036835006e58d9100f00e48078801a32206444c8991f627422dd004080351cf064a8c9299221d0a3a600330ee8⟩,
⟨290,0x19d006781ac080011,62,0xae88f501eda5c54b6b130e0cd65c98b9498fd265063d88da864b237c6338c6698d21c664d8cb498e3f26de35706280c4818ae36cc0910392222a3b547740e781d0a3a60c171939326464a8ae18d40212000d47c38d711b785bc46e58d91324a03c400d19103222644c8fb13a116e864880330081⟩,
⟨307,0x67401a006b02c810003a011,53,0x18f226d6559cc679755192838987b683810d1619ac04c865b1da43b5464397da305c64e4c99192a1ae236f0b788d6703680068c881911322647d89d0968e092c33e40910db318ae35686ae0c481a803644c92992226c638fc62800811b962dd00330035⟩,
⟨307,0x33a00d00358164080011,30,0x71918d227ce192c327013301e20068c881911322647d89d08db31ab831206a00d9126de315cc92992226c638fc62800811b962dd00330035⟩,
⟨322,0x33a006b02c8100038011,42,0x6f28e35079863481e9864b0c703b4c64397e1327264c8c95049619f204886d98d5c189035006c8936f18ae64949b180352cf804cc078801a32206444c8991f62742648871f8c500102372c5ba0066⟩,
⟨307,0x19d00358164080011,69,0x1579155e559c3f98e3519280574a078f6d0702009c345866b0132196c0a10b271e0459f0b3f013326c638fc6ae0d5a18a0312062b8db3159a3b4876a8c871dd039e07428e982fb460b8c9c99323254570c6b88dbc2de204040da0d401b963644c92803500f003c400d19103222644c8fb13a116e85a3824b0cf9024464880330081⟩,
⟨322,0x19d0035810003a011,67,0x64e8b000aaf0fe646e8ab383f312e6503c9b18c9404a2095c70c0e3f0cca180c33484d802ba1e447b680270d1619ac04c865b159a3b5477105f42ede60b8ae18d711b785bc47c38101006a5a3824b0eb705a404cc0da0d401b963644be69939326464a8c92807800346440c88991323ec4e845ba0cf9024464880330081⟩,
⟨290,0xce801ac080011,61,0x132d25c256089b515671928026c1288e181c7e3dd030606a90d5437941e6130407a6193831c0142181e0b3c099849619f25a3809100781da63b5464385f42ede5f34bf09939326464a8ae181b4010200686a01090006a3e1cc881911322647d89d08d711b785bc46e58b741b226494c910066⟩,
⟨307,0x6701fa0e1050027412808c,2,0x9f09213⟩,
⟨322,0xd4e86701c20cc050027412806b02a8140088005,12,0x2663db41d78cc203920e2c65997da327264c8c951925⟩,
⟨464,0xce8092c45819c0c8038419a0a004e8250110010,13,0x11db24ea4494972842e245c4b588fb13a12b8610c8c889913⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨322,0x19d004e81ac0c0040,45,0x11b01dfc3ec461d8d35028432cc0e8184e30c66160c2d185930ae615820c8e181c7e64a8ae18d711b785bc40da0081003435006e58d91324a64880330435200410c80910f8732206444c8991f627422dd09820035⟩,
⟨464,0x69bc1980c803581840aa005,10,0x66081c9196634b4bed1939326464a8c929922⟩,
⟨411,0x19d004e81ac0b0040,50,0x95e104f23ae6138814986530c4448896b9296245c066c0e813e11dfc3db472701bf02844c10c9c99323254570c6b88dbc2de2040463e81b4010200686a00dcb1b226494c910066086a40082190122006a3e1cc881911322647d89d08b74⟩,
⟨914,0x1ac906d036413205802a811003a014,9,0x4d81aca19a47a20e18271a64e4c99192a⟩,
⟨74,0xce801ac0b0040,62,0xb43804a1c7e01f472707f31e042abc55591b0253c44d4c27185830b210641c910271eda1a2c0a5066b0cb619380cd8acd1dd039e07428e982f9a60b8c9c99323254570c6b88dbc2de204040da0081003435006e58d91324a648803305e0086a40082190122006a3e1cc881911322647d89d08b74⟩,
⟨53,0x67400d6040,40,0x25ac38980a513a20c9c633cc2f01421c7e41106ae0c501890315c6d9804a086a10c80910035010200687c38d671ae264406a00dbc3222372cb7895c3322647d89d08b741b226494c910066⟩,
⟨74,0x4001e40da06c03041780a004c824410e040,5,0xb591fa04a78801136e⟩,
⟨129,0x6c8c2000f907903681b00a90500264114087,4,0x299c3e90a701008⟩,
⟨290,0x197607e83841ae0a004c81ac0920440200074028005,35,0x5288c2c1426284e1064a0b90af2010057c013809900f010c802513832d9e2b3446f0ee2327264c8c951925324401989b716002bac2c9401a8f87322047d89d08b74⟩,
⟨322,0x4001fa0e106e036c1b00bc050026c132060,8,0x2b9e63f48df98ce31a4387c8fb13ca⟩,
⟨411,0x69081620790358124080005,15,0x5cc3e40973117023785ba17a3327264c8c951925324401985928035⟩,
⟨290,0x32ec0a004c81ac0c0055024810003a005,50,0x21900ea25ac31dc7810e342d0c6344c7e989531242d640cd8e73271c36cc0a113ca278e5bc0b5981221dc63ba09d08b741cf03a1474c17cd26dc359c08081b42d0e0528b000e3f2bac3db4335982e327264c8c951925324401985928035⟩,
⟨290,0x14009c04c81ac0c0055024810003a005,44,0x29fc4ed4afd9420201463f48df8f86312c61b4c6718cd31a438d4703140f26645acc9e605642dde0488b0016871eda05283358ee323ec4e845ba182e327264c8c951925324438fc03305e026dc2c9401a8d67⟩,
⟨1459,0x34840b10358124080011,24,0x1230215424c0f02112a1f2045c08de1da43b4c7740e781d0a3a60c0a1939326464a8c92992200cc2c9401a8973⟩,
⟨1488,0x24b08003f41b80d806082ec140099,9,0x13b9262463f48da1892284c47d89d0936e⟩,
⟨1488,0xcbb03f41b40d7050027013206b0300124080005,32,0x281e38d49d118d130b86254c488b590b662ae42e8168701e210c802515d62c002b347710e3f26dc2c9401a8f87322047d89d08b741c306494c910066⟩,
⟨1496,0xe083f01b40d405d028013809904381ac0c0040,39,0x3de85870e2016363dd0798140f2498495486c93a220024034c2e18681fa046d0c4b18911da63b5477111f627422dd0c1a9939326464a871f936e164a00d470c10902d666494c910066⟩,
⟨1864,0x8083f01c20740358168092040,22,0x5478a9c18ee315c7398ae92bfc57fc7bd0e851d303b4876a9821327264c8c951925324401985928035⟩,
⟨2002,0xd2165d838010006d03601780a004c81ac092040,13,0x5b308642d640250ee226dc2c9401a8f87322047d89d08b74⟩,
⟨2191,0x690b2ec10007e03681a80ba05002701320740358180092040,36,0x2744503cc2e0e3530ac63486ee92e025c42b8c9870af50fa417607690ed5305c64e471f936e164a00d470c10902d663e1cc8811f627422dd07b6993232546494c910066⟩,
⟨2191,0x348597608003f01b40d405002701320740358180092040,7,0x231c452951c111e22e046f0b74⟩,
⟨2731,0xd9187e03c010007a03841b80d806b83341700a003000a4022005,9,0x15a62cb65b44b3f0e351c645e8cc9c9932⟩,
⟨74,0x1b40a004e02640d606002a8124080005,54,0x9c896d118ae38cc26c167c1bba2aac07893120fb66344c790432236842bcc4a9893009450989db8ab9111e1d206b30f6d0ba05acc70c0acd1dc464e4c99192a324a648871f806626dc2c9401a8d671ac004040da0f873220193009119141dc647d89d08b74⟩,
⟨2191,0x690b2ec0b104c81ac092040,5,0x4320b664a7c5928035⟩,
⟨2731,0xd2107002000fc06b02c014009903a01ac0c0040,29,0x138e1c283d1077f0f491e123dd0a8e8ede15d0540057a8b5d16b23b4876a8b74305c64e471f936e164a00d47b6993232546494c910066⟩,
⟨2880,0x1c20d103c81ac0b00490220100022005,14,0x63b82d42cfc03c403c17cd327264c8c9519253244019801a8d35⟩,
⟨2731,0x65d81f80db05002640d606002a8124080005,38,0x96b043219662d006610e7309b04e386d98e341c3e6344c4a8aab0e9035987b68e851d3064e4c99192a324a648801a8e3f00cc358008081b42d9e4f189e393a1111e5bc05ba0ee3⟩,
⟨74,0xa004e02640d606002a8124080005,46,0xab38fbf25ba40082190b40262439cc71a15cf271c36ccc6898fd30b00508c4a989231265758b0014201556223c9e513c7278c5bc00250f873220193009101b41d0a3a60c8a0ee323ec4e845ba0e3f00cc4db85928035⟩,
⟨290,0x8003c81c20d0064830414009b04c824410e060,10,0x7e78e1f1bfc63488d5129e23ec4db89bf1009⟩,
⟨2731,0x3e01d20c90358100022005,16,0x2cb61f6c74814c7159a3a607710ee82f4664e4c99192a324a64880330035⟩,
⟨3078,0x12584001e40e807083401920b8050026410e060,11,0x423cab38e0622ba4f289e393c621724e849bf1009⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨290,0x32ec100064828013206b0300154080005,19,0x2aac7700c06086404887c3811d32203b888fb13a116e86494c910e3f00cc4db85928035⟩,
⟨290,0x100050027013206b0300154080005,34,0x8048f861c0c6348b438e332c883db4a079332029419acb5993cc0c985bbc09119141dc647d89d08b74305c64e4c99192a324a64886b3937e1866012871f8066⟩,
⟨74,0x50027013206b0300154080005,50,0x7d218a60fe43fd0804887d1d6e3e1c547991019662a703260cc21ab42b9c3358d651b9a3db47810e732c0057f8aff8f7a02444df8619804a1dd0645077191f627422dd073c0e851d306084c171939326464a8c929922164a00d471f8066⟩,
⟨290,0x10107081ac0b8040,10,0x6e696001ef464c8c951925324401985928035⟩,
⟨3078,0xcbb04001c20da06c032414009f04c81ac080005,36,0x2b3a3b80b2d8432112a1f2094f8b4731ea6160c2b98561f84427080488b811bc5e8cc9c993232546494c91006626dc2c9401a8ab90c5e17d05668f87322047d89d08b74⟩,
⟨74,0x2801380990358180080005,39,0x17603e905d0261c351c970131430b02d5c4478c33180c04888470f87157264403178e181b9418a06e38dc9329201285668ee30be847d89d08b741b226494c910e3f00cc4db85928035⟩,
⟨74,0x14009c04c81ac0c0040,57,0x164b2ace3d407bf1403280c474894f8e33284e5080b00140f1eda35c4317866b1b7835008ac13cc0c983728c7c98ce3124615cc1d0e1832203e0c7c20f821f40006800c804a26dc3b5477119141dc617d08fb13a116e83644c171939326464a8c929922164a00d471f8066⟩,
⟨1488,0x1a9dca487802000e106d03501920a004f81ac0c001d,23,0xe541c68cb308623774b2212d01a6a38d47130e391da4321cc8919141dc65f68c9c99323254503cb599925⟩,
⟨1496,0xd4e87802000e106f036014009f03581800aa049,16,0x17ae2f80659967c1bba34d471a8e261da4321cbed1939326464a8c928d67⟩,
⟨2191,0x4001b40a004f81ac0c00550200074032004,44,0x284e500cab489a0046009a02d90df20bb016f81710c330ba06338c490f820034000000c834423ec5df0592803509be503cb598d671c7e3db4335982e327264c8c9519253244019855c862f274217d05ba0acd⟩,
⟨3078,0x6f5c0aa04900e806c032005,12,0x738009c13b0791154e136002205be00f606d0bbe04df⟩,
⟨3579,0x1bd702e01600aa04400a0030010005,3,0x1e4401384d8⟩,
⟨3604,0x3a41920760358154080019,14,0x73985c81dc03adc7428e98304264e4c99192a324a64880330035⟩,
⟨3616,0x37ae07402c015408801d00d8064010005,3,0x136002204df⟩,
⟨2191,0xcbb840014009c03581800b4040,61,0x5cf1c4035945fb83061ce644407fc15f81c283cc09941113212463c8c518f86319e6334c690e352c8838e46198c062d0e05284478f6d281e19acb5993cc0c9815d4b778e851d306450771992432403b982fa11f627422dd0c171939326464a859280351c7e01286b38d401b226494c910066⟩,
⟨68,0x32ec100050027c0d606002e81600aa0440200074032014,34,0x70194c70f901fc871c811d00f430cc0220c06117023787711939326464a8c929922164a00d471f80661f0e0068c8811f61bba504c55c862f274217d05ba0acd⟩,
⟨3604,0xcbb038413e06b02a8100032009,29,0x11d20a64060a5c043218661f203f902de00f601e845c08de06883b88c910066164a00d47c3801a322047d855c862f274217d05ba0acd⟩,
⟨388,0x24b0fd07d82000fe07c03dc1e20e106f03681b00ba05b02c014007a,2,0xab38184⟩,
⟨388,0x32ec10006e032418a0a004f81e40d606002a8100032011,56,0x308225481312551dfc40047558ff815241720c5198f631d461b479818cf319a63487088e321556444471c811d1170237876a9821327264c8c950b25006a00687a58d650b64171c55c862f0be82b34a078e3f21245acca099925324401986b38f87322047d89d08b74⟩,
⟨68,0xcbb040018a0a004f81e40d606002d0100032014,55,0x215818d07db2ace52e05aa871a31a438d05a0019b1866061020202761c285e48bbf05f60088503c55c96b30c5e504c3598acd06883b542fa177c2f9a2c9401a8e3f1ace0068c8811f627422dd02d90ddd09b02fdcc9c9932325435942e38d401b226494c910066⟩,
⟨388,0x34df9d10cd84001bc0dc06b8314140079030015403200a,20,0x18ee0c6461996201a6a594071a0e35319a6264c2e185e2f9a64e4c99192a324a648871f8bf7⟩,
⟨388,0x34df9d108003781b80da06283041600a004f02700f206002a810003200a,28,0x18ee0c6461996201a6a594071a0e3531a26264c4a989316ba4ee09d1018427422dd0be69939326464a871f8bf72d666494c910d67⟩,
⟨411,0x32ec10006e03601760b005001e40d606002a8100032014,30,0x31b826f180c01ec619811d1c646344c4a8b5d27703b8c2fa177c327264c8c95192532442c9401a8e3f00cc0068c8811f627422dd02d905c7⟩,
⟨68,0x80036818a0b005002700f206b0300168080019,46,0x5838b0216362d74c4a98602744066c7ba16d02d9837940c216b306883b4c76a9835164a00d471f8d671bba13605fb9939326464a86b285c71a803644c92992200cc0110081001a322047d89d08b7432283b8c025088f⟩,
⟨388,0x7842000e106e036c1600a0048821c0f206b02a8100032005,35,0x52e05ac87f21f7001e8183004b0bf219ac7b6942531fa6258c221850319c6334c690ee30be85df0c171939326464a8c92992200cc2c9401a85b20b8e4f289d08b74⟩,
⟨68,0x40018a0b005002700f206b0300168080019,43,0xb4803d8cf918ee30cc96c12dc023a38d00c20432016a4f1c022177c2f9a00d471f8f870b64377426c0bf702040068c88088f23ec4e845ba19141dc60128c9c9932325435942e38d401b226494c910066⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨411,0x69081620790358100032005,17,0x87f010e22543e408b811bc0d10bd19939326464a8c92992200cc2c9401a8973⟩,
⟨2818,0x1760b104c01ac0b004001c00a0032005,22,0x41076208361f283f90acd11700d107718b742ef864e4c99192a324a64880330b25006a2320a8e08de⟩,
⟨2818,0x5882600f206b02c0100032005,26,0x43f8087258e1d8808c0b021572066c4b98acd06883b8c8fb13a116e85df0bd19939326464a8c92992200cc2c9401a85b2⟩,
⟨3604,0x8003c01600a003c81ac0d2040,24,0x16b24728a5c07f21866652043f8c771e043b8877411f627422dd0c990e7832546494c9100661d0a3a605928035⟩,
⟨3807,0x197608003c41d00e106483101600a905001ac0aa040,21,0x187a166e43eca9c91ca023a3b88c9100661f0e0068c8814b8314c63a48e08b25006a47d89d08b74⟩,
⟨3807,0x4001520a004e01e40d60690300168080019,54,0x5a004041c685e48a07977e2d661a242fb05f91bba1938137827609b0301803d81b418663b7cc6911c1159a17d0bbe1939326464a859280351c7e359c08119141dc635942d900441d6e385058105c71a803644c92992200cc0068c88088f23ec4e845ba004a⟩,
⟨4627,0x1ac9cdd092c2000e807083501a00c90620280138087030016007002100f0064022005,13,0x18d03148389888806891c72193805a843c2ef864e4c99192a⟩,
⟨5276,0x69bc1e40f107403681a00c906082c0140091044021c0c0040,13,0xfb130a062849dc10761ff02c8871c93a116e86494c910e3f⟩,
⟨3807,0x2000a004e01e40d60690300168080019,48,0x1c6806109e393c6293810bc2191213023a30cc1378856023001e83ed8edf1c283adc5668ee22ef864e4c99192a164a00d471f8d671f0e0408c8a0ee30b64011058105c71a803644c92992200cc0068c88088f23ec4e845ba004a⟩,
⟨388,0x2000db06802c014009104381e40d606002a8100032005,8,0x1c6806109e393c627422dd071f8066⟩,
⟨5282,0x32ec10007f83a01920b005001e40d606002a8100032010,20,0x31a062907178ff81c7206102178432324a359c7c3811d1c7e0068c8811f627422dd0c910066⟩,
⟨68,0x4001d00c905002700f206b0300168080019,40,0x4de484c04102de29440d10bbe0d671f0e0408c8a0ee300882c080250f741e5e2a3c6b285b20b8e172076f9821327264c8c95011d1c7e0068c8811f627422dd06a00d91324a223cc910066⟩,
⟨68,0x2000c905002700f206b0300168080019,62,0x4cb09a0157214983e087100a720610ca40059010e021008c007a08643c083ed8aab1d20531c022011d159a0d107710ee81cf03a1474c177c2f462c9401a8e3f1ace3e1c7a58b020034644044791f627422dd00250f741e5e2a3c6b285b20b8e172076f8d401b226084c9c993232546494c910066⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a0033006400c4018002f005c00b46fd802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134c9f804c009638800248048008e01180228043008403440208040 else 0x17802ec05d00b9017002dc05b00b5327602d005980b2016202c005780ae015a02b0caa00ab015402a405400a7014c029405200a301440284050009f013c027404e009b01340264ca20d820130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108020c0410080)) else (if page<4 then 0x1ec03d407a00f301e41034078995701e003bc07700ed01d803ac07500e901d0039c5558b4001cc039407200e301c4038407000df2cb6037806e80dc01b6036806c80d801ae6538ca600d601aa035006980d201a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1018002fc05f00bd else (if page<5 then 0x160404e409c0137026c04d409a0132026204c0097812e025a04b0095812a025204a00938126024a04900918120023e047808e011b0234046408c0116022a0450089811202220440087810e021a04300858c06021404240840107020c041408201030204040408000ff01fc03f407e00fb01f403e407c00f7 else 0x2f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a18141028004fc09f013d027804ec09d019b))) else (if page<9 then (if page<7 then 0x37006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a103400a080cf819e033a06700cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c4c901851a9c060c0c10181030005fc227017e02fa05f00bd817a else (if page<8 then 0x3ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f2194503c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d303a4074408e812103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9 else 0x46c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f7)) else (if page<10 then 0x4ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237 else (if page<11 then 0x56e0ad815a82b405660ac8158994d05600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c140828004fe09f813e827c04f409e413c0277 else 0x5ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8)))) else (if page<18 then (if page<15 then (if page<13 then 0x66e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f8 else (if page<14 then 0x6ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338 else 0x7720ee01db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839107200e3c1c7038d07180e2c1c5038907100e1c1c2838407060e081c0838006fe0df81be837c06f60de81bc8378)) else (if page<16 then 0x7f20fe01fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba else (if page<17 then 0x87010dc21b0435086810cc2190431086010bc217042d0fe010b02158117085410a458f0428084e10982128424084610882108420083e107820e841c0836106820c0417082c105420a041308241044208040f081c1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa else 0x8f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d067808b2116022b845608aa1150229845208a21140227844d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439))) else (if page<21 then (if page<19 then 0x97012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c2d9849209221240247848d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d0479 else (if page<20 then 0x9ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f81c904bd097812ec25d04b9 else 0xa6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f8)) else (if page<23 then (if page<22 then 0xaee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c8538 else 0xb7216e02db80441dbe16d82da85b40b6416c42d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305840b0616082c085800afe15f82be857c0af615e82bc8578) else (if page<24 then 0xbf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb2175c2eb05d50ba8174c2e905d10b9e17383b319500b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba else 0xc7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xcf219dc33b06750ce819cc2e806720ce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a else (if page<27 then 0xd701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d328c19f033d867a else 0xdf01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b9)) else (if page<29 then 0xe721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c0c38107010e001bfc37f06fd0df81bec37d06f9 else (if page<30 then 0xef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a else 0xf761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c))) else (if page<34 then (if page<32 then 0xffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc else (if page<33 then 0x107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e103a207040d881a1032206040b8816102a2050409881210222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe else 0x10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c2ca88421082210041f883e)) else (if page<36 then (if page<35 then 0x117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c449089111202238446888c111622284448888110e221844288841106653c4410881110021fc43f087d else 0x11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd) else (if page<37 then 0x127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd else 0x12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b61c104ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d)))) else (if page<44 then (if page<41 then (if page<39 then 0x137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c else (if page<40 then 0x13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be else 0x147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a28105018a02140228004ff89fe)) else (if page<42 then 0x14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e else (if page<43 then 0x157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e else 0x15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718b3115c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf))) else (if page<47 then (if page<45 then 0x166c2cd459a0b3316642cc05978b2e165a64e85960b2b16542ca45940b27164c019801a8b251c282c905918b22164252705900b1f009404884478b1d16381f483a40b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316022c0057f8afe else (if page<46 then 0x16f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af195216ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822cf859e8b3c16762ce859c0b37 else 0x17702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b79)) else (if page<49 then (if page<48 then 0x17f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb9 else 0x187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf9) else (if page<50 then 0x18f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c490bb031206238c46188a31106218c421882310061f8c3e187a30f061d8c3a else 0x196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e0b0a327464e0c9b1934326464c0c97192c325464a0c93329632486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e827b18f831ec63d0c79)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x19e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd167e32f065d8cba197232e065b8cb6 else (if page<53 then 0x1a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf5 else 0x1ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d6303a8264c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353cca48d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d35)) else (if page<55 then 0x1b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d73 else (if page<56 then 0x1be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db4 else 0x1c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42387c70f0e1d1c38386c70d0e191c30385c70b0e150284384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837e86fc8df81bee37d86fa8df4))) else (if page<60 then (if page<58 then 0x1cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e36 else (if page<59 then 0x1d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e76 else 0x1dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f0edd1db83b6c76d0ed91db03b5c76b0ed51da865207698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb6)) else (if page<61 then 0x1e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df8405c77d8efa1df23be077b8ef6 else (if page<62 then 0x1ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f35 else 0x1f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f75)))) else (if page<69 then (if page<66 then (if page<64 then 0x1fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa410647e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e4b007db0fb5 else (if page<65 then 0x206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1016202a4050809808120244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff3 else 0x20e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033)) else (if page<67 then 0x216242c085790ae215a42b085590aa2152655885410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a1073 else (if page<68 then 0x21de43b887690ec21d643a887490e821ce439887290e421c64388c9f10e121c0437c86f10dd21b8436c86d10d921b0435c86b10d5328e435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2 else 0x225c44b4896112b225444a48941127224c0e188929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f0))) else (if page<72 then (if page<70 then 0x22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f else (if page<71 then 0x235a46b08d591aa235246a08d385b0234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f else 0x23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a012388e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae)) else (if page<74 then (if page<73 then 0x245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b1215242804cc90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed else 0x24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495459c925424a649489289250249e4938926924c32a6492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d) else (if page<75 then 0x25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b else 0x25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec else (if page<78 then 0x26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d440c31350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c else 0x27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b)) else (if page<80 then 0x27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab else (if page<81 then 0x285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb else 0x28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b))) else (if page<85 then (if page<83 then 0x295852aca5514a92950529ca5314a52948528ca5094a0293e5278a4e949b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b else (if page<84 then 0x29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad else 0x2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed)) else (if page<87 then (if page<86 then 0x2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d else 0x2b4e5698ad295a42b465688ad095a02b3e5678ace993c32865670acd994232825668acc95982b2e5658aca95942b265648ac89590327a563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d) else (if page<88 then 0x2bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a8 else 0x2c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e8)))) else (if page<95 then (if page<92 then (if page<90 then 0x2cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb85968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b149628 else (if page<91 then 0x2d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb351669 else 0x2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b52d685accb5916b12d605abcb5716ad2d585aacb5516a9)) else (if page<93 then 0x2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea else (if page<94 then 0x2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a else 0x2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a))) else (if page<98 then (if page<96 then 0x2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa else (if page<97 then 0x305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea else 0x30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a)) else (if page<100 then (if page<99 then 0x315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a else 0x31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa) else (if page<101 then 0x325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb else 0x64e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 15, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6479) : wantedMask i=outRhs i := by
  by_cases hh51 : i<3264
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
    · by_cases hh38 : i<2432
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
          · by_cases hh36 : i<2304
            · by_cases hh35 : i<2240
              · have h := outPg2176 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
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
      · by_cases hh44 : i<2816
        · by_cases hh41 : i<2624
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
        · by_cases hh47 : i<3008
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
          · by_cases hh49 : i<3136
            · by_cases hh48 : i<3072
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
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
  · by_cases hh76 : i<4864
    · by_cases hh63 : i<4032
      · by_cases hh57 : i<3648
        · by_cases hh54 : i<3456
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
        · by_cases hh60 : i<3840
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
      · by_cases hh69 : i<4416
        · by_cases hh66 : i<4224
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
        · by_cases hh72 : i<4608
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
          · by_cases hh74 : i<4736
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
              · have h := outPg4800 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
    · by_cases hh89 : i<5696
      · by_cases hh82 : i<5248
        · by_cases hh79 : i<5056
          · by_cases hh77 : i<4928
            · have h := outPg4864 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases hh78 : i<4992
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg4992 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
          · by_cases hh80 : i<5120
            · have h := outPg5056 ⟨i-5056,by omega⟩
              rw [show 5056+(i-5056)=i by omega] at h
              exact h
            · by_cases hh81 : i<5184
              · have h := outPg5120 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := outPg5184 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
        · by_cases hh85 : i<5440
          · by_cases hh83 : i<5312
            · have h := outPg5248 ⟨i-5248,by omega⟩
              rw [show 5248+(i-5248)=i by omega] at h
              exact h
            · by_cases hh84 : i<5376
              · have h := outPg5312 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := outPg5376 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
          · by_cases hh87 : i<5568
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
              · have h := outPg5632 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
      · by_cases hh95 : i<6080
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
        · by_cases hh98 : i<6272
          · by_cases hh96 : i<6144
            · have h := outPg6080 ⟨i-6080,by omega⟩
              rw [show 6080+(i-6080)=i by omega] at h
              exact h
            · by_cases hh97 : i<6208
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
          · by_cases hh100 : i<6400
            · by_cases hh99 : i<6336
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases hh101 : i<6464
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6458, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank48076) j)) : ∀ i<6479, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
