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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x32dc01c0160a10010e070303c520020518031d0704041802951c0341531d040309042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a010703bc042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050436fb010803b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,507) else (if page<2 then (0x39d300c03240502328c08670303202002021c0102300103101002020c0102380103180103080802020404020132a77c0460070950070232d35720030732d367104039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040701990f09030735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c0300f031e050230a102bb01801f10410603318a018040200404318a01800206018802ff31a4020460411f1809032d02a530e62f100839600804019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070204872f8503f60c11140b070301c0201807040302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090201e01807030e050204872f8503b3231d1430070303c4041c1904032f9902891f09030520100f0a27130425100c100230e002cb20510f07290703018732ff38019f09110e082109042f8501eb04400c307f0901030420100d0402e933b40c022c300f0a07020e0b041c0f11030d0f0903050900,585) else (0x1e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f853603c01e0e100603028f2d33c60c0401a10604378a09200304180d04081d0b060301c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080333fc6122030503c0042510040331863b040801991c0c070301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c0502380102202002021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c01032f8502b301e11e040404872f8503d1093908071008090301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f050201c0200f10030c06025b019d329b7c1118060301c020180708070507013c04050300,537))) else (if page<4 then (0x30b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090201e10a0c083c050233d16122030333fc610310040433fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007020f205e2b040310580e130f05042f08022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050233fb300801c7040301af08093f040301e333c620205009112e080331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af110205338c02d3080185040602d30870150338060402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060236ff010806190504019d5b30e672020c2f180f0a100b032d30d002bb2f10080199070533b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c41030c0c050700,573) else (if page<5 then (0x191f0e131805032e2d33af01803e061427080201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e12022f8502b301b7092f050336d7071110012e06032d33fb01b73018050333ac097603020211070301c0011f010e050336a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a20030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b702052f85028b02160201a61a2511090504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040401c02117030436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150f050c00,597) else (0x31b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da2503350403601f03060b0c21070332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f0403338450204709172807023391380e2b2714050700,578)))) else (if page<9 then (if page<7 then (0x18010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c06035b34d60702077e0a20080231865b20083d1b060231865b200838061a0702318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050101b501b5019d2f8502f2413828080232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201b43293441b1205022f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f16011013e0602028f2d01f9308601db21071c20082c0b0232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a201914304042f8503b31f0e1302010c2009021f01402830050332f003a641071424060331b87a064017050301b728081804023485120807110f24050800,621) else (if page<8 then (0x1c02502180819060101c0201807040201b7291b04040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c070202860332060705040291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f5c060102b343020402db1b3d41040201b632fc2040180f13070202f63d380952050102ba33bd145324050202a7319510085e050301f931a508302e16060233a3045d0a0c5006015b30fc02d2110e423e064f090132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050235a9083860040333a34c030c1018060201b52d33d0040194050401e12d33f25a1c090f070201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101040050400,602) else (0x1001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c061606010504060919060e00,387))) else (if page<10 then (0x1c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920030501d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f080201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f12070700,538) else (if page<11 then (0x33ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e09035b34ab0801c0040433df01dd020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d201806022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a8100a0e050332d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e49060180221807050c080a00,583) else (0x2020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721060101c0300807031e060132934030080c05022d33a95001a80711100f20051c080c00,462))))) else (if page<18 then (if page<15 then (if page<13 then (0x3860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a011b028301ce120b05030c080401e0130507052b06025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103010090400,499) else (if page<14 then (0x3982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331861f1c04019c21060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b0200,448) else (0x35ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c0309180c0700,424))) else (if page<16 then (0x31b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e01110e0700,406) else (if page<17 then (0x18d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012f8502d91108090719101909022eea1b01bb0196193128017709012eef03aa081376050131d0071107090107073f090301e302d130f60721010e29162a500b012eef03aa083e4b050102e930a302ea090f031610082d13480c012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060132f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041156f0408100800,574) else (0x10021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f09013709022f8501eb0180601f0903062f090233946d13601f03152908022e01b501f72f8501db30480801852a210b022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030101c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f0905110700,493)))) else (if page<21 then (if page<19 then (0x36e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133914622092f050133c401032e3380061277050233cd010333ae4f020333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a96707092005011b01db01ff060338060201f00f05051e1906024330b70180403f0a071f080140021e110400,460) else (if page<20 then (0x36fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b0133ef0140410311270702038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b010209140d00,441) else (0x1b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b0109160800,446))) else (if page<23 then (if page<22 then (0x328a010231e101022d31df020230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a73831030202ea40092d2b2806012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f060170300,526) else (0x34b3770f13160502028f01cb2f8502e2415f0828080132be0e0377390502372904230e0b06046004230e0209061a27090132f9033047201b25070132ac01b0103f03020221080133ae06126f0402400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101c1010501c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a200189180600,515)) else (if page<24 then (0x31df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020434d43503091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d77908070907410801028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d4516e030333e767020432f5304f1f040335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030130a17201e8093f2246070201ff061220040234c2087803030851271f28190600,410) else (0x31b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc7d02011b0600,422)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x2ef202d303130a031308165208120c0101c03f020501fe0105040810060134ae03100f0401039023084f20031e07000180010102d42ee901e01f07060b2901340b430c012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311101c0600,487) else (if page<27 then (0x19d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701308501f601f1182711070504200a000180010132e102cc01850e4c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e0105043806012f30a36b01e01f09380f260b0b370c0101e01f020501fe0105040830060133ac067d1f1e0500,522) else (0x180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac01804708350503432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c4738110502019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f200800,606))) else (if page<29 then (0x2eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e601800f0838111f0901370a010180601f03020c060201eb01e01f060b050203d92f8502b21b021c601f0909030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010730200900,426) else (if page<30 then (0x39d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032004020202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef02f0435720210600,452) else (0x2020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00804032120240700,357)))) else (if page<34 then (if page<32 then (0x32ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030333ad070946040233c601033398010332a901030390133d03022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c21270800,479) else (if page<33 then (0x35a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911080a1e60280900,447) else (0x34dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f0701039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721170a0e290800,438))) else (if page<36 then (if page<35 then (0x31bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d050234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d7030301e333cf080187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d901870840290500,410) else (0x2e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e0600,499)) else (if page<37 then (0xe161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c601053291183730040330fe038b181027280807080232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230e101a857060a20060201ff030607110f060201f70806220811300700,537) else (0x36d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010333ae01042eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a0601018901b433ad211010070e030707290c0102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac350505174817100801038b18181f310f06010180010340020e310400,459))))) else (if page<44 then (if page<41 then (if page<39 then (0x1c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b71829060121060331f202b8070a310707130f090201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b020711270302050707220903071127090107070a090f470a0c0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e1d0309320800,540) else (if page<40 then (0x7132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a070709011851360e00,528) else (0x35aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a370700,545))) else (if page<42 then (0x1e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f370800,516) else (if page<43 then (0x1fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490710055b080231e03709180851063a08000180010171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b801800806331f380700,491) else (0x6080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f050101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040e0f040201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc03111304190601019e2f854601c518186810084f050b0136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c23033b0e00,508)))) else (if page<47 then (if page<45 then (0x7029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c021f031d0a07100111070902019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006013483010232e501023291552b0301104010270e022907012ed44302b348282021070133d01107060317071a02033b0b020110071104091f090f08030e100f0a090332fd01090e0a070811100f0901270d0201ff03020418050201ff03020c10050204032e0b20050120760f1c040130f76004310b061a0701039a0206010508040408040a0205650214040101cc2fb601c026021c1c072e220a02051b6d091111094008000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d3e0800,576) else (if page<46 then (0x31a831080199040301f90611110e050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3003060c1c080c05020218080201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f06030815060202d0071909080f065b080133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012901fc03040503090c1b070a08080c540f012f851a02b13f09270602019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a240702080b1b0a025d01c0112e090810164a400a00,547) else (0x35b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a0f060203d930d901800801990e08410800,556))) else (if page<49 then (if page<48 then (0x18060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a361030410a00,375) else (0x20204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f06011c184815150e060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a7080642570703180103080103020602470400,428)) else (if page<50 then (0x2d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f801061111050201f80712060a050220010308020e03013680361c0d040131bd01e01f03063801340b0b0a0220010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c04031010020210010308080803012001031002060301200103100404490400,369) else (0x181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d10302180386662e040130e21b02fa40261f060132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010101b501b430a303a3102d22070103d931e101870302019d31d9503f04025b01b333c6221d050235d31020490400,536))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x31f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210010333db18090f0304031c0a100a02700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b14c0600,438) else (if page<53 then (0x30b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af10041438404e0800,352) else (0x349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e01011010020135aa103056040301ff040e0a0c05011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b0103120601039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0233f403041807020b1102030a1023240e0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180510200,389))) else (if page<55 then (0x1800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01804808100f1003060b012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d1041040107010441010310311f03022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900,394) else (if page<56 then (0x30fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060101fe01090b0d5e06000180010104021e0301040802020206180301181b02d1018d040204100202020e100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a0600,392) else (0x1e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b0708210702030319090305141c080206070a0705040818180902010e09070908011f080302cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c240802031c090305032d070301e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c80110300402031c0501031c1c0502390a01338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070230f61f0502020f0f0a10050a0b0208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010f0907090308130a10162a0b011f0302043807030e2809011801c80f090709030c2909030711070903050711180903180705040807190709190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0803030d0f0702030c0d0209110502080a0f021f050c010e0a170111070a025b319702c80e113806041f050202081606081f090308130a10050a0901270c0134c20103135a020231ba1f0504083f070426090135ab0d12090803111c241c600b00,665)))) else (if page<60 then (if page<58 then (0x34bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b0804020206020204041803012801020712160302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060230e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159600300,349) else (if page<59 then (0x19d31d93003032e01e033ac28203f060132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d02640400,380) else (0x1b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b030110010108010135ea044408060501040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f690700,383))) else (if page<61 then (0x30f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102025b01032d34df02025b010334b301025b34b1020201e333d70180030101e333ce1079040132eb0e122049080601018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf08780602700600,417) else (if page<62 then (0x35ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c40080134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d23780b00,493) else (0x287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d02260401028f2eef02cb07111f2023080101c0300807040201c038060121050102cb26190908101a070103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039301020a2011070711080604090101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f0200,506))))) else (if page<69 then (if page<66 then (if page<64 then (0x1e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac07180238050401c0013703042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f09081006042f8502d911090f1907090f090302ca4603071001030b0803308d02d70a2010050a090101870a00,542) else (if page<65 then (0x38010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f070302d90107028908300708050507010401010e010910080304050a0a260b0231e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b02090709030c1907031c090202c9100f11080710070333c907210f110117070434a3070718022f09070f09027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e010080304410101870900,464) else (0x7050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c001370304081c0c190404018801b60a300807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a02510291100f30050301af121f030431d0281703070717070302ac210137040402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f070307110604100f3803051220060106050301d70a1a04040302d90804200c04060402ca460307110505019401c0042c010303070302b81f021e040602b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c030c11100309030a01870a00,538))) else (if page<67 then (0x2b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c938020502b3013903061001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a07070302ac070711090f0b0601210a0201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401b7180821040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e0190605330a01870700,458) else (if page<68 then (0xa0e020807120604070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e23060202a7082d09010502010909022d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a1805021a02b118270908070a080201c0350a050c050302af2d11010907060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a201370717071201870900,494) else (0x2d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0134a307050218021e0a071f0a0201a7013711031c0602318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060107110709010818070202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f08024f01b0220e12050301b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208070504110707020b041907032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c110304030c09030920040808032d32f901df030531c401b60a1f1207072201870900,515)))) else (if page<72 then (if page<70 then (0x1a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d1120703021329080331d501b3019f4104042f8501a201b007182206042f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040b030601880900,592) else (if page<71 then (0x80403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072101880700,445) else (0x1c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e02040705021a040534a3070718020f060407240c030402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b3370920040213029d0e01091b130a1f0902319802c927181807018a0700,488))) else (if page<74 then (if page<73 then (0x40c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031100f06018b0700,443) else (0x201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2003050183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d0101c0031d030d0f0602141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100c04018d0400,386)) else (if page<75 then (0x40010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f070232900104101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c0301200802020404080301202002018f0400,428) else (0x2b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e31003050719100f01910a00,397)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x2b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd3804060e1001940700,439) else (if page<78 then (0x21e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e030809012f8502d208190f1811070801400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7180601113001960700,418) else (0x1fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010333ef010401b53393020402af1801100402020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d201e01990700,387))) else (if page<80 then (0x200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c042908021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc0309034103090702019b0b00,431) else (if page<81 then (0x8081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc03032538019d0600,466) else (0x440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a10400,357)))) else (if page<85 then (if page<83 then (0x201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0803010605020a010315090e120b0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb0101500101084001a50300,417) else (if page<84 then (0x1001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a0e01a90700,433) else (0x1f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c0702030c0913080408110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a03341001ac0700,406))) else (if page<87 then (if page<86 then (0x32a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f1901b00900,435) else (0x1a907070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f8030601e1010601c10702055b31cf01f80106110e0703019907070a07070220080101e331cf01f80711050402b007070a10011f070102b00711030502b007070a0707041e080101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d070132ab01f807070a10060201f906051309050202b0010631d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101fb04030e27050201ff05011b1d050202041805011a060232ab01ff070a0709060301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a0140010302040401b70400,515)) else (if page<88 then (0x40c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b021809011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c07072201b80800,462) else (0x1001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102103001bf0400,374))))) else (if page<95 then (if page<92 then (if page<90 then (0x1e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020234a7010433d001045b33ce1f030302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c60800,321) else (if page<91 then (0x2021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8102001c90500,343) else (0x1c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e030110041c01d10400,345))) else (if page<93 then (0xe010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e0201db0300,338) else (if page<94 then (0x1f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020801e70400,316) else (0x1e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f702910200,276)))) else (if page<98 then (if page<96 then (0x1b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b70200,278) else (if page<97 then (0x18c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b702d90200,280) else (0x18101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f02fd0200,278))) else (if page<100 then (if page<99 then (0x5901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e0101018901010185039f0200,231) else (0x2603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016203cb0200,218)) else (if page<101 then (0x5901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012903f70200,254) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f20200,72)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6479 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6479, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨802,0x10005002700f206b0300168080019,35,0xc882a004e0021806ec61c85bc0b9c16ec2e685b71ae40d3077017922fc660dcca71947327e352c6ce993a326e2cb8085801a324a2c8490493b616f664a47768b23⟩,
⟨1177,0x668c2000a003c01ac0c005a02c012408003800e0064028008,37,0x7200932639c2050c4f2f505090bca0aba1bfc5b2834805fc0c7a17fc13c027f159c3bb42fd13b616f65e48ca719471c9235d06a58d9d2b883d3cc9f993a326e2cb85960b2d⟩,
⟨1467,0x35921e008003e41c20dc0680280136060,4,0x27b85bc471f0e3c⟩,
⟨1468,0xff03e41c20db06882a41400740358100078036,27,0x3c50786958f15d65ae84d10b5827be4f70b830edc1dc03bb477913b616f6651c741193f327464dc5970e8f1d442cb059689e1⟩,
⟨1468,0x11804001b80a905001e00e806b0300100078036,20,0x298e37f82de05bb32386428c7393b616f63924ae20b2c165a53cc7a7993f327464dc5970eec⟩,
⟨1177,0x2000a004e01ac0c005a02c0124080019,47,0x2ae83e6143b23a662b02de14f31bd21fd027005b10b502aa454f04990ca8045003d81bb159c22ec4708eec0bf46538ca38d4b1b3a042c00d1925164248249db0b7b32523bb459195c41e9e0c88c9f993a326e2cb85960b2d⟩,
⟨1468,0x6b241f20e8070836c1b00c105d02800c0040,4,0x165250a09db0b7b⟩,
⟨1468,0x359223108003e41d00e106c03501a00c105002700c0040,10,0x71813b72b6816f0a1d98ac30ee4ed85bd95c4⟩,
⟨1468,0x10007c832414009c03581800b4040,25,0x16ca1c5456bcc7385bc2ce23ba80ec8eec1c9235d06a58d9d327464dc597001a324a2c8490493b616f657105960b2d⟩,
⟨802,0x80028013806b0300168080019,12,0x932171061c85bc1e9e0c88c9f8d4b1b3a64e8c9b8b2e⟩,
⟨1177,0x69bc49610007e83781b80c1050027c0f0060,20,0x27945438a1e1417322462b0c7198e231ce38fcae20dfe1e9e4ed8c9f993a326e3924a1415ee⟩,
⟨1468,0xd2165d83c210007e83e01c20b8050027c0d6040,28,0x8724b4007193ca11301f30a1e141731586388c7388bb11c25ee4ca71947327e64e8c9b8b2e0034649490493b616f657b85960b2d⟩,
⟨6479,0xcbb07802000de06e033414007903581800aa040,17,0xec037610e461c8dbf25d4076471f8e3e326e3924597001a324a48249db0b7b⟩,
⟨802,0x40014009c03581800b4040,57,0x10901dd2506ca8c0f5b2bcc579cae499123216620c2de18e331c4639cca78f56093257b884f94242d3c3de0b6501500ce250a055d054f0af215ec191001a1f2464945908d741a962b3877019291dda48249db0b7b1b3a6110ca71947327e64e8c9b8b2c165a39245970b23⟩,
⟨1177,0x3e017e09f0358178080037,16,0x14982c0ca0d8b1c1dd864e4c9a8ef0328c651cc9f993a326e2cb85960b2d⟩,
⟨2849,0x7f03f419e08003f81e80e105e028013e079035816c080037,46,0x8480ee9213e5090a8f16df2bd6579c7848f781e1e3d503180a4c1eb63dfc76e8ee01dd864e4c9a8ef0328c612cca71947327e64e8c9b8b2e165a375455d0635159c3e48c928dd61dda48249db04991eac18bc2fd0b7b⟩,
⟨6479,0x65d84cc09f04781ac0bc040,19,0x128c64e83d31a085a9421c903b20680fe47478ee0191e64dc5970f92324a48249db0b7b⟩,
⟨2849,0x2000b9050027c0f206b030016c080019,58,0x6a001d51c7a38fc6df96ca0106427c2a0926a329e50a459098e63224642cc3f18ab3150629c5b184990fbc2688abd14cb2af85724ae1834c2f245fc0ca71947327e64e8c9b8b2c165a39245970dd50c5e3e487ab05b702802ae831a85fa159c0068c928dd61dda48249db0b7b⟩,
⟨6479,0xf004001c20de06a8340140060,3,0x5b4c71e8e3e⟩,
⟨469,0x34de1e008003781b40a004f825c10e06b03000e0032005,19,0x30e408616661b7e38fc0ea8d40329e5b2884f85412f245fc0ca71947327e64e8c9b8e49⟩,
⟨6480,0xcbb04001fe0da050027c0f206b0300178080019,45,0x11f21e1230e465e84a7093a128c1e98d04087240ec81a03f924d40754c73187e315862acc538b632852506c7478c8f1dd864fcc9d193716582cb47248b2e1f2416dc0a00aba0c6a17e8567001a324a48249db0b7b⟩,
⟨6481,0x6a772ec09f047821c0a2049,5,0x49d1a0810e481d9034⟩,
⟨6482,0xcf03e01c20de050027c12c08e04381ac0bc040,12,0x9322688934103316582cb455d0635276c17e85bd8ace⟩,
⟨469,0x32ec1e008003781b40a004f81e40d606002f0144080019,32,0x16c61264c5589a231042cd8ca91951187259b071e81d5327464dc5960b2d1c922cb87c90f560b6e050055d06350bf42b3800d192524124ed85bd8d40⟩,
⟨6483,0x37560fc03f81e40d605c,3,0x3d506ec8f78⟩,
⟨469,0x100050027c0f206b030016c080019,52,0x7a640ec1fc995203aa427ca120d522bc43d6cc89190b30fc62a0c5394350b7857b8ca98f7f32a02c840a00f561d1e3b806478d9d328e64fcc9d193716582cb47248b2e1baa35ac317062f157418d42fd0ace1f240068c928dd61dda48249db0b7b⟩,
⟨1468,0x69bc13e08f04381ac0bc050,5,0x3d320760fe47478c8f⟩,
⟨2849,0x353a0cc03581700a0005,7,0x74065e97f0329c651cc9f993a⟩,
⟨6480,0x7802000fe07e83e41c20dc06d03601820a004f81e80c0040,15,0x58547ad9912321662a0c538b68279038fc31a93b60bf42decae215ee⟩,
⟨6480,0x3c010007f03f41f20da06c028013e06b0300170080005,13,0xd40164238c0b4f16d732a03b80c9d193716582cb47248b2e⟩,
⟨6482,0x2000f907883841b40d805d02800d6040,21,0x15ba2be2641ca1b8b5d2e96226045d88e11dd83bc85bd993f327464dc5970aba159c57105960b2d⟩,
⟨6484,0x6a743c010007083781b00a003581800b8005,5,0xb212d26350071e8e3f⟩,
⟨6480,0xf004001f20da06c028013e06b0300170080005,21,0xdd91e286540a149954328e3c34ca90635276c17e85bd8e491de43a08c9f993a326e2cb87478ea2⟩,
⟨469,0x2000a004e01ac0c0040,53,0x5940e4050d44bb80860fbc53c476098ac2b686388c7399501e1a6548ae20dfe1e9e075400d19250c6a37582b5062e1ba635ac6ea8322159c0d307768eec1de417e890493b616f63a087478ea22f245ee4ca71947327e64e8c9b8b2c165a39245970b23⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨469,0xa004e01ac0c0040,69,0xb82cd810e48c40fc61fd84094891013f2032532cb52801a1f241fd064e992511043b044f0965c197a19482a78a91147a2a7861c8ccd0ce235945758b1d1a963cd43170f781cfa2c88b0c16162c2e3e140ea8b231c923a3c7510edc1dc03bb0c948eed0bf448249db0b7b1b3a5e48c1b9844329c651cc9f993a326e2cb85960b2d⟩,
⟨802,0x36c13808003f81e40e206b03081600aa040,29,0x706192e34c82a004b3152807482db84e7003215e43af8fab28503b807769792302660dcca71947327e64e8c9b8b2e1cd82dec72c0d72⟩,
⟨2845,0x7f03e01e00a004001ac0c205802a8100032005,47,0x2c705820b5e192e4770a6589e10fe829304410a9414ea04fc2db8eec327264d47781209276c2decca31837309657b86bb0d9d165839607bf8e5130543c347790e8203a435c873e8e8f1d442cb4ca71947327e64e8c9b8b2e⟩,
⟨2851,0x1a4207f03e01e00a004f82000d606102c0154080038,42,0x5af141823b8532c4d107cc0fe829304410a9414ea22ec4708eec327264d47781209276c2decca318372bdc35d86ce8b2c1ae4394473e982a329c651c7868ef21d0464fcc9d1937165c3a3c7510b2d⟩,
⟨802,0x3f81f00f0050027010006b02c0154080005,53,0x1056204a1d5c3e607f406ca21205560a9e16460290270066f1574153c2bc856e0af62c740ed010b159c22ec4708eec32523bb490493b62f3e2cb07360b7b1cb035c8728982a329c0c887bf99471cfa2cb47868ef21d0464fcc9d1937165c3a3c75101d5⟩,
⟨802,0x2020a004e01ac0b4040,40,0x46a1d802db84e7324a15b800d000000320c886d38e7d1cb0587cb0e8f0d1aec35bc7c2834c1dda3bc890493b616f63a087478ea22f246538ca3993f16582cb40ea8d4b1b3a64e8c9b8b2e⟩,
⟨2851,0x2000f005001e40d606102c0154080019,28,0x1f4c0064a5614ae027e1fd0595888214ea16dc7768b7b306e6538ca38b2c165a396072a0f0d1de43a08c9f993a326e2cb87478ea2⟩,
⟨2859,0xd2104001e00a003c81ac0d2040,11,0x1f30595888211762384c9f993a326e2cb85960b2d⟩,
⟨2851,0x8003c014007903581840b4040,34,0x4f08d3213d6349454c0b2b157415ec5918e541cb03c345670edc1dba3b807768ef21d043a3c751182a329c651cc9f8e6c16f6369c6b90d4b1b3a64e8c9b8b2e⟩,
⟨6480,0x2801380790358168080039,43,0x138033781bb0a9e006461c90b61f184770c5498a716be52e43fa05b710902ab02778eec32523bb490493b616f6369c6b915ee1ef035b8c22194e1a963674ca3993f327464dc5970b2c165a2c8c19101d5⟩,
⟨6485,0xa004e02601000790358168080018,59,0x2930a0d89a216c62d6cc5618fe2a96597461c81bb09c05a8844c066f02a00420a1400191574153c2bc856e0af62b3845d88e11dd864a47769939326a3bc05bd994616582cb47ab0f781adc611059183221528369c6b90ec114ea6540c1b994e328e64fc0ea8d4b1b3a64e8c9b8b2e⟩,
⟨6486,0x8003f41e20e0058028013207903581a40aa040,31,0x5974aa58c392d4421640ed07de003263f085b0f8c315462a4c538b5f159c3bb090493b616f66538ca3993f327464dc59715ee1d824e0c5960b2d⟩,
⟨6486,0x4001fa0f1070028013207903581a40aa040,37,0x101622ce5974c3701da186830e4c5618a900322164a1d8fa60fbc2ae8b83150d2a5052e444c195627062b3845d88e11dda3bb05bd994e328e64fcc9d1937165c2cb05968ec1⟩,
⟨319,0x7882c41300790358160080019,9,0xfa600325434a94013f1dda2dec5960b2d⟩,
⟨6487,0x9803581840b004001c0064028004,17,0x760324a08d400d000006983bb490493b616f65e48ca71947327e64e8c9b8b2e⟩,
⟨6488,0x10007e83c419a0b005002600f206b0348184080021,23,0x216461c87de20ac474cc330f9231fc649496b075f0ec01d743ab8ace1dda48249db0b7b165c2cb05968ec1⟩,
⟨6485,0x28013808003c81ac0b4040,42,0x8ee0b5f1872532c03d87f404fe0484cac01da32ae04fc273995532ac29d47761209276c5e48c1b8e6c16f6369caf70f781adc6110ca70d4b1b3a651cc9f993a326e2cb85960b2d16460c880ea9950⟩,
⟨6489,0x8002f01600a003581600800380100064028005,21,0x11dc16be30e4a65807b0fe809fc0908eec24124ed85bd9792329c651cc9f993a326e2cb85960b2d⟩,
⟨6488,0x2000a004081e40d606102d0100070019,48,0xa66267813884ce0c8860b404001660b9c5e5cbca84e032b0160c3a7058732b20768cab813f09ce179856708bb1d4417e8bc918371cd82dec6d38d722bdc3de06b71844329c352c6ce9947327e64e8c9b8b2e16582cb45918e5a⟩,
⟨6488,0x28013809803c81ac0b4040,47,0x30e48f901bb3158629c2700b63113019bc0a801082836006455d054f0af215b82bd8ace1176238477619291dda48249db0b7b329c2cb05968da71ae4352c6ce8b231efe3968ca3993f327464dc597195832aa654019101d5⟩,
⟨6490,0xd37892c46021d08003c81e20cd05801a00aa04501c00a4048005,14,0x8f9095718720acc0dd808024124ed8bdc994e328e64fcc9d1937⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6485,0x5802801380790358168080005,62,0x2de1269276e4f3cb4e8ddd1a5837a4270195a213a5b289ef01650fbc644885b0f8c30e461f8c5618a83152629c5af8ace11c23bb090493b61ae8369c6b915ee32a03dfc72d195527062cb0596995632b00428b5101da1cd82dec59183221ef035b80ea9844329c352c6ce9947327e64e8c9b8b2e⟩,
⟨3438,0x2801380790358168080005,34,0x21c80d61dce1f78a86952829724ad04bb9955159c3bb4bdc8b2c165a6540cab195816463de06b71844329c651cc9f83221a963674c9d1937165c39b00ea8b7b⟩,
⟨3438,0x14009c03c81ac0b4040,20,0x287647d8c540fa21f203e347d580191adc4e0ccac0b231dda48249db0b7b16582cb40ea8322⟩,
⟨4788,0x8003e41d00d404c82180d6040,16,0x2b5e4e88b650f911f563bb47761209276c2decc9d1937165c57105960b2d⟩,
⟨6480,0x10007c83c41b40d405002640d6040,26,0x44c0b5f15744c88a1d91c72b6656bc9d116ca159c22ec4708eec24124ed85bd95c416582cb4ba58ef2327e64e8c9b8b2e⟩,
⟨6480,0x10007c83c414009903581840aa040,50,0xdd8c3909c44e506df95bc320e62a4a188af71efe2b946b98e5c1ad83de06bb0b67113018dc9ef93db2e0c65400850019256822ec4708edc1dc03bb42fd13b61b3a6110ca719471cd82dec6ba15c416582cb4ba58ef2327e64e8c9b8b2e⟩,
⟨6485,0x3c41b60a004e01ac0b4040,43,0x2a7813f8ae5010035cc6b604e21ef017482738b67003215e431b93df27b61d7c7d594281db83b8077685fa276c2decbc91844329c651cae20b2c165a65407a78d6e327e0c886a58d9d327464dc59701d5⟩,
⟨6488,0x34de1c807c83c41d00d7066821c0aa045,7,0x4480b2e9669187206ec5ff0019⟩,
⟨6490,0x1a6f0e404001f20f1074035c1820ba050021c0e806102c0154080014,19,0x57985b296a22ed657b87bc0de909c41380cac0cbd03a46538ca3993f327464dcae20019⟩,
⟨6491,0x7e02000f907a03a01ae0b8,3,0x5b90ae095ba⟩,
⟨6490,0x3c41740a004e01ac0b4040,40,0x2b6636fc5af995a2be23ce4cad810b320e62e400c8b5d1f44226055d0ace11762384c948eed16f657105960b2d2e963bc8ca80f4f1adc64fc19101d52d9465546ba0d4b1b3a64e8c9b8b2e⟩,
⟨6480,0x1e20a004e01ac0b4040,47,0x5204875195b0fa21fd0c83989202420064c5485d21f4c232ca1d857b0eba5448a97995a2d946554ca8174b117623847768ef224124ed85bd9792329c651c0ea8d741a96367419115c41e9e35b8c9f993a326e2cb85960b2d⟩,
⟨6485,0x1a6f07e01c40d6061,8,0x1caa3de06bb0d9d328e64fcc9d1937⟩,
⟨6490,0x7e42000fd07a03681820b805002700f4040,19,0x57ac7ad951128364f289db8b6816be50ecc89190b315861dcc83190532144ed85bd95ee⟩,
⟨802,0x1b40a004e01ac0b4040,50,0xdd801905b83e8862302eb12ee1f786db8c39124e53cc7750ec132b66568b650ace06983b807768eec16f65f8cc15194e328e35d06a58d9d064457105960b2d1cb05daccaa8f0d32a03bc87410e8f1d4407547a78d6e327e64e8c9b8b2e⟩,
⟨802,0xa004e01ac0b4040,35,0x4842e900190af21f783af8fab28502d6019119551cb03c34ca80f4f1adc2b387768ef224124ed85bd8e821d1e3a88bc9194e328e64fcc9d1937165c2cb059681d5⟩,
⟨3438,0xfd07c83a414009f048821c0e206b0308160080038014805c010005,51,0x424077494222836497c7bf92e930ca61f872b16a53156629c6928c9d16be0198623053112ee01d061c805a124e3ba87608edc1dba3b80bdc97e330546538ca3993f327464dc5970aba0c6a4ed82fd0b7b159c5710af7161d16582cb42a09034⟩,
⟨3438,0xfc03f41f20da050027c10e07103581840b805802000a4032005,48,0x2d425798b9599162e861c807bf89771cac2c841960d2510b0311861c93d92cde5704b08195b1adc1d5c09080830b5001e81a60edc1dba3bb490493b616f65e48c15194e328e64fcc9d1937165c5710af7161d16582cb4bb58e58⟩,
⟨4325,0x3f00fd07c836814009f04381ac080028,33,0xf5b221258549ec991032b62d745ab94e121ca53cc3e607f4117623847700eec327e64e8c9b8b2e157418d49db05fa16f62b38ae215ee2c3a2cb0596976b⟩,
⟨3438,0x3f00fd07c828013e07103581840b6040,27,0x3ba8add0db71b7e35b82b50e58327464dc597062e0bf40068ae2161d16582cb4bb590e51f2464946eb0eed24124ed85bd8dd5⟩,
⟨2890,0x1fa0f905002700d6040,44,0x16944c909ec96ca16ba5840cad889816ca5d2c7848d6e11124394cad176b2c3a57b845d88e11dc03bc8c9f993a326e2cb80ea8dd5157418d46e985fa159c3e48c928dd606443bb490493b616f657105960b2d⟩,
⟨3438,0x23010e83c41d00ba04c02040d606102e0100042005,19,0x2c848e087470eae3bb47761209276c2decc9b8b2e1f0a226045d8b2c15742b384708b2d⟩,
⟨2890,0xf905002700d6040,64,0x13c2312012907051adc01ec2b50c391eb44e886df966d321656ccc5618a716c6506c44c174b1efe3c2472e0f8532aa3de06bb0b4a2b8822ec470834c1dc03bb07790d9d2f24604cca71947327e64e8c9b8b2e16582cb473601d51baa18b83178aba0c6a374c2fd0ace003464946eb03221dda48249db0b7b⟩,
⟨4325,0x1a6f07e01e40d6061,8,0x1cb23de06bb0d9d328e64fcc9d1937⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨6480,0x3fc1fa0f1074028013e08704081ac0c205e02e0160080005,38,0x934909b2c1635b859087030b783500aa70eec30266538ca3993f327464dc5970e6c315462b0c3f18a7322462a05b1941b113022ec5960aba0c6a4ed82fd0b7b159c23845968f85⟩,
⟨6480,0x65d814009f04081e40d606102f01700a8040,55,0x16f0ca89267213e3548b05807405d61f7861c94ec1d343b04ca8191230fc62b0c5418a716c6506c44c0f7f1e1239686d88e541f0a22ec470834c1d443bb07790d9d2fc66538ca3993f327464dc5960b2d157418d42fd0ace1f240068c929209276c2dec8728b2e⟩,
⟨6481,0x7883a410007903581840b6040,37,0xd06193a3108033062c05d6062862f87de187253b874d0ec1159c0d307510ee01dd83bc82fd17e330266538ca3993f327464dc5970b2d1cd80068c928dd61dda48249db0b7b⟩,
⟨6490,0x34de0fd07883a01b40c806082c014009103d01840a2040,12,0x2af42d6c64e98fe1a0c4b586210c401a7030e45bd961b⟩,
⟨6481,0xf1050027c0f206b030816c0b0040,51,0x268852506302af83dfc59991472022656881a043908d03500385862c1dba3b80776181330966538ca3993f327464dc7360dd51f246494904961b21ca2cb844c08bb16582ae831a93b6159c2384596995132a03758776862f0c5c17e85bd8d6b⟩,
⟨6481,0x78828013e07903581840b6040,31,0x3f7080b0b5f18724e0c62f8db21b7e654444c161b117623847760dd5157418d42fd0ace1f2464946eb0eed24124ed85bd95ee21ca2cb85960b2d⟩,
⟨469,0x5002700d6040,58,0x5af157c09323ef4abd09e1202234c86a00da00c5805006d9056a1ca23960786995132a057b88728e7d169400687c90aba324a18d46eb062f0c5c374c6b58dd5064439b00ea8ace1dc03bb477905fa24124ed85bd8e821d1e3a88c09982a329c651cc9f993a326e2cb85960b2d⟩,
⟨802,0x9c04c01e40d60580200078038005,19,0xb9802605b7081a153c1a619291dda5e48ca71947327e64e8c9b8b2e16582cb43b701d5⟩,
⟨1177,0x4f82700f20710358184080005,40,0x4a4278420380801a6412a027007040cde0c881a60ee024124ed8bc90d72257c2cb059684eb0d74352c30d8db21cb03bb4c09994e328e64fc7360e540edc07542fd0b7b1b3a64e8c9b8b2e⟩,
⟨1177,0x27c13807903881ac0c2040,29,0x5b7046a15b80000019093213ac35d034c2f24352c30d8db21cb03bb4c09994e328e64fc7360e540edc07542fd0b7b1b3a64e8c9b8b2e⟩,
⟨1177,0x13807903881ac0c2040,43,0x1034294066f0e0c138069902e601001500cab827f152812cc2db84e70af212646b90d4b0c3636c872a0e5806983b8077685fa1b3a5e48c099837329c651cc9f993a326e2cb85960b2d0edc07547360b7b⟩,
⟨319,0x32ec0fd07883340f206b02c0100040019,28,0x31fc4b588e014ee08721fd00408121027e16dc2f3034c1dd85e48ca71947327e64e8c9b8b2e2c362cb0596801a324a48249db0b7b⟩,
⟨2890,0x197611803f41e20e806682c013207403581600aa040,35,0x5cc87ad93cf2bc85a746f484e0037630e40ec13de2a88552cc8b191031fc3b80776194e328e64fcc9d1937165c57b8b0d8b2c165a042800d192524124ed85bd96a2⟩,
⟨2890,0xe8058027813807903581840b0040,57,0x5ff0d5219bcac484e02af406ec64e8c392d4a0760b48954327be4f6c9db8b1c16a82db8c56187716943b802fd15ee2c3604280e90d72270615e409f81da0034649490493b61cd86538ca38d4b1ba636749f08f09093264fcc9d193721ca2cb83b701d51dda2dec5960b2d⟩,
⟨6480,0xf107481ac0c205802a8100022005,24,0x4e029403c049e0376059461c94ee1d343b0456708e11d443bb077917e3329c651cc9f993a326e2cb8596810a⟩,
⟨2890,0x27813807903581840b0040,63,0x4c98af59157322461c4c5c10042000597480b0c34187242740bc93cf2d941f7855d1706297222604bb8b4a32a010e89c18579027e5a880ed0d7400343e486a599251ba64f8456708bb11c23bb47761209276c3674bdc994e328e1db80ea8e6c16f657b8b0d8f09093264fcc9d193716582cb48728b2e⟩,
⟨802,0x2700f206b0308160080005,81,0xf5b2e645234af5946020305724a3c118d282e5b90c8918b9321662b0813912331f463ecc7c98fe0adc552c13f965d2cf42a7861c8365037602000520bfe09c05a886bf066f03b435c86e40d4b0cea0c880858ee01dd864a477692091b3a5e48bcf994e328e1db873615ee2c36439435d142826de075444c0aba0c6a2d289db05fa16f62b3845d8b2c1e121264c9f993a326e2cb84708b2d⟩,
⟨802,0x13807903581840b0040,29,0x4e5046a18f02db99250adc0068000001906444dbc35d0b4a06983bb490493b616f65e48ca71947327e64e8c9b8b2e16582cb43b701d5⟩,
⟨802,0x9c03c81ac0c2040,14,0x4498da91b640c8845d88e11dda2decc9d1937165c2cb059681d5⟩,
⟨1177,0x3e414209903581840b2040,46,0x72e0f781aec3dfcb0815bc321262ec8000cbd01f4076080b001a1f245d2c61c8d6f324a3c2462b8d4b0b0010e872c08930bcc22ec4708eed1de448249db0b7b1b3a5fc0ca71947327e64e8c9b8b2e2b882cb05968dbf⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2195,0x13806b03081680b2040,50,0x3f00270f981e40a0b835c06ca56cc55d009a2850006421c857b0aec153c2bc856e0afa359c2788bf51aca17486a58ace11762384c948d9d2f3e6538ca3876e2b882cb05968dbf1dd436dc24c81d51dda2dec7a78322327e64e8c9b8b2e⟩,
⟨2890,0x34840f906f03601920b104b01ac0c205b0200080032011,54,0xb1516ca22404ce0c5d11222cb63dfcc8416a51cac32f4b080c9d0e1c033c2ca0f0d06381f3044c0977117623841a60ee01de43a087478ea22f0a5e48bdc9813329c651cc9f8b2c165a39b0775193a326e2cb86ea8d6b1f240068c928dd61dda48249db0b7b⟩,
⟨6481,0x8003e41b40c9058027c0d606102e0164080005,37,0x15372a9859747bf8b2131f83c2472e0d2932103ba4caa8f781aec56e8a8995ee2be2505cad98d9d328e64fcae20b2c165a36fc775193a326e2cb855d0635276c17e85bd8ace⟩,
⟨6490,0x10107c81ac0c2040,9,0xd762c3a3e146ce993a326e2cb85960b2d⟩,
⟨1177,0x9c03581840b2040,37,0x19511694006855d1925081a4f189a506350ad4375830b86750c5c374c6ea8db7112612646df8ace1dda17e890493b616f62cb0596876e03aa65687a78322327e64e8c9b8b2e⟩,
⟨2195,0x6482c013e09c0358184080005,38,0x4d04070a9e0d7009094170fbc56cc8f1166f1dd42b387761209276c5e48ca719470edc5710cad0f4f064464fcc9d1937165c1264a140b7b257c042c9b781d516582cb4c948eed⟩,
⟨2890,0xd64e6e84960c1050827c13806102c0124030005,17,0x2d037601e004d066f1a96101c2a7856a1b3a6538ca3993f257c042c9b79929⟩,
⟨2195,0x2c013e09c0358184080005,38,0x4cb0f8b29e626883fa012402422d2861c88931dda3bb09049792329c651c3b715c432b43d3c191193f327464dc597049926944af89b781d516582cb455d0635276c17e85bd8ace⟩,
⟨2195,0x13e09c0358184080005,42,0x13004a80134101c2a7807e02423c343e6089812ee224c55d136f257c18d456708bb11c23bc8c948eed0bf448249db0b7b1d043a3c75117852f246538ca3993f327464dc5970b2c165a1db80ea8499⟩,
⟨2454,0xca402c40d6050027810005002000b8044010005,23,0x18f404d03df1574097c1db07cc12ee2b3845d88e11dda17e85bd9785329c651cc9f993a326e2cb85960b2d⟩,
⟨2890,0x2701300900358184080005,57,0x9a2157443f85aa0996094c341864e89e104e00948c5580fa05cc6224c441887310c10e494b0ace06983b8077617f01cd85710596195a1e9e0c887c9192527c204286a58dd31b3a1fd009085791dda224c90493b616f65e48ca71947327e64e8c9b8b2e0edc075424c8b2d⟩,
⟨2890,0x1380980358184080005,53,0xcbd238207487848d7332aa3de0b0a93df27b64edc5aa18aa30e46458c499890238041e49668b4a29e61fd009085791dd85e48ca719470edc0754ae20b2c165a65687a78322327e12646a58dd31b3a64e8c9b8b2e1f2464949f088931dda48249db0b7b⟩,
⟨6481,0xd3786a42000f907903a019a0c1058026c13206102c0154036005,24,0x376138861c8f7823e4585431b93df27b664489c1189531226240904994e328e57100850f091cb064fcc9d1937⟩,
⟨6492,0xd6486a01d00b805802a4132087,2,0x7f61015⟩,
⟨6493,0x34de23008003e41d00cd06082c013609903081600aa005,23,0x13887bc01bb2c2a30e49ef93db27284e88adb9544322c6428c7f194e328e57100850f091cb064fcc9d1937⟩,
⟨472,0x197608003e41e20cd05d02c013206b02a8114080005,18,0x81381d8272830e40dd8bfe1dd83e48c929209276c2decba58ef2327e64e8c9b8b2e⟩,
⟨472,0xcbb03e41740b005082640d606102c0154080005,55,0xf481ec86b01a085a446a015430bfe3de004d04e2004e07609ef93db26ce3b7464797f70214059447080770fbc6570ca885fa1dd83e48c9292092b882b38c3b995d197a03e821d0eed2fe06538ca3974b1e123960779193f327464dccad0b2c165a2cb89db0b7b⟩,
⟨472,0x65d81f20b005082640d606102c0154080005,25,0xb5403b062b0cae93b62b886568ba58f091cb03bc865e80fa08742cb05968eed16f65fc0ca71947327e64e8c9b8b2e⟩,
⟨6481,0x364610007e83e81e20d806682f0170078,5,0x15eb1e8c5a88bb58f4f⟩,
⟨472,0x9c0358184080005,57,0x1909317656f0cac0f7f09c439707bc0d7632a24f3c9d116ca15745c1844c144003b032f4ba580fa1e1210e872c0b4a021435d07c90d4b324a374c9f08893159c22ec4708eed1de448249db0b7b1b3a5fc0ca7194703aa57105960b2d32b43d3c191193f327464dc5970499⟩,
⟨472,0x4e01ac0c2040,48,0x16dc1f30af705a815743de0cab93c50c6a19c427385e61a964f8432905801bac62a0c928f8d003400640ec049932b457107a78322159c22ec47099291dda17e890493b616f63674c22194e328e64fcc9d1937165c2cb059681d5⟩,
⟨802,0xd2103f41f20b004e01ac0b0040,44,0x27a05bc4c8b14c4136653cc2a089a20fe809c012901211dd85e48ca71947327e64e8c9b876e288c3e481730439258615781a6010b00346494a239209276c2decc948eed26ea39240ec0b2e03aa57b85960b2d⟩,
⟨802,0x69081fa0f905802700d6040,33,0x191227a064185a996102b483ba861c85c41b7e0c88bb595ee1dd84ed8a23055e26ea352c6e994121c9207600ea8eed16f63674c9d1937165c57105960b2d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1177,0x3e416e0b004e01ac0b2040,38,0x72293dc27b663985a99909321456680ec8eea187217106df8eec327e51182af137500346494a239209276c352c6e994121c9207600ea8eed16f63674c9d1937165c57105960b2d⟩,
⟨802,0x34840f905802700d6040,74,0xb1f1628195032c09eb83b528925bc488b8cbd004e5310c8518c7316433345fb0de9136653cc57005410fe82a78138012101020c6824c89a201621a4032a06711ef00c887760ef22f246110ca71947327e1db8a230f9205cc10e4961855e0698042c00d1925288e48249db192926ea35d06a58dd3282439240ec0b2c165a07547768b7b1b3a64e8c9b8b2e⟩,
⟨802,0xf905802700d6040,52,0x8ee3c3404307de2e963b04a7015af32142d4cb650dfe2e0c0c88ae20f56159c0d307760ef21d043a3c75117b9329c651cc9f94460abc4dd421c92c300346494a239209276c35d06a58dd3282439240ec0b2c165a07547768b7b1b3a64e8c9b8b2e⟩,
⟨1177,0x7c02700d6040,36,0x10216dc2eb8e7d1d1e0d307511939326a3bc0bc9194e328e64fcc9d19370edc15789ba84392586374ca09001a324a511c72481d8165c07547768b2c165a48249db0b7b⟩,
⟨1649,0x4e01ac0b0040,66,0x6820996223e230425696ca1bfc22987869706295852b8a5c94f313c21f303fa027004a4048445d88e11dc03bb07790e821d1e3a88bc9194e328e64fc3b714461f240b9821c92c30abc0d30085801a324a511c90493b632524dd46ba0d4b1ba6504872481d816582cb40ea8eed16f63674c9d1937165c3d581910499⟩,
⟨2195,0xdbf69bc1f20e807083681b00d00648304152087,7,0x62e8c841005222e4064c9d1937⟩,
⟨2454,0xd2182700d6040,76,0x40a02c4bd9063d30320268611016d1e2e009c15985a8168605943ef0893313656bcad996ca15745c1856708e11d1e3a887760ef22f245ee4ca71947327e51187c902e608724b0c1a6001d021664a46ba0f562b8825dc1910dbf17ea3ba824c81d918721710338855e26ea0068c929209276c352c6e994121b3a64e8a238e4903b02dec0ea8eed16582cb4c9b8b2e⟩,
⟨469,0x2700d6040,61,0x69007be1950054009a095a0120013831c0b50058c78687cc113026585fa867112ee0c8824c810b1a960b9800d0dd3087264942af14122586511c9ba8e4903b01db80ea88bb11c20d307700ef232523bb42fd1209276c2dec6ce8e821d1e3a88bc29792329c651cc9f993a326e2cb85960b2d⟩,
⟨472,0x7c83840d60400148064022005,43,0x18b86ac8b21037a129405a8cbd1c5830e4ada08581d820acc23b97b9329c651cae20e6c1e1a6548b7893f02808585c5960b2d0c6607549db05fa16f63bc8741193f327464dc5970e8f1d44058c2d4007a⟩,
⟨802,0x7c83840d606902000a4032005,66,0x68216aa198465505ef0d651afc06f413c0dc81a9618006eb043925a03ba4a938cbd16d038b061c95b32b6850dc42c0ec11db8323c7768eec1b3a5e48bf8194e328e19e89fa8aba159c57107360f0d32a45bc49f814042c2e2cb0596863303aa4ed82fd0b7b1de43a08c9f993a326e2cb87478ea2020e16a003d01d8⟩,
⟨1177,0x6a7446019a08003c81c20da06c02e814009b03881800a2049,4,0x197a389c6208d40⟩,
⟨1374,0x8c033410007083600d605b0280100020005,20,0x25d4389c21c8b211bac18b87768eec326e2cb8a020633276c17e87360b7b27e02cb059681d5⟩,
⟨472,0x3e41c206b02000a4032005,47,0xc840dd8d4b0abc1264c390c393158629c7750b5f286e25dc043032203b00d307760d9d2f725f8cca7194727ea57107360f0d32a45bc49f814042c2e2cb0596863303aa4ed82fd0b7b1de43a08c9f993a326e2cb87478ea2⟩,
⟨802,0xf907081ac0aa0500248100052005,50,0x97505bb0aae63989fe11ca31562c845af8d6512ee0b7048d81bb05d621601a60edc1dba4824bf1982a329c651c9fa95c41cd83c34ca916f127e05010b0b8b2c165a18cc0ea93b60bf42dec7790e82327e64e8c9b8b2e1d1e3a8844481d8⟩,
⟨802,0x7c83840d60550280100052005,33,0x5bb03b237a42be8b21239638b0ad795b41dd430e41910eec32523bb490493b62b8839b09f816f12c2e2cb059681d82d9435d0c9d1937165c50100ea8b7b⟩,
⟨1374,0x3e41c20d706481ac0a2040,32,0x1a083308b550cbd1c4a38b0ada0eea2b8839b078699522de24fc0a02161716582cb431981d5276c17e85bd8ef21d0464fcc9d1937165c3a3c7510d40⟩,
⟨802,0x3e41c206b02a8100052005,49,0x97716b60b0c41f18e72af427842dd8c9d27f8341865e8c4318820bac42c0c390abc350019116ca1ae80d3077017b9329c651c7360f0d32a45bc49f814042c2e2cb0596863303aa4ed82fd0b7b1de43a08c9f993a326e2cb87478ea2⟩,
⟨472,0x1f20e10358100052005,37,0xeea2b6230e42b90b1e1f244728c9286900ad4375830b8d59064407607768eec241218c89fa8aba0c664ed82fd0ace2b884fc0b78993a326e2cb8a0201d516f6585c5960b2d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨472,0xf907081ac080005,27,0x53848e994f30f981fd00ec16172de24fc045d88e11dd84824c9f993a326e2cb85960b2d28082ae831981d5276c17e85bd8ace⟩,
⟨802,0x1f20a00358100050005,53,0xdc80ad435f8092195b0eae52044d1101e21d44e886df8c3921fa6248a70990a221e2d7c5ae8fa223a653cc3e607f4117623847768eec24123674bc9194e328e64fcc9d193728084fd455d063303aa4ed82fd0b7b159c57105960b2d32b439240ec0b2e⟩,
⟨1374,0x6bdb5921f808003e41d00b80308160092005,6,0xcad81c71afc3674ca3993f⟩,
⟨1649,0x8c043a0fc07402600d606102e0100042005,14,0x7848d6e32aa35d8c9f8d9d327464dc597063303aa4ed82fd0b7b⟩,
⟨2454,0x69bc1980c803581840b8005,3,0x2c8469c1937⟩,
⟨1649,0x23007c83a01b20d605001ac080005,51,0x4f28a8c0b5f16d05850c55867130f861e091613d92d944fd4c8b1241132c18b83ac01210ad44824bc9194e328e64fc19113a20d20185c6e4055e321430e4b378dbf32b457105960b2d327464dca0206320bf44ed85bd8eed1c92076059701d5⟩,
⟨1649,0x11803e41d00d905001ac080005,35,0x39706bb0f7f2e223c247ad19551ef05ce8bb596e232b619c4c8e191032143b806ce9947327e64e8c9b94040c6607549db05fa16f657105960b2d32b439240ec0b2e⟩,
⟨2483,0x16206b0308124080029,27,0x249c42c0f0d113025dc45d88e11de43a087478ea230546538ca3993f327464dc5970b2c165a2ae831981d5276c17e85bd8ace⟩,
⟨1649,0x1f20d905001ac080005,67,0x10e483e8dd62a60356477481bb2e7854607ad847705b85850af393fd124e3118caa8f0d00e85bd8ba58ec10ce26448c8598ac3150629c5af8fa213660bac61c966f1b7e0d307700eed1de43a087478ea22fc660a8ca71947327e64e8c9b940427ea2ae831981d5276c17e85bd8ace2b882cb0596995a1c9207605970322⟩,
⟨2890,0x7041f20a003881ac080005,42,0x9fe961400e85cf0175973f1b6e30e4b088ec12b486448c8395b3315862a0c54834c1dda3bb077917e3329c651cc9f993a326e50100ea8b7b2b882cb0596995a064419c472c176b32aa39240ec0b2e⟩,
⟨802,0x1f20a003881ac080005,57,0x156b25f8562498e0f5b2c283c60c89190b320c6414b0815a41d8251c8a888c39124e3ba44d989772a4e2d7c5b40b4a2ed63df4caa8edf1dc03bb0ca3182a329c651cc9f993a326e50109fa8aba0c6607549db05fa16f62b387ab15c416582cb4cad0e4903b02cb81910671⟩,
⟨802,0xf905001ac080005,29,0xb5f2b662260ba58f09064419c445d88e11de464fcc9d193728084fd455d063303aa4ed82fd0b7b159c57105960b2d32b439240ec0b2e⟩,
⟨1649,0x11488903f81fa07e83e41e80f106481ac080005,33,0x154e2cca3d6c5b895e71dc03bb0a0213f52b88656872481d8277a0c88ba58ef2327e64e8c9b8b2e113022ec5960aba0c6607549db05fa16f62b384708b2d⟩,
⟨1649,0x4621c007c83d01e20d806481ac080005,54,0x5a0973225f85500ab5957a2b123dfc72e0f5a1ef035d833898fc3216641cc841906320a56e87a30ee01dd848246ce994728083d5898d83222e963bc8c9f993a326e2db844c08bb157418cc9db05fa16f62b38470995a1c92076059713f503aa57105960b2d⟩,
⟨2890,0x4621c00bb03e41e20d806481ac080005,64,0xf8a1e64a4889a232105cc8ac496ef153c26406bb8f7f2dd2448c5728e5c1bc05cacb650f781aec5ce8b6d976b1e7219c47c88ea21db83b8077612091b3a5f18c22194e328e50107ab174b1de464fcc9d193716382db844c08bb157418cc9db05fa16f62b38470995a1c92076059713f503aa57105960b2d⟩,
⟨2899,0x6b2446010007c83c81e20e806d03601920c1,5,0x16ca2c1456bcc8515c4⟩,
⟨1649,0xe003e41b00c903801ac080005,72,0xf8a5244c84005a2e645bbc54f0f7f18445ba48918ae51cb83780c0b972b2d943de06bb182e2e745b6cbb58f39169419c47c88b5300fc1f788f10c851d1e3a8876e0ee01dd864a477692091b3a5ee4c22194e328e50107ab195a1c92076095d936a06445d2c77908981e1264fcc9d1937165c22ec5960aba0c6607549db05fa16f62b384708b2d⟩,
⟨2890,0x11883e41ea0f106401ac080005,38,0x90856a0fbc37208ea01c729024824bc9194e328e50103b7174b1de464fcc9d1937113022ec55d0633276c17e856708e1187236dc9b5032216582cb40ea8eed16f639240ec0b2e⟩,
⟨2899,0xfe04001e80f106b832014206b0308100030005,25,0x16a2277c3de00e300f91b90101c2b513b6329c651cc9f993a326e501095d8c391b6e2cb89b50b2c165a07547768b7b⟩,
⟨3438,0x4421a807c83d01e20d805f821c0d60580248100032005,36,0x295647c088389a20fe804900908eec24125e48ca719472b88656872481d80edc0c88ba58ef2327e64e8c9b8b2e113022ec5960aba0c6607549db05fa16f62b384708b2d⟩,
⟨2899,0x1f907c83c41b00c805f81ac080005,30,0x6bf0dc816a615a86b70b4a32243e44c4a9906321448249db0d9d327464dca02195a187236dc9b5032216582cb40ea8eed16f639240ec0b2e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1649,0x7001f20d803801ac080005,34,0xad796ca16945b6cadd0b530ce23bb0a02174b1de42db844c0f09327e64e8c9b88bb157418cc9db05fa16f62b38470995a1c92076059713f503aa57105960b2d⟩,
⟨2899,0x1a6fcdd08c02000f907883a01c00da06c83041600a104d8070036005,22,0x254840d0e06185c317862e1b901578c8518fe30266538ca3993f2b8839243b70dbf187259bcc9d1937⟩,
⟨3438,0xcdd05801c00c1050826c0c205b02c012403801b,7,0x127820687030c2e18bc317076e⟩,
⟨2890,0x1f20f106c81ac080005,47,0x5a889df19121ef064180e3055e1afc075c6e40d4b1adc2d285a98c392cde36fc7768d9d30266538ca3867a28085710cad0e4903b00c88ba58ef2327e64e8c9b8b2e113022ec5960aba0c6607549db05fa16f62b384708b2d⟩,
⟨1649,0xf903801ac080005,19,0x19c4ad98b4a2e963c24779193f327464dca0201d516f657105960b2d32b439240ec0b2e⟩,
⟨2890,0x4520ff07c83b41d00870358124080005,42,0xa4890f72a6c449c774972b2dd85460b508d7e03ae37206a58d6e1b6e32147768d9d30266538ca3993f327464dc33d1404157418cc9db05fa16f62b389b5032216582cb40ea99550ce239240ec0b2e⟩,
⟨2899,0x43a1c807f83f41ec0ed074036019a0c9063021c0d6040,18,0xa9b148d1dd25cac80c15182d423ff07760b2e165a2ae831981d5276c17e85bd8ace⟩,
⟨3446,0x3e41d00d80358168080005,51,0x7406640ccc197a2d4cb7611231afc37206a58d9d2fe06538ca3993f327464dcc5d0c3916943d6caf393bd27ea18cc2fd190b320a501077013be32246418bb5995a03aa0c887c8990a24124ed85bd99082c202cb059699550ce239240ec0b2e⟩,
⟨5948,0xb003800e206102d816004001b,5,0xd330e06186c317062f⟩,
⟨2899,0x1f20e806c01ac080005,51,0x2d4cb7611232d944c3059084a8081a185c3170d7618722d287ad93be2bce62e8c89190b1f226424c841906320a6428b080ee01dda4824c9d19370cf4501031985fa27ea2cb0596995a277a4c6c19113b616f60754bb599550ce239240ec0b2e⟩,
⟨3446,0xf907481ac080005,32,0x242155c3ef0db7124e53cc7750ec1159c3bb47761209276c2decbc9182a329c651cc9f993a326e39240ec0b2e0edc4aec9b5032216582cb40ea8671⟩,
⟨472,0x7c81ac080005,47,0x2d287ad93be2bce6448c858f9132106418c82990a0abc372061c973c2cde36fc5a98d762ed6655433893bd0edc0c88cad0e4903b03b809049813329c651cc9f993a326e2cb8a020633276c17e85bd93f503aa57105960b2d⟩,
⟨802,0xf907401ac0c2040,45,0x22704e030e427382382cde36fc3b0056e2b5e4ad0cad0eec2f246538ca3993f2b882cb0596800006983e4400c86000bf419e86ba0d4b1afc37206eb19250034076090493b61dda50100ea8b7b1b3a64e8c9b8b2e⟩,
⟨802,0x7c83a00d6040,28,0x2b5e585c6ff0e4906443bb07ab15c416582cb47c880191afc37206eb19250034076090493b61dda50100ea8b7b1b3a64e8c9b8b2e⟩,
⟨1177,0x7c81ac0c0040,45,0x91b12ee126400b161727e037f87248edc1dba3bb4776182a329c651ca02063303aa17e87ab15c416582cb47c898751f1e00640ec1209276c2dec7608c391dd43c34ba583221de43a08c9f993a326e2cb87478ea2⟩,
⟨472,0x3e40d6040,41,0x43808ee006c49389b332b4126478687de18725d2ca798eea1d820c8800d01d82b882b387760ef2324e64a47769209276c3a087478ea230546538ca3993f327464dc5970b2c165a50100ea8b7b⟩,
⟨802,0x40017006b0308124080004,46,0x2db825005cc18002c0075b087064947d1001b003400641a6192732523bb490497920cf4501062f88981e12319873e81d81d1e3a88c15194e328e64fcc9d1937165c22ec5960aba0c6607549db05fa16f62b384708b2d⟩,
⟨1177,0x12584600f205800f8064010005,2,0x2db804b⟩,
⟨1649,0xcbb84000d60610248100022005,39,0x65582be858009320b700dd8d4b0c003758c948eed0bf44ed86ce97922fc62cb033d01d51cd82dec8728c5f1e12319873e81d81d1e3a88596982a329c651cc9f993a326e2cb803c049e⟩,
⟨2483,0x10007e83c419a0b8050021c0d6040,51,0x55e864e90f12d4a5284774969119c055109f895482e805ba899314812ae43d6cc7e187932165cacb09969d2d9462a8c5418a716cc2d945b20b5f1dc064e8c9b8b2e28084fd444c08bb16582ae831993b60bf42dec56708e1165a4ff40ea96a2⟩,
⟨2890,0x1b2308003fc1e40f1074039c1c80d706683181600a6,5,0x18fb29205510b751732⟩,
⟨319,0x40017006b0308124080011,69,0x6fb0d6c39687bf8b4a21ea5cac88107f4182a216416b82dc1afc65400dd85431b90352c09f8d6e26d41db84d98f92324a19c49fe849e00f003e47768eec24123674bf198130cf450109fa8e6c21ca317c44c0f0918cc39f40ec0e8f1d4460a8ca71947327e64e8c9b8b2e11762cb055d063303aa4ed82fd0b7b159c23845968322⟩,
⟨319,0x4001700900358184092040,45,0x5b704a001ec2c0076e136607686a58f920c00375821c04390698649cc948eed0bf448249db0d9d2f242cb033d01d51cd82dec8728c5f1e12319873e81d81d1e3a88596982a329c651cc9f993a326e2cb8191013f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨319,0x2000b80358184092040,39,0x333c6ac8996197a07684d98fa2257604fc19108981e12319864288bb11c260a8ca71947327e64e8c9b8b2c28082ae831981d5276c17e85670e6c16f6439473e81d81d1e3a885968b2e⟩,
⟨802,0x10006602e01600870358184080005,41,0xfbd16be10e421b0410094835003480b211bac185c3170d59197a07687769209329c651cc9f993a326e19e8a0206320c664ed82fd13f503aa2cb073e81d81d1e3a885968e6c16f630e409f8b2e⟩,
⟨802,0x8003c41700870358184080005,45,0x15301eb62db8774990b315848ccc7c98fe2490552caa189b32d444ff4b2e83221dc050109fa90e51cfa0760747889811762cb055d063303aa4ed82fd0b7b159c23845968e9a187204fc7790ea2327e64e8c9b8b2e⟩,
⟨802,0x4001e20b80358184080005,43,0x13017305b7087036c82c012bb0edc2d34c928fa21f1c3e481910898117623841a6192732523bb49049792329c651cc9f993a326e2cb85961404157418cc0ea93b60bf42dec5670e7d03b03a3c7510b2d⟩,
⟨1649,0x4001700860358184080005,44,0x8704aec0408b5f0ec005002db98a8324a15b87c68f920698649cc9492092f246538ca393f516582ae831981d5276c17e85670db21cb03c341910ef21d0464fcc9d1937165c39f40ec0e8f1d442cb47768b7b⟩,
⟨2899,0x2840e206b0308100020005,42,0x38305281a6412cc4f085b702b2101c20684391dc05e4833d0632276c395095d8b2c03aa04286a5973c0edc36c872c0e7d03b03a3c7510b2d1dda39b0c09994e328e64fc2fd0b7b1b3a64e8c9b8b2e⟩,
⟨2916,0x8c01e40b002000c8044014005,2,0x4085b7⟩,
⟨3438,0x4001700a10358184080005,64,0x2b122db8354861523b81f30abd0c9d1a0c1ac02a18b640fe81c1807184a816a607486b90d4b2e781db845d88e106983b8077612091b3a5e48bdc9813329c651c33d13f516582ae831981d5276c17e85670e6c187204fc72a0db21cb03c341910ef21d0464fcc9d1937165c39f40ec0e8f1d442cb47768b7b⟩,
⟨319,0x2000b80358184080005,52,0x1f7a2d7c21b0da012ee12a06a00dd60c5e249c6928b23165635b83388db21cb0395078683221db83b747768ef224123a08c09982a329c651cc9f993a326e50109fa8b2c157418cc0ea93b60bf42b3873e81d81d1e3a885968e6c16f630e409f8b2e⟩,
⟨802,0x2000b805001ac0c2040,26,0x44c0b231f4422ec4708b2c28082ae831981d50bf42b3873e81d81d1e3a8859680191bac649400d013f24124ed87768b7b⟩,
⟨319,0x10005c01ac0c2040,41,0x27009ce0b9811c04380b004aec3b703221b4e352c3000dd6324a0068000013f0698649cc948eed0bf448249db0b7b1b3a5e48ca71947327e64e8c9b8b2e165819e80ea8e7d03b03a3c7510b2d⟩,
⟨802,0x8c02600d605802a80e0040004,6,0x27382350adc000000c834c⟩,
⟨1649,0x2000a103581840aa040,62,0xc7e191407a8584c35803e12d44654068300e3193a150c21c81d203b404840ac83221ae43b8064792092f245ee4ca71947327e64e8c9b867a0c6439b08728aac2b9236c89c18b2e1cfa07607478ea21dda55e84d1157c157418cc2fd07de29962b383b712bb277a4ed85bd81d5287e04fc5960b2d⟩,
⟨1649,0x10005081ac0c2040,37,0x25205cc10342b506171ab219c43b7034c24125e48ca71947327e64e8c9b867a1b644e0c5970e7d03b03a3c7510eed134455f009f8b2c157418cc0ea93b60bf42dec5670b2d⟩,
⟨3438,0x1fa0f106683041600a004e8250122087,3,0x410097593fd⟩,
⟨3446,0x4cc0cc03581840b6040,17,0xcc11a0c2c847ae8cbd1dc064dc597062e0bf40068c928dd61dda48249db0b7b⟩,
⟨3446,0x10003581840b6040,56,0x1ca23c349710d6e20804ff46bb07580280094800d0f9205d26494348056a1bac185c1a60ef224123a08bc9182a329c651cc9f993a326e18c887293211b644e0c5970e7d03b03a3c7510eed2af42688abe0aba0c6607549db05fa16f61f78a65813f16582cb45670671⟩,
⟨4337,0x1a9d08003f41e80f106082d81600a004e81e80f206102c0154080005,30,0xa0415312d622d8caa818fc31586298b489914322c5a94b098c9d2d444ff40e901da329c651cc9f993a0c6418cc9db05fa1cd82decabd0d72⟩,
⟨319,0x8001ac0c2040,43,0x1d80c928322003443c444c0b231a9635d83388db22af84e0cae48aac027e22ec4708ee01dda48246ce9792329c651cc9f993a326e2cb055d063303aa4ed82fd0b7b159c439473e81d81d1e3a885968b2e⟩,
⟨1649,0x358184080004,32,0x1a96139c6eb19570b6e64942b7001a003248249db0d9d1b643960786961b027e2cb08728ef21d0464fcc9d1937165c39f40ec0e8f1d442cb47768b7b⟩,
⟨1705,0x35818408001f,36,0x1a64278438306110d4a1ad83548ee00bf4604cca70e6c1f0a3dfcb0f99471b643960786961b027e2cb08728ef21d0464fcc9d1937165c39f40ec0e8f1d442cb47768b7b⟩,
⟨2851,0x3581840b6040,37,0xb191a642c10318062c0c5e3b7477005fa3026612cca70e6c1f0a3dfcb0f99471b643960786961b027e2cb08728ef21d0464fcc9d1937165c39f40ec0e8f1d442cb47768b7b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨319,0x1ac0c2040,41,0x8116a61db858e8d4b164616dc2a186a90ce236c872c0f0d2c36587c7c2813f21ca0d307768ef20bf44ed85bd8d9d1d045e48ca71947327e64e8c9b8b2e165819e80ea8e7d03b03a3c7510b2d⟩,
⟨1649,0x3c010006b03481600aa040,60,0x31ca3e3c71d90ff2cb837c465e8b08199a2c704d10f7f1ef02db48ee14cb1c8628f459116192c303bac3e607f418722cac4410c7e1d8222ec4708edd1dc03bb0904984b329c651cc9f993a326e50109fa8aba0c664ed82fd0b7b159c39f40ec0e8f1d444fc0724813f165c2cb059681d5⟩,
⟨1705,0x1c106802c01520980358100030010,19,0x3ef480804390adc15f4c948eed280818cc9db05fa16f64fc0724813f165c2cb059681d5⟩,
⟨1649,0x10007103581600aa040,44,0x2394388c35494350fe82bac2db884815582a7824889771a802a444948d250ce235c876e0edd1dc048249db182a306e6538ca3993f327464dca020b7b1cfa07607478ea227e0392409f8b2e16582cb40ea8f17⟩,
⟨1705,0x80034016009104381ac080039,23,0x40407de87f416be212055614040c664ed82fd0b7b27ea39f40ec0e8f1d444fc0724813f165c2cb059681d5⟩,
⟨2845,0x1a6f0e083841b40ba058028013a09b048821c0e2051,10,0x65e9241188240b861c9865256c62acc9b8d40⟩,
⟨1649,0x8003881ac0b0040,66,0x29702a801060ba44d1056a0fbc55f09c1942c16be2c743ca8a910d5210e424889771a8036884948d2500343e4859599251bb22c886eb062e1ab219c41a60edc1dba3bb490497922f7260a8c1b994e328e64fcc9d193728084fd455d0633276c17e85bd8ace1cfa07607478ea227e0392409f8b2e16582cb40ea8f17⟩,
⟨1705,0xd005c82c01020710358144080010,53,0x4391f7e15b82be8e3e05d20c38b5702c31a7e25701a60ee032523bb4bdc994e28084fc07c28eb51efe3c3ca030f781e1c39f40ec0e8f1d44651cc9f993a326e392409f8b2e15584e0cabd09a22af82ae831981d5276c17e85bd87de29962cb05968ace⟩,
⟨2845,0x1fa0e106802c015a0a004e8250122087,5,0x186430f640b89131240⟩,
⟨2845,0xcdd092c2300fd07083401600ad054028013a09804a021c0f207102c00c4052010,11,0x180024c8557087201f858e8019325217e89db067a⟩,
⟨2845,0xd005c82c015a0710358160080010,41,0x1226248061ec21c0f8f1f242c7449086a9324e64a47769209276c2decbc9182a329c4fc0724813f03aa3de078706711cfa07607478ea2328e64fcc9d1937165c4c849c187de29962cb05968ace⟩,
⟨1155,0x17207103581a0080011,17,0x48308ee2decc15194e328e64fcc9d1937165c55e8abe07de29962cb05968ace⟩,
⟨1155,0x3401720b003881ac0b0040,60,0x374327416e02eb2d4a30e4b57166c1c7c38f000c98e61f1862acc538b632a603ba458e86a906983b8090497e3329c501055d0633276c17e85bd93f01f0a3dfc78794061ef03c38ca3993f327464dc724813f165c0754abd157c0fbc532c5960ace09063ad43388e7d03b03a3c7510b2d⟩,
⟨1705,0x6a744cc24b07083440f404c,4,0x2d4a5a4064e8cbd⟩,
⟨1155,0x1720b003881ac0b0040,45,0xdd6324a356400d0be703741aa416e02eb187239046a004830fbc55e8a65957c159c0d307700eed24124ed85bd97e3329c2cb0724813f1d6a3dfc7878f781e1c19c473e81d81d1e3a885969947327e64e8c9b8b2e⟩,
⟨2845,0x44210007e83701a20cd060828013a04d,7,0x584c9930ce619c04fd4c3c9912⟩,
⟨2845,0x344160071035816009a040,54,0x61c966c014a38fc1c596cf037a35d06a5862e16422c7476e0c8f1dd817e86ce97e32fe06538a020b7b1d6a3dfc78794061ef03c3873e81d81d1e3a88ca3993f327464dc00b0eed31506398c558b5f09064fd47c2867127e0392409f8b2e03aa2cb05968d40⟩,
⟨236,0xcc034416e09004381ac0d00580248110080005,26,0x2be8fd200f60c3821c82dc01d864a477697e3329c651cc9f993a326e2cb00ea8e7d03b03a3c7510b2d1c9204fc5970d40⟩,
⟨236,0x1a20b003881ac0b0040,68,0x21580a203fa03da01c610e434803d31bac185c3178d590376042404000ec2b1227ac61c957a13c25a40975165c0d5232f458e89211a803b8064797922f7260a8ca706321e2e3ad47bf8f0f1cfa07607478ea2328e64fcc9d19371f440058776986e16ba120c9f80e49027e2cb87c2867116582cb431993b60bf450100ea8b7b⟩,
⟨236,0xb003881ac0b0040,68,0x8720f688201959020e16dc59089210ad4375831703d218863720682131e1afc30e4b5716cf2dc437c4b360e231c7c38f007618e6315662a000b0b5f1f44120c76e8c8f1dda3bb02fd0d9d2fee60a8ca7140416f64fd49f80b2c1f0a3dfc78794061ef03c383388e7d03b03a3c7510b2d328e64fcc9d19371c9204fc59701d5⟩,
⟨986,0x5882440d6040,12,0x1dd24b4c9680b2c165a2ae831981d5276c17e85bd8ace⟩,
⟨320,0x10007803701a00b103581a0080005,40,0x23964e0cc73857d1c7810e40bd00da028064a47769209329c651cc9f993a326e501073e81d81d1e3a889f80e49027e2cb84bb87cc11c22ae831981d5276c17e85bd8ace16582cb445d83da⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨236,0x3881ac0b0040,54,0x4f082c3095a0b9c21c001a02800f686a0084812361f304bb80ec280c3de07870eb51f0a19c478b88bb11c20d3076e0edd1dc0649cc948eed24125ee4c15194e328e64fcc9d193716582ae831981d5276c17e85bd8ace1cfa07607478ea2165a392409f8b2e⟩,
⟨320,0x358160080004,44,0x4f0139c1748d4b0fbc15f43000dd629964e0c5561925002c00681a619291dda48246ce9792329c651c33d16161c9204fc44c0f0901d864fcc9d1937165c22ec5960aba0c6607549db05fa16f62b384708b2d⟩,
⟨1155,0x35939bacbb84001820b005002740f206002c0100010005,18,0x5af91ca270615f42b604990c0064a42fd1209276c2decbc9194e328e64fc33d13f5⟩,
⟨1649,0x1ac908003041600a004e82640c0040,9,0xb5f2394388c9c19209276c50105bd93f5⟩,
⟨2845,0x7802000d806a03400d6040,21,0x19531efe50186f48e391c78651cc9f993a326e39f40ec0e8f1d444fc0724813f165c2cb059681d5⟩,
⟨2851,0xf003600d605802a8100052008,29,0x2dc10b22fd861c8b212cc45a546a00b1d1ae85f8cca719471cfa07607478ea22c2c3c24076193f327464dc5960b2d1c9204fc5970140⟩,
⟨2859,0xd103581700b0040,12,0x16425a546a00e49027e3c24076193f327464dc5970140⟩,
⟨2851,0x7801b006b02c0100052008,22,0x9ff0b1d1c782cac3170d59164617e85bd93f003aa585878480ec327e64e8c9b8b2c165a392409f8b2e⟩,
⟨2483,0x13303641aa0d005c01ac0b80580200090028008,57,0xf7f2d5c654cb5289b3193a32f40dd0027076a48b0ca796d31dc06538ca38f92324a120c0a00e7d03b03a3c7510eed241261e4c5418e631562d7c9fa961627e0226078480ec327e22ec55d0633276c17e856708e116582cb461c966c1c9204fcc9d1937280807545bd8b2e⟩,
⟨2859,0xcbb06401ba0d00358160092040,30,0x21c902e01f2492c9fe13f01c9204fc44c0f0901d864fcc9d1937165c22ec5960aba0c6607542fd0ace11c22cb40a00f92324a48249db0b7b⟩,
⟨2483,0x34017006b02c0100052008,61,0x9b30c5c14c404181070ad43720b650d7e2dc438f8595834c1b3a5e48338816309063bb4c32805a10b230e4b360b2331cc62ac5af93f52c2c4fc044c0f0901d822ec55d0633276c17e856708e11658392409f940403aa2dec0a008481cfa07607478ea2165a5ee4ca71947327e64e8c9b8b2e⟩,
⟨2483,0x17006b02c0100052008,42,0x21c80f925e05a544d98c392cd82c8cc7318ab16be50109fa84830280226045d8aba0c664ed82fd0b7b159c2384b0b0f0901d864fc9f80e49027e39f40ec0e8f1d4407545960b2d327464dc5970eed⟩,
⟨2859,0x4cc24b07883841a207a,4,0x2d4a3d74b541695⟩,
⟨2899,0x14803c816009e04d02480a4010005,3,0xb680dd0859⟩,
⟨3296,0x19806b02c0100052008,60,0x2e5658f8aa5953f224063f0c5c98e531c82c8c74d0e4318722d4cb528d061eba32f477917e3329c651ca020f92324a120c0a0089811762ae831985fa159c2384b0b13f01cfa07607478ea203aa3bb490493b6165655e8abe09b316582cb478480ec327e64e8c9b8e49027e2cb85bd8ee0⟩,
⟨3446,0x33c19206b02c0100052008,50,0xa9f972b31f858acc72902716463a687218eec1de450107c919250906050044c08bb157418cc2fd0ace11c258589f80e7d03b03a3c75101d51dda48249db0b2b2af455f04d98b2c165a3c24076193f327464dc724813f165c2dec7700ce0⟩,
⟨3446,0x4fe06b02c0100052008,82,0xc89161331c65a8871f0f782d5c3cd45818a900a5c09c8041856a1ab230440dd810906680b6802d04a010b230e46bb16a51a0c0d306ce97922f725f8cc1b994e328e19c444488482b92268821c904027f83380595957a2af83b807c9192524124c844d984830280226045d8aba0c664ed82fd0b7b159c2384b0b0f0901d864fc9f80e49027e39f40ec0e8f1d4407545960b2d327464dc5970eed⟩,
⟨4325,0xa401e40b004d02480a4022005,2,0x798859⟩,
⟨2483,0x6b02c0100052008,61,0x122530fa3370c73902716463a687218c3921ca32746bb043920804ff06700b2b2af455f099089b31f2464942418ee01dda3bb077912092fc66538ca3940427ea39f40ec0e8f1d444fc0b0b0e49027e226078480ec327e64e8c9b8b2e11762cb055d063303aa4ed82fd0b7b159c23845968140⟩,
⟨2483,0x358160080029,41,0xe9a164c4bc061c856e00fc01f4174830e13660d307510eec1de464a47769404028019c444c08bb157418cc9db05fa16f62b3847096161e1203b0c9f93f01c9204fc0ea8b2c165a64e8c9b8b2e⟩,
⟨236,0x1ac0b0040,57,0xf92a8810e4a9a84831dd25cac187146f187244207f6101e21d463f88ee189223a62d7c5ae8fa229dc532c3fa09b302802260b0b0f0901d822ec4708eed1dd84824c9f993a326e50109fa8aba0c664ed82fd0b7b159c39f40ec0e8f1d444fc0724813f165c2cb059681d5⟩,
⟨320,0x1ac092040,34,0x58f11ca27062c882b50dd60c5c31782e40eed241264e8c9b940427ea2ae831993b60bf42dec5670e7d03b03a3c75113f01c9204fc5970b2c165a07546df80ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨986,0xcbb02c40d6040,27,0x10e407183da0f98226045d88e12f726538ca3993f327464dc5970b2c165a2ae831981d50bf42b380ec001a324a48249db0b7b⟩,
⟨1155,0x197608002e00d6040,45,0xe10163a03b4071818d08721f78c7312b623b862acc5c8b5f16ba2b3877617b9329c651cc9f993a326e501031985fa27ea07609f80e49027e2cb059681d51b7e03b061c8140165c3e4800d192524124ed85bd83da⟩,
⟨2483,0x1e008003400d6040,12,0x27fc2c7471e13f01c9204fc5970b2c165a07546df80ec⟩,
⟨2845,0x8843380f406a82500d6040,33,0x38c17fc18b81da9306197a356491613fe261635d076e0c8f0bf42decbf8194e328e64fcc9d193727ea4fc0724813f16582cb40ea8dbf01d830e40a00b2e⟩,
⟨237,0x197608003700d6040,56,0x2c6458f892c11202a9603b40718439244a3864a0206330bf44fd49f801d51b7e03b07c903da315e62e4c7218fc31ca2c74c3e98e731c626cc0c687de29962cb05968ace2f726538ca38e49027e64fcc9d193703b030e40a00b2e0034649490493b616f657249908483⟩,
⟨237,0xcbb04000d6040,45,0x4a3087234188170f5d197a2c8492593fc1bd203b4c3318e7136606343ef157a299655f02418ace1dc05ee4ca71947327e64e8c9b81d827e0392409f8b2c165a075461c8140165c3e4800d192524124ed85bd83da⟩,
⟨320,0xd6481740b201b,4,0x1a9635943170d9d⟩,
⟨236,0xd6040,51,0x350049089b31e1a639c44c0977239619c49c1857d0bae37580768b22028036fc07613f01c9204fc73e81d8157418cc0ea8b2c165a60a8ca70e82328e64fcc9d1937165c48249db05fa16f62b3845d88e11d1e3a8877919291dda64e4c9a8ef0⟩,
⟨237,0x6a741c20d106481ac0b8044,11,0x32f45ef165c1a803b7064797f0329c651cc9f993a⟩,
⟨319,0xd4ee5dc49610007c038414009d03581700b4059,42,0x80b0fde1f2261c4c738e3c01da50182be8c39176c175c62f0e7d1d1e3a88c948eed327264d477800ec328e64fc73612091b7e2fd4b6514041ae8352c6ce993a3250225cc9306320bf44ed845d88e1⟩,
⟨469,0x65dc4961e108c04001f20e806c028013a06b,30,0x24059f0a400ba43ef09a2003215f4a66157d15583e448e815b431ce0d30c9480ec2412501055d0633159c180077693b60bf419e8c941926⟩,
⟨472,0x1ac912587802000f907083601a80d005002740d605c,12,0x178c37647bc0f7f280c38e42dd80ec328e64fc9db0e6c⟩,
⟨469,0x359397712587842000f906c028013a06b,32,0x3023c343ef0c3900325d2ca798eea1f220754c738ace1dd83bc80760e821d1e3a88bc917b9329c651cc9f92093250225cc9306320bf44ed845d88e1⟩,
⟨319,0x6a772ee24b080038414009d03581700b4059,52,0x123620c078687de2e963b04a7015af3214472c9c2057d0b8830e40768d4003b0075409f88973250649856708bb11c23b7076e8eec1de464a47768e821d1e3a88c15194e328e64fc5ed80ec241236fc5fa86320bf44ed8b6514041ae8352c6ce993a⟩,
⟨469,0x1a9dcbb092c3c010007c83841b00d405002740d605c,32,0x1246123c5df04391e1a4ba8b4a8f7f16425b986a0195403b03b7076e8ef201d83a087478ea230546538ca3993f1cd85b28a02193a0034649490493b6⟩,
⟨472,0xd4ee5d83f010007c83841b00d706881ac0b8005,26,0xb760f7f2dde2ef876089221236123c21c8f0d25d45a545908d401db83b7477900ec1d043a3c751182a329c651cc9f993a⟩,
⟨986,0x37561f808003e41b00d703881ac0a0030,12,0x2dd83dfcb778bbe1d82248848d8edc1dba03b0c15194e⟩,
⟨1155,0x1a9dcbb07e032010007c83601ae0d0050027410e07103581700a0005,11,0x49048170439091e25dc1ed0b2101d8651cc9f993a⟩,
⟨2352,0x6b272ec24b0f083e41b40d806b83401740a805001c40d6031,17,0xc39202224c07df90510872123c4990977159c2f6c0760f92324a48249db18e4⟩,
⟨2483,0x6a7413a09104681ac0b8044,11,0x32f41c61241076a3b7064797f0329c651cc9f993a⟩,
⟨2845,0xd4e87383940e106d035c1a00cc048821c0e2051,8,0x19f24494b5510381a083308b410cbd⟩,
⟨2846,0xd4ee52049619006803341500a004882300e206b0288134088014,21,0x7f602c630e40139011061c44d481c0d3f076431046748ee0329c651cc9f993a1f24006890493b6⟩,
⟨2850,0x1bab12583e41ee0d703881ac0a204c,13,0xdea1a622ef864e8f7f2af45bb0aca0f3b1dc003b0c25994e⟩,
⟨2846,0xd4ee5204961f80e7072833819008003e41c20d806b834014009d04881c40d605c0288110060014,26,0x99095be244c5dac7bc0bbd12523b04b778b22163c2c744d98edc1dba03b0c15194e328e64fca020f9224124ed8a70193a⟩,
⟨1155,0xd4ee5d84961e108003e41c20d806b828013a0710358170088014,39,0x387089296aa27f842846820b22197a55e825384a5095a10e458f093009063b80ca3993f1cd8501031985fa1f246198c3e98e7317a6320c7114e032740760c8398e40034649490493b6⟩,
⟨2352,0x1bab07e01ac0b8055,4,0x15e02b807bc00ec⟩,
⟨2846,0x6a741e20e106881ac0b8005,3,0x2c84b4a8d40⟩,
⟨2850,0xd4ee5d84620f106803301740a004501ac0b8044,18,0x81711c3087202701da838c197a3b7064797f0329c651cc9f993a1f240068c929866⟩,
⟨2851,0xd4ee5d8496100078838414009d03581700b2055,46,0x9e512f92bea4c98b7517322d9e5798aa40f5b2d445a74591172a280a63f0c891917321661f4c7298e331c4639c71e0b1e1dc03bb07360dbf17ea18cc2fd16ca280835d000d192524124ed89fb14061260651cc9f993a⟩,
⟨2854,0x24b0e403a01b00d7068031813c09704381ac090018,7,0x30e444b91920aee405045d88e1⟩,
⟨2860,0x7f02000fd072837019a0bc,3,0x5798b50973b⟩,
⟨2861,0x32ec24b0b804001fa0f407383841b80da06c035c1a80d006682f01740a004001c40d6018,45,0x489087224a4c9411461d82549c2bb901420725234afa8e1c2a6c43dcb7516cf23dc3d6ca8c15e72bcc2b3876e0edd1dc03bb05ed80ec31cc6198c73990b322e6388596191231c638f073611271f24649490493b6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2861,0x364797612584001fa0f807803841b00d706a034019a0a004e81ac090018,63,0x45e080c8ec10f9e24a487b80e3187212248f70439112e64a097c92a60ae44c98a4095c9165a5ca859608bb11c23b7076e8eec2f7260a8ca7194717b650103191932157418cc2fd0ace1f240068c929209276c4fd8c73187130fa6254c73991231c638f0736140617783d3c0760f0d1de43a087478ea2⟩,
⟨2861,0x6a74496100070834014009d03581700b4059,42,0x21c84a5163a2c8465e8b2d0bae3178c6418bd0906638871e1939326a3bc07360dbf17ea13c4b6514041ae83e4800d192524124ed8a030930328e3c34591813f1a9636747790e82327e64e87478ea2⟩,
⟨319,0x353a24b080038414009d03581700b4059,35,0x120c0ea8f4f1242123c21c92ea164235005968f0d16460068c92813f2d94501077900ec1d043a3c751182a329c651cc9f9209276c35d06df8bf509e2352c6ce993a⟩,
⟨2851,0x6a772ec24b08003e41c20d806b83501a20a004801c40d605c,26,0xb6799541efe63985df1909320c248c0ec048f003410e4c928edc1dba3bb0076182a329c651cc9f993a1cd848249db0d40⟩,
⟨2851,0xd4e892c2000f907083701b00d706a034414009c04801c40d605c,17,0x96e29c00f68c8398e41c7e50909f08b231dda651cc9f993a17b603b07360d40⟩,
⟨2861,0x359224b07c032012007103581680b2050,12,0x87225442478c39124231787a780ec30546538ca3993f⟩,
⟨2851,0x6a74496100070834419a0a003581700b4059,27,0x4f6871516ca16462cb478692ea2d2a03b46a00ef21d043a3c75113b61cd835d06df8bf5027e5a784980d4b1b3a651cc9f993a⟩,
⟨2862,0x1ac912587842000fd07083701b60a004e01ac0b4059,17,0x11c72644570c70f85790bae4f68a140eed327264d47780e6c24124ed86df98e7⟩,
⟨3296,0x19ba12588c43f810007e83701b40d80500278138018,7,0x47449e70579276e48249db1877⟩,
⟨3446,0x92c4620fd07083681b00d7066828013e0990358170090044,23,0x10e401e992602c618f8c9407f61ddc30e418710a920883f789b300ec30e200647c892090d7418d49db05fa⟩,
⟨3600,0x32ec24b08e026012006b02e0074028005,7,0x2681b284390e663bb433480ec⟩,
⟨3446,0x1ac912584001f00e1068033414009c03581700b4059,52,0x24a444d49e50e172022415881a0e1018723bb8c94057f0afa153c6bb109f284818d467005d718bc64a47769939326a3bc0bcf994e0bf42fd427898e230cc6448c7180191f22639c90493b62d942cb871e0e6c1b7e5a784981947327e35d06a58d9d⟩,
⟨3615,0x6b274de1c807c83681b00d0064824410e06b,3,0x40148088eea⟩,
⟨4135,0xd64892c2000fd07c83841bc0da06c034019a0a805002701300960358170030014,49,0x15ff1eb65ac8ba596a22d3a3c240c08c391c3e385c3fa0eee206864a0708057f0afa153c7700ef232523bb4076179f2f726538ca3993f32166388c5c98e431f8639400c8f9124124edc9e7176b3224638c9db187731ce38f0736169e⟩,
⟨4337,0xf084001fa0f907903841b40d8066828013208a,17,0xb2c2e464c88b9f93a6211a4740b4f18e230e23e44c73990731c86448c71976b⟩,
⟨4788,0x6b241f20e905401ac090019,14,0x19009321e1a30e4ba58eea159c0d3077900ec1d0464fc7478ea2⟩,
⟨2851,0x353a24b080038419a0a003581700b4059,44,0x1eb65bb0b7696ef2568171081390f1213e50909db93ce29c05dac6bb16ca165c6448c83990b1f2261dcc7198e431c4639c71e0b232d3c3b807760e6c24124ed86ba0930328e64fc6df84f11a963674c9d013f⟩,
⟨3446,0x353a24b0f084001f20e806d036019809c0358154090010,25,0xc391ddc420421c99282d4a194832a0f5d02a055e800c957d317262bc7c895b431c8639c77019291dda48249db0d74⟩,
⟨3446,0x353a24b08003e41d00e106d03401980a004e02600d605902a806402000d,33,0x6900a4019504f0804800ea05407ae801a2d4a6494b55073a27c238f47180d760b6c17107700eed01d85e48ca71947327e39b090493b61b7e5b28c9d0d74⟩,
⟨5183,0x6a7419809c04c01ac0aa018,6,0xc81500adc153cc948eed⟩,
⟨3446,0xd4e892c2000f907083681a00cc050027013006b02c815402000d,8,0x256853cc6bb0eec327e64e82e2143f⟩,
⟨3446,0x6a7449610007083681a00cc050027013006b02d016402000d,9,0x5d71aec50fcc9c99351de0352c6ce993a⟩,
⟨1657,0x6a7449610007083681a80a004e01ac090004,15,0x19e49f0865231c630e4c928f8d1dc4006800c99291dda39b090493b6⟩,
⟨4137,0xd4e892c2000f807083681a00cc050027013208c03581680b2010,35,0x2c105e20df1113c3dfc71e8e301c7240a47c90439324a194832a01500cf231787a78ace117664a477680ec30966538ca3993f1cd848249db0d741a963674c9d0dbf⟩,
⟨1657,0x6a7449610007c83841b40d8068033014009c04c81ac0aa048,19,0x3ba88638c391f243bb8c9299280ca419500a806791dd864a4776993a24124ed86ba1384⟩,
⟨1657,0x1a9d12584001c20da066028013806b02d01640a200d,26,0x71e91d02d545d2c6820f09187e310433c90291aec5b28779193f1cd848249db0d741a963674c9d0dbf076a0e8065e8d40⟩,
⟨319,0x1a9d12584001c20a003581700b4059,23,0x2cb871513db0cf22f781c60cbd164604fc76e0c8f2fe065389db0e6c1260651cc9f8dbf17ea352c6ce993a⟩,
⟨1657,0x6a74496100070836c19809c03581700b4059,33,0x5d7287e4f6821d8e45074035001c60b21197a3b706479939326a3bc0bf8194e1cd824c0ca3993f1b7e2fd46a58d9d327404fc9ed93dc276c00647d58eed⟩,
⟨2851,0x1ac912584001fa0e106d834019a0a104e01ac0b4059,45,0xec1125240002478bbc08764058786857918725a742eb8c5e1e9e6448c5c93da31c663907228edc1dba3bc8c9c99351de003b07410e8f1d4460a8ca71947327e39b06df94281f563bb49ed93dc27be4ed87771707⟩,
⟨1657,0x353a24b08003841b609c03581700b4059,40,0x13417fc12f8078018c123c6820f0d187210e4b48169501da4b14591867900323bb87d597052e0e3bb477900ec1d043a3c7511785329c17e89db0930328e64fc5fa8d4b1b3a64e83b7013f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2851,0x6a7449610007e83e41c20da06c035c1a20cd05082700d6030,56,0xd523384abd1462266451e4ae1956f16585a8487c972326804cc09e2934a276e5bb09e70f7f32243e44c3b98a1177c3b04c849908320c6414c85092212360f6876e0edd1dc03bb0076182a329c651c90493b62d3c3500a258f0d2d2a3bc8741193f32743a3c751176b⟩,
⟨2851,0x6a74496100070834419a09c03581700b4059,32,0xb8830e42040eee087610f42478b23165a3c34b4a80ed258a35007768ef201d83a087478ea21260651cc9f8dbf17ea04fcb6506791ae8352c6ce993a⟩,
⟨2861,0x33a224b08003e41e80d806481c40d6031,9,0x11e3126225dc5670eec17b603b090493b6⟩,
⟨2862,0x1ac9d37e6e849610007c83a01b00d706803341920a9,6,0xc5d100032104064a700fa5⟩,
⟨986,0x1ac9ce8892c2000f907a03681b00d7068032413807103580a404802000c8050020005,30,0xc5d0e1f1f24642021c992507b4194869d86690dba1b300fb8086165a0d30c948eed2f725f48ca71947327e2f6c90493b6003a3bb82db00ec⟩,
⟨2861,0x24b0fc84001fa0f407883a01c20da06c034019a07a,18,0xb8b0f5b1c8a5ac89e7169d31cc63f0c89190b32126420c831905276c39b0b4f16a2⟩,
⟨986,0x359224b08003f41c20da068033414209c03581680b2010,42,0xc8918e32bc63914ae196e72b7459cc59696a21e120f680b287de165c3ba8bb58c390bae17102040eee087610f40058ace11c23b807769939326a3bc0c9f8e6c1b7e13c43b716ca1ae8352c6ce969e⟩,
⟨2862,0x1b230fc04001fa0f907903a01c20d806b834019a060,12,0x3224638c5960e452e545b9cae196e82dde56e8b4f176b⟩,
⟨3446,0x359224b08003f41f20e106d03601ae0d0066832413806b,18,0xa1213b71c8a4f38c73191230ee6424c83190a165c3ba8bb58eec327e4ed8736169e⟩,
⟨4137,0x6a744960e106f835c1380790358170088011,26,0x1c484a30138327400d09e1324a287c68216a527c25b98b5514241db83b806478eed01d85fc0ca71947327e64e890493b6⟩,
⟨6480,0x6601ea0d806b8324132087,5,0x101622ae4274ae49326⟩,
⟨6482,0x49611c04e026012006b02e0060028005,5,0xe100a9e15f4c948eed⟩,
⟨4137,0x6a74496100070833419209c03581700b4059,41,0x13ce32a04da0ca9001932243e44c3b987131c6639c72290290bae3d3c6bb1939326a3bc0bcf994e1cd848249db0dbf17ea13c4b650d742d3c12c41ed0b230cf204fc4980d4b1b3a651cc9f993a⟩,
⟨2035,0x6b2449610007e83e41b80bb04c81ac022005,12,0xfe6035ca798ec1270a255877600ec2f726538ca3993f⟩,
⟨6483,0x1ac912584001fa0f407083701b40d0064028413809903581680b2011,26,0xb738e45274c6388c83987230e84edc3f9801a18bc649461c93e11ddc4dc09bc0eed1cd848249db0dbf2d9435d06a58d9d⟩,
⟨3600,0x92c2380c804e026012006b02e01640aa005,9,0xe100ca86498c940eee18721710ca904f1⟩,
⟨3600,0x49611c064027013009003581700b2055,6,0x2e20c390adc3b8800c8e10⟩,
⟨986,0x353a24b080038419a09c03581700b4059,22,0x62f0c392ed63bb8ca993781c2040a425883da16465a78bcf994e1260352c6ce9947327e64e809f8679⟩,
⟨986,0x1a9d12584001c209c03581700b4059,66,0x46088a82a5e56489db990930ee1480c5d98bc0d20387c95f8f9204de5dac61c8439324a16d82eb85c40ca41950a1f8eee00ea054021d843d00160e806a00bde071832f41ed16ca0cf222ec4708edc191e64a47769939326a3bc007617922fe0653890493b61ae824c0ca3993f1b7e2fd42788d4b1b3a64e83b7013f⟩,
⟨1657,0x353ba42ce8e5dc49610007c83a01c20d806b833013c09804381ac0b80440100064028005,22,0xb52911f1eba26884f0853804de01d41c60cbd1db83b806478eed2f245fc0ca71947327e64e82db00ec⟩,
⟨1657,0x353a24b080038419206b02e01680b2010,56,0x2dcc3d6c71295e831cc6448c859909320c641459706791dd43e482eb84380872102021e800b1dc03bb0c9c99351de0649cc948eed1cd848246df84f10edc18c89fb14061260651cc9f936b257804fcb6514041ae82ae831983da276c17e856700ed17ea352c6ce993a⟩,
⟨2851,0x1ac912584001fa0f907083601ae0d0066832413a06b,22,0xb730f5b1c4a57a0c73191232166424c831905165c3ba87700eec327e39b0a020633276c17e89fb1406⟩,
⟨3600,0xdd5e68c1c20df06b82780f206b,13,0xb08113c2f107bf96e61be22b3845d8edd1dc003b0c25994e⟩,
⟨4137,0x1b23cd187f03f410007f03f41b80da066830017409e03c81ac040011,19,0x123c78686dd2d3a22785e20f5b1efe2b3845d8ee01de403b07410e8f1d445f48ca71947⟩,
⟨2014,0x1a42ce884a016c0a803581a0022005,5,0x7de01be268856700ec⟩,
⟨2854,0xd64892c2000fd070834019a0c904e82600d605a02c8120040011,52,0x1fa1f78a6d0ec1164c428499e16ea20525ca859619123172642cc7198e431c438947081123003215fc2b705d71e9e2c8c7761939326a3bc0bc917b9329c651cc9f8bdb01d839b06df863227ec5018b6514041ae8352c6ce8aba0c664ed82fd0ace⟩,
⟨1657,0x353a24b080038419206b02e01680b2048,22,0x1d00bde071832f4593067901da3b7064797f0329c24c0ca3993f17ea352c6ce993a0edc4dac1ed013f⟩,
⟨2854,0x1a9dd37092c2000fd07083601ae0a104e81ac0b8044,50,0x4e03890d52350071296e61eb657a0c73191232166424c8319052b245dac4d189e101fa032c00c863e087a225c7710eee1176238476e0ee0191e64e4c9a8ef02f245fc0ca71947327e64e8736067a280818c831993b60bf44fd8a03136b⟩,
⟨4137,0x353a0e106881ac0b8049010007c022005,17,0xc6091e34107869690163c3bc80760e821d1e3a88bc2994e328e64fcc9d00f9⟩,
⟨6483,0x353b97612584001f20e106c035c1a009d048021c0f4049018008003e011,22,0x99f18e421425650712957a224a5aa864e8d041a0c03183701785329c651cc9f993a1cd848249db0019⟩,
⟨6486,0x1a9d12584001c206b02e01680b2049,43,0x2cb4a7014f31e1212102479953205203e4c9400192ed615fc2a1856e0afa102062f05c4159c3b8077619291dda03b02fd13b61260651cc9f8dbf0edc19e89b592bc027e5b28a0203da1ae8352c6ce993a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨319,0xd4e892c2000e103581700b4059,17,0xc390cf2655859316ca28080f6809f8bf51b7e35d04980d4b1b3a651cc9f993a⟩,
⟨986,0x67402300e10508160082005,4,0x35e4de09639928⟩,
⟨1657,0x3593a6e12584001c209803581700b0055,33,0x112e2de23d3c6b90f3909c0020037900580fe41fd82db01210afe1d045d10eec01d85e48ca71947327e48249db19282e0e2ae4aed8eee159c042800c8ee2⟩,
⟨1667,0x6a774dc24b080038414009904881ac0b8055,39,0x3ce87a78b08160a1ab00ea8f7f276e5b98a120df10d066550c72187230dc61b07ef100f1dba3b80076184b329c651cc9f93b62bb60064771192632505b286ba0e232e0e3bb8c9d0e6c⟩,
⟨2854,0x6eaf3a00e106f835c0f206b,13,0xbc416101ab07bf86922dcc50906f88edd1dc003b0c25994e⟩,
⟨4398,0x6a774dc10007c03841b40ba04c82400d606002e01600aa020,54,0xbab0f5b2d645a74b510b1e1d82038c06d89350fec63f0c89133e321640685d098e531c66390c710e111c7e2c9865e836d037a02902700d721e9e2b38770179f2f7224c008503da00325e48ca71947327e03b0711909d2d9464e86ba0ee208726498c940eee⟩,
⟨1657,0xd4ee9b849610007081ac0b805a,44,0x276e5090c3b81d532a856bc8e80ec101ae24d43fb1020270844b823384390d06388c33c83da2d94649800c97072bb664a07710eee159c3bb007617922f726538ca3993f1cd848249db0d741a963674c9d013f⟩,
⟨1667,0x33a024b08003e41e80e106f83601ae099,12,0xca2642830393a60d245b9ca1205fa276c64a09bc1384⟩,
⟨4337,0x353b9d012584001c209903581700b4049,35,0x54032890f131ce655034193841e9e35c879c84e00376042800d19252d9464982b693782e0e64a0776194e1cd848249db0d741260352c6ce9947327e64e809f85e6⟩,
⟨4398,0x353b9d112584001f20e106f036814009904381ac0b8049,20,0x1e125d2c0c091d00fe8655081000191dd83bc807617b9329c651cc9f9209276c388cc9d0e6c⟩,
⟨4398,0x353b9d112584001f20e106f036814009903581700aa049,18,0xa0313e11c7e313cc7199251f1a3e488970eed24124ed84981947327e388cc9d0e6c⟩,
⟨3296,0x1a9dce8892c2000f9070836814009903581700aa049,32,0x1f25a7821c900f19c04f8400c8fde3224472c7c89871320c64289d316e7284844b87769209276c1798b650d741c4639b0bb58930328e64fcc9d1384⟩,
⟨2014,0xd4ee74449610007c83841b409903581700aa049,37,0x7de1d825380ac915af320e61dcc3a13b715741fccb4f00f9003464949f0937008764dac67013842ed62b387768eec2f72653890493b61260651cc9f96ca1ae8388cc9d0e6c⟩,
⟨2035,0x6f5c0e805c02c0154092005,3,0x13800dd810a⟩,
⟨1259,0x375797712587802000fd07083601ae09903c81ac0aa015,12,0x1c7e4daca030e100ca41ae827504eb32523bb47361926⟩,
⟨3296,0x6eaf3460e106f835c0f206b,2,0x7081424⟩,
⟨1259,0x353a24b08003841b409903581700b4049,36,0x27c24dc09b58e3f19c05a7865e8be709c013acc9318e3324a3e3400d00190fe635c87a787de1c465b28776994e1cd848249db0d741260352c6ce9947327e64e809f90f1⟩,
⟨1259,0x1a9d12584001c209903581700b4049,34,0x1e85ff05d040a421d876e1c8a38a89ed13a31e9e35c83ca87f3037600649ee13db1f5613ac1a60eed01d865382fd13b61cd824c06a58d9d328e64fcc9d013f⟩,
⟨2014,0x92c2300db04c01ac0b0049,11,0x1302db007b003215e43a00fab2850501077680ec⟩,
⟨4137,0x1a9dce8892c2000fd07c83841b40d806b828413a09804381ac0b8049010007c030005,21,0xb2d29e653807848484091e654c81480f9257810205670ee01dd803b0c9f993a2ed615f4c948eed⟩,
⟨472,0x6a773a39a312584001f20e106d036013c09804381ac0b80550248080030005,31,0x5a8859115e303b03c24c8919070906638cc7218e703aa40a4a0313f60d2015e490493b61260651cc9f96ca327435d008501bb0afa64a42bd8eed⟩,
⟨1155,0x1a9d12584001c208703c01ac0b805a0248080010005,41,0x190729c063908138c4f25d44afca1f9952213e509031901d800b00130bcf85fa12602e080761209276c5b286ba0f4f1bfc1f7827597921cd819e40850aa90fe604fc6a58d9d329c651cc9f993a⟩,
⟨472,0xd4e892c2000e104381e00d605c02d0124040005,33,0x6ba0a8607601b2857f00ea0ba8241834c1dda5e7c2fd0b8201d848249db0f4f1bfc1f7827597921cd819e40850af50fe604fc6a58d9d329c651cc9f993a⟩,
⟨1155,0xd4e87e42000fd07a03841b40d806b82e813006b0300170042005,18,0xaf3940627ec3d6c39d16e628486550c73191232166424c8319051dc03bb4076076e⟩,
⟨3151,0x353b9d112587e02000fd07c83841b00d70358170092005,25,0xd06187e3d745908cbd165c5d2c58f0f0903021fd0abd14e02b243b807760ef201d85ee4ca71947327e64e8736176b⟩,
⟨472,0x353a24b08003840f006b02e0168092005,29,0x4830e7c07607c8990a189e3bb45c100ec24124ed8b650d742ed63d3c4980d4b1b3a37f83ef04eb027e5e48ca71947327e64e87360679⟩,
⟨4135,0xdeb892c13006b02e0160092004,17,0x60004a20c6011385b6324a15b800d000000320d3077680ec2f2417e890493b6⟩,
⟨472,0xd4e892c2000e103581700b4049,12,0x1ae407603f9902709d66538ca3993f1a963674c9d013f⟩,
⟨1259,0x24b08c026010c06b02c00e0010005,9,0x59f009864942b70f921dda03b090493b6⟩,
⟨4135,0x1ac912584001c20dc06a03401920c404c01ac0b805801c0064010005,25,0x18b92318639089190111c78390cb6507330edc17fc026004b06300d3077680ec0bf44ed873604eb2f246538ca3993f⟩,
⟨4137,0x1b23d37e68f2ec24b08003841b80d806b83401920c404381e40d6005,21,0xe30fe810d8b3d14da23184480c5c98e41c8a33808918eec2f726538ca38e6c24124ed87ab1928⟩,
⟨4135,0x353a24b080038413007903581700b4005,37,0x57928505010b6510290ad615fc2be902709d65970b4f0cbd037a02005ff04e01ae42a80c948eed01d85e48ca70e6c1ae824c0ca3993f027e30e40ec06790214352c6ce993a⟩,
⟨4137,0x353a24b08003f41f20f207403841a00c9043815408a005,19,0x4f70b650e45165c6394c84969e317462ec65e9120037a2ff8c9f993a276c39b06ba1671⟩,
⟨4337,0x19ba125836c130018,3,0x15e4a141404⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2851,0x1a9dd37892c2000fd07c83841ae0d00648274130087035806001a005,17,0x18b931c8387c71e04390810027065e8b23280c64e873616710afa64a48788eed⟩,
⟨45,0xd4e892c2000e104c021c0d605c02d0060010005,29,0xd76287e2c8cb6510f1005a40a40ec857d1dd864a4776994e1ae824c0ca3813f0214352c6ce8eea2ce23d3c813993f327430e40ec0679⟩,
⟨45,0x6a74496100070826010e06b02e0168010005,54,0x58e8f0d16426320c5e8b22165c62dcc5e10290906387c0ec96ca0e661db8300063d0bfe013002583180b6c00b41a60eed1dd83bc80760e821d1e3a88bc9194e0bf439b090493b61ae804fcbb589301a963674ca38eea2ce23d3c813993f327430e40ec0679⟩,
⟨1155,0x353a0cc035817008800c,9,0x38c197a3b7064797f0329c651cc9f993a⟩,
⟨45,0x353a24b080038413008703581700b4005,36,0x27b85b287228b2e31ca6424c5d18bb20005a78241838d010001d4187002d191e3bb0bf8194e276c39b06ba09301a963674ca38eea2ce23d3c813993f327430e40ec0679⟩,
⟨45,0x1a9d12584001c209803581700b4005,26,0x3fa01213250167cc9319251f4a15b87c9002d1dd43d3c8138eed01d85e48ca71947327e64e890493b6027e30e40ec0679⟩,
⟨45,0xd4e892c2000e104c01ac0b805a,23,0x8d42cf84e70b6c64942b7001a00000064016834c1dda03b0bc9194e328e64fc90493b61a963674c9d013f⟩,
⟨2851,0x11804001fa0f90790360192099,3,0x56909c2176b⟩,
⟨2862,0x337597712587802000e106f03601a0099,6,0x9b813e11c7a38949db0e6c⟩,
⟨2862,0x359224b08003f41c20d406482640d6004,36,0x1242123c21c0f0d25c859886a00b2e19c03d3c591992631c65b28c928f911f1a3eac00d00191dd83bc8c9399291dda03b07410e8f1d4460a8ca71947327e48249db1393⟩,
⟨3446,0x1a9dcbb892c2000e103c81ac0b805a,39,0x4630891901631723e44c7218e71c8a5970b4f0cbd037a2ff82700ce01ae465387361209276c04fc9c9810a165c00b461c81d80cf224c0ca3993f324c5b28b828eed1ae8352c6ce993a⟩,
⟨237,0xd4ee5dc49610007081ac0b805a,33,0xbfe01da46388c918ba22464058c840f9127482c8c775176b1e9e35d8b6517051dda3bb090493b61ae824c06a58d9d328e64fcc9d1393005a30e40ec0679⟩,
⟨3446,0x1ac9d3784001fa0f906c03501a00c904d826410e06b,18,0xb1f0ffd27bc448080010da31746448c571908320c6414add13841dd45dac7761016⟩,
⟨4005,0xd91e9bc1d20c903c81d00d6058,14,0x5de0f0d152259e87608ef21d043a3c7511837329c651c55000ec⟩,
⟨45,0x6a7449610007081ac0b805a,48,0x279c65409b416ca27b8391471e18e5322461dcc3898ba317062f08c78fa52d3c32f40de8bfe09c035c87a78d76202c3e480ec992501da04285971393005a30e40ec0679027e24c06ba0d4b1b3a6538ca3993f327439b090493b6⟩,
⟨237,0xdd5e90b3a21c907383841be0da06a032412c08804381e40d605e,19,0x26bc58e0fb1160826885e20a1f1efe5b38b678eec01d8612cca718b7317062e8c5098bc⟩,
⟨237,0x1b2312587242000e106c034019a0c904401e40d605b,52,0x2db84c2c076972a0a822cb0137931b27ec041c1730dd30ad410e49e3136825701db87228e3c2d3c0d307761792329c39b06ea8dd70c5e2ae831e86170bf419d45670f92003464946eb0eed24124ed85500bb6328e03b0c3b98bc322462e0c7298ba⟩,
⟨319,0xd4e892c39210007e83841b00d506803300d605c,31,0x2ff89840483263602706e98439278c4ae07228e3c2db85b5c7360dd50c7a185c2fd0675003464946eb002d1dda48249db187731786394c5d0cbd⟩,
⟨472,0x375624b11083841be0d706a03300f206b,9,0xf5d13c25a9450f96aa2d9e3b8077600ec⟩,
⟨319,0x6a744961c908003841a00cc06481e40d605c,49,0xd0419f2128c9418439252a4da095c0e2532a807608918d52027e5a085908cbd1b3a2f6c6b5863d0c2e17e833a8f92003464946eb0eed24124ed87218e6c1baa00b45db1947327e64e807618b830ee6224c5e18bd319062dcc7298ba⟩,
⟨237,0x353a24b0e484001c20d006481e40d605c,47,0x1b746dd01f7010c020408384840fe805942b5076e086c406480b0e3c01da5a7809f98e531742b38470834c2f245ee4be9194e17b6375c7c9001d003464946eb0eed24124ed87218e6c1baa00b45500bb6328e64fcc9d00ec⟩,
⟨319,0x6f5c4960c904481e40d605b,33,0x6dd1b7407dc0430081020e12103fa01650e6615a821b10192022405856708e106985e48bdc97d217b6375c7c9001d003464946eb0eed24124ed855000ec⟩,
⟨472,0x6c8f3a20e906483000f206b,20,0x12522ef04988f0d2cf453687608ace1db83b747760ef201d83a087478ea230546538ca38eee⟩,
⟨237,0x1a9d12584001c20d006481e40d605c,22,0x80280ed1ddc3e48c928dd61dda48249db0e431cd8375409f994e328e07606eb802d17b603b0c9f993a⟩,
⟨319,0x6a741c20d106481ac0b8005,3,0x2c84b2e0d40⟩,
⟨1657,0xd64e7472ec24b08003e41c20da06803301920ba04401ac0a204d,31,0x41b077292b81e1210e466104a32d4a34187ae957a2b2e6424c3b98bb200840148038ee01dd864fc7770aba159c3e48c929209276c390c7360eea⟩,
⟨1657,0xd4e892c2000e106603240d605c,40,0x1eba341818e04a309081fd0399856a086c406480890160cf22c8465e8ace06983b80076194e328e37546eb863d0c2e17e833a8f921e9e03b409f801a324a37580168eed24124ed8c9f993a⟩,
⟨2862,0x1ac9125832411207803581800b6051,37,0x18173000308860e84ad0636048418e04840fe81ccc2b504362032404480b0ace1d1e0d307510ee001d83674bc9194e328e64fc6b58dd71f240068c928dd61dda48249db0c85⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3446,0x3593a42ce887242000f907083681b00cd06481ac0bc054,22,0x4fe0b031efe5bb06a9130b2b924c8479d89a22b6a5bbcacb9909317662e0c5b80ec1b3a651cc9f8eea⟩,
⟨237,0x6a7449610007083240d605c,61,0x16aa26745a94b748c9d06385ca806707f4090835482b5162b165c406480d101408721ccc89410da2240401470f8d760cf23ba87a780ed027e390c1a60ee01dd803b06ce9785329c651cc9f993a1cd837546b5862f1ddc375c55d063d0c2e17e833a8ace1f240068c928dd6005a3bb490493b6⟩,
⟨469,0xd4e892c2000f607403841a80cd04481e00d605c,47,0x2f186ec8f782bd04ef07ad81d527f86398c858f7f1ba66424c8296e628485bf0b77933a1dc03bb007619470c7a185c2fd0675202840687c919251bac3bb490493b61e9e64fc6ff0dd51cd83bb86eb8d521b3a35ac016993a⟩,
⟨469,0x6a7449610007403841a80cd04481e00d605c,27,0x27f07bf89a216065bb0aca0f3b03aa35480760d9d328e35ac6eb862f157418f430b93b60bf43bb433a802d159c3d3cc9f993a⟩,
⟨1657,0x1bab07f01d80d605e,7,0x2c446f50b031efe03b0c25994e⟩,
⟨2819,0x1e108003e41d00dc06d03601aa0c4,5,0x1321260e56d0c7216db⟩,
⟨2819,0xd4e892c2000f707403841aa0d006681e00d605c,49,0x9c071210e461f81ba257832746e98d042d4a50a4b570e3c1c8a2c0cb1b157a2e545680ba186791e763b707700c8f1dd85fc0ca719470c5e17e800d19251bac3bb490493b6187203b47a7993f327437f86ea8e6c1ddc375c0169698⟩,
⟨2862,0xa601ac0b80500268110022005,4,0x712027076e0c8f⟩,
⟨3446,0x9fc1de0df,3,0x3484b528d06⟩,
⟨2862,0x4fc26612585300d605c0248110022005,4,0x165c32742500ee0⟩,
⟨469,0x6a7449610007403841a00cd04481e00d605c,78,0x3699400091e5c58786867922201500abd0b2e1aec2ff8a459309261a01202db14cc263615a88cf04391ba64da095c13c60edc38f072298e630a861dcc84990632145bf0b778b032d305b6c0ea8eec1de43a087478ea22f245fc0ca7194717b603b0317863d0c2e17e833a801a187203b4187101820343e48c928dd61dda48249db0f4f327e64e86ff0dd51cd83bb86eb802d⟩,
⟨3615,0x6c8f3a20f907481ac092005,14,0xc08f0d0fe85d2ca798eec1de403b07410e8f1d445ee4ca71947⟩,
⟨469,0x1a9d12584001c20d004481e00d605c,39,0x4ae059118772b3055e87ae8f091a0c10e46208c3f037403e45908cbd03aa387c6ff0f4f1dc064fcc9d0e6c1baa18f430b85fa0cea0068c928dd61dda48249db0c3901da3bb86eb802d⟩,
⟨4135,0x19d109402a00f206b0248044010005,7,0xad424207f402ca2b3847080ec⟩,
⟨4137,0xdeb892c12008903c81ac0b6049,20,0x16c81720399856a202a409c21c834c01d85e48bdc8dd71f240068c928dd61dda48249db030e⟩,
⟨469,0xd4e892c2000e106802240d605c,54,0xbc5983003fc26782970da216081c4c02d071404e2048442c82b50b90041c3fa01650ad440408079029154007541870ace11c23a880760d9d2f245ee4c1b984b329c651cc9f993a0c5e185c2fd0f92003a0068c928dd61dda48249db0c3901da3bb86eb802d⟩,
⟨4137,0x3f01dc0cc056013807802e006,5,0x178b306007f84cf052e⟩,
⟨4398,0x2f011704001e40ec06b030012404e02100f0070020006,11,0x36882e4085907fa0808bd397b02f0c5e244708ea2⟩,
⟨4137,0x359207e03c81ac0c0049018809c04201e00e005c020006,21,0x17af2f780808209885918f036882e401fa225c40a445d88e11d443674c1b994e328e64fc38a00ec⟩,
⟨4398,0x4c00f206b0348124062010,5,0x41310b231e045d88e1⟩,
⟨4398,0x6f5c49613007f83f4100079035812406202600c805c020005,18,0x6928c4c0a80104c6d1005a225c22ec4708edc1dba5ee4c151837154003b003d85c8⟩,
⟨6482,0x6c8c2000ff07e83681a00ba05802a414009b048822010e08003801ac0b0037,8,0x31f23ef0aa68fef14303c2477600ec⟩,
⟨6483,0x26612585c01fe0fd03c81c40d6049,3,0x2df462600ec⟩,
⟨6486,0x9401e40920380148098010005,2,0x2d0859⟩,
⟨6482,0x35939d112584582000ff06d03401740b0050024411008704001e40d6049013007802e005,23,0x15006d1195318f065483fa19560b9001ec0ff01fa1b3a5ee4c151837329c4ed800e8aa0176c651cc9f80ec⟩,
⟨4137,0xd64e74449610006d034012208804381f80f206b030012406202100f007002e005,21,0x3fd225c5e9cbde97862f126548814994e0c7a3bb400e8bb609621db84bb871401d83dfcca3993f⟩,
⟨4398,0x35921e008003fc1fa0e106c0340140060,3,0x5b5c71c8e3c⟩,
⟨4137,0x1ac912584001c20d004882200f206b02d8124062021,36,0xad404307118dbf225c40a47bf8b041f7e1c4c38a09772f24612cca70e6c1baa375c317863d0c2e17e833a8f92003464946eb0eed24124ed85500bb6328e64fc076076e⟩,
⟨4137,0xd64892c2000e10680244110079035816c092021,34,0x8be903c312445207dd0fef259e53b878487f4120005e4814876e1dd803b0bdc982a329c651cc9f8dd51bae18f430b85fa0cea3e4800d19251bac3bb490493b6⟩,
⟨6482,0x1ac9cdd092c1b206002d8124070020,15,0x13003d856a1c4636fcbc9194e328e64fc6ea801a324a375890493b6⟩,
⟨6483,0x1ac9cdd092c2000fd07083601a00b0050024411005b,18,0x6e994242dbe501871e8e051f7e39b06ea863d0c2e17e833a8f92324a375890493b6⟩,
⟨6487,0x337424b070828412205b,3,0x374c95e12bf⟩,
⟨4137,0x6b24496100070834012208803c81ac0b6049,29,0xf0d12003b944bb995332ae65488148ef21d043a3c751182a329c39b06eb8aba0c7a185c9db05fa1dda19d45670aa0176c651cc9f80ec⟩,
⟨6482,0xd91e90b3a20b105481e40d6049,10,0x77494ad295e3c24480097701d860a8ca71947⟩,
⟨6489,0x6b242000fd07883841b40d006682e81600a9045022010e06b,20,0x23e23d6c87995c93224642c8be8fec221463e8c7c91f52a86552ca7716a21dc03bb0c9f969e⟩,
⟨4137,0x353a24b08003841a008803c81ac0b6049,39,0x127c490848f1e1a6564ca9102701f20ba021c9029176c0d3077900ec1d043a3c75117b930546538ca3993f327437546eb8aba0c7a185c2fd0675159c3e4800d19251bac3bb490493b6⟩,
⟨6489,0x6b242000f907903a01c20da05802a4110087,3,0x3fb0adf94cc⟩,
⟨6490,0x24b08003f41f20f107403841b40d8068033417007a,3,0x56e8596976b⟩,
⟨6493,0xd64892c2000f907883a01c20da06c034019a0ba05c02c00d605c,23,0x47e0c83954b2a8856e8ae00f7f1e722f185728af01bb23de0cad0edc1dc003b0c22194e328e64fc90493b6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2850,0x1a9d12584001c20d005c02c00d605c,48,0x2b5c5aa85910e3d32ae341021c8c3f037403e45908cbd32ba56d031e86170bf419d46ff0e6c1e1206043fa19591c3e3d3c81481d51f24375477617b9329c651c0760c3901da3bb86eb801a324a37580168eed24124ed8c9f993a⟩,
⟨3934,0x1ac9133092c2000e106c034016009104401ac0b805b,26,0x7bf8bc61ebc37647bc0e3d1f7e3814ca999571dc003b0ca3993f1cd8375431e86170bf419d47c919251bac3bb490493b6⟩,
⟨2850,0xd4e892c2000e106802c00d605c,84,0x2a7a58d8653969e2a8e5ca87bc16b12a8a2bc0b5283b50cf21b3064e82640a5c09bc0fb803709400c5024200f90e6610e47af0107134455e82b5157d27085724ae18b221e120bac0c088470fe80594cac88e106983b8077617852f245ee4be9194e328e2f6c076062f157418f430b85fa0cea2b387c9001d1bfc37547360e1f1e9e40a40ea8c3901da3bb800d19251bac3bb490493b61bae00b4c9f993a⟩,
⟨3151,0x353a24b0fc04001fa0e106803340d605c,24,0x16065b28b778c4f1bfc37547360e1f1e9e40a40ea8c3901da3bb800d19251bac3bb490493b61bae00b4c9f993a⟩,
⟨1467,0x1a9d12584001fa0e106801ac0b8011,81,0xbff1a085ab87ad95e8180e02042db091b093e51e42b5117826d01db88ec94cc1c8a16eca87129d1e1a6398c89190b31366254c3b8b2d32126418c82990a189e5a78bb5834c1db83b747700c8f1de43a087478ea22f245fdcc15194e328e2f6c076062f0c7a185c2fd06751bfc37547360e1f1e9e40a40ea993f327425dc59104b101f20068c928dd61dda48249db0c3901da3bb86eb802d⟩,
⟨2861,0x1bd712586681c20a1035816c07803801800a4048014,20,0x3ee15a836613680edc5f485ed80ec1baa18f430b85fa0cea007400d19251bac3bb490493b6⟩,
⟨2861,0x1ac912587e42000ff07883841b00d006682c40d605b01e00e0048014,23,0x5a6071c8e3c165a1fd0c7314b730ee6424c82990a329c651cc9f8e6c1bae18f430b93b60bf43bb433a8977⟩,
⟨1467,0xd4e892c2000e106801ac0b8011,45,0x16ca16065bb0b778b2d1e123dfc3ca8aa909e62ef45e30ae515e037647bc05bb01f23b7077000ec30886538ca38dfe1baa39b070f8f4f2052075461c80ed1ddc0068c928dd61dda48249db0dd7005a64fcc9d0b22⟩,
⟨469,0x6a7449610007083400d605c,46,0x8f792c9259053843fa01811e1a3b9421c85bb1644387c6ff0f4f205207547760ef201d83a087478ea22f726538ca3993f327439b06ea8aba0c7a185c2fd0675159c0068c928dd61dda48249db0c3901da3bb86eb802d⟩,
⟨1467,0x118888443a10007f83f41f20f607903a01c20dc06c033418c0ba05c02c414c09b,12,0x2d2e5b3ca4595f52a524f288f7950e2412645cc89176b⟩,
⟨45,0x353a24b08003840d605c,82,0xaff95e8291c43f088511070b76568087a176b322455e87bc0f7f320c64145970bbd177c531cadf8be3182a246c48594e1299853cc5ff848f1bfc3d3c3fa0d042d4a10e45be81812d205a4c9750f0d16422c786a001d5187203b400d0f92324a18f47770dd60c2e18bc6eb86751baa00b49048e6c276c17e876e0edd191e3bb47760ef201d83a087478ea22f725fc0bfb982a329c651cc9f993a⟩,
⟨237,0x4622210d404001f20f207403601820ba05b82c015208a,11,0x425c8f81014220e51bca4094761f603e448ea15c4⟩,
⟨469,0x6f5f34423106c02e014008b03881a409204701c0044014005,10,0x1440651180e026804f82e806b65e14bc90764⟩,
⟨469,0x1a9d11887802000e106c03381900b8048022c0e206b03001700a0005,29,0xc391dc8075448d8bff091e37c421c9954324c0670c940ee306983b7076e8c8f2fee60a8ca71947327e64e868209ea13c2393c01680ec⟩,
⟨1467,0x353a10007c83a01c20da06c03381900b005482400e206b03001700a0005,24,0x212e4050ac0110732b25204a3b00ed1f2247500ea957a1c9e56d0adf94e11dd864fcc8314c72b885824016993a⟩,
⟨2819,0x6f5c19009003881ac0c2005,13,0xeee325030e4c93008b0872158824d8e58069803b0bc9182a⟩,
⟨2850,0x3757a6e12507001c20b705802a0120071035814006e005,16,0x2bdc50b47bc0f7f177a2ef8491019c126a3bb8567182a329c58244f500ec⟩,
⟨1467,0xd4e84001f20e807083681b00ce06402c012007103581700a0005,49,0x65100b00268603891b04c42ffc24782e808ca37c421c9954324c0670c9407f4030230e4591158b0b7656ccad895b406983b7076e8c8f1dd85e14bc917b92fee60a8682157a13d427847278b03329c651cc9f993a01d85710b04802d⟩,
⟨2850,0x2e00c103881ac0d0050,6,0x4a9091b1a4a3b7076e80ec⟩,
⟨2861,0x353a10007083681b00d105801ac0b8005,47,0x64a00d411cc087010f43fb0ee41ddc24f84a7848f18722ef0441092116fa3d3c2dd8ec11644393c581969025d43c34590813f163c3bb0779192732523bb40760e821d1e3a88bc917d230546538ca3993f327458240168d40⟩,
⟨2862,0x4801ac020004,9,0xee332500068c9304380872649cc948eed⟩,
⟨775,0xd4e84001d00e106d03601a20710358170062004,53,0x56e243e0a28c33022f07f253841e68f4f060e2f8c5f603b516fa34105ef0394197a30e497612ea1f364b0c5970014106624b838a848f159c22ec4708edc1dba323c77600ec2f245fc0bfb800006983b8800c8b221a805824016982a329c651cc9f993a⟩,
⟨3151,0x6a742000e807083681b00d105801c40d605c,39,0x195018819280adc108c771937527e03e44a16990a2bdc55e84f096102b663de07bf8e401c9e3d3c5de8bbe175e24844910307069803b0c15194e328e64fcc9d1609005a350000c8b2d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨3934,0x353a0f107083440d6004,21,0x3cd049408b861c8b2e1a08598897816a81dba323cbfb994e328e64fcc9d0d4000000d307710019⟩,
⟨2861,0x1a9d08003841b40d806882c00d605c,18,0x7608c4f16443c347af0b2d1de43a087478ea230546538ca3993f327458240168d40⟩,
⟨3151,0x6b243500c806082e016007903881ac0b0050,18,0x5d08fec32501fd87710eee187222087608b7d16443c5c076179230546538ca3993f⟩,
⟨2846,0x353a0f107083440d605c,2,0x7af0b1e⟩,
⟨4137,0xd64e9bc1c20da06c81c40d6050,10,0x5be8c391e9e59b0b7880ec30546538ca3993f⟩,
⟨807,0x348412808803041620710358140092037018008003e007,9,0x2660458089020a0327117623841a600ec⟩,
⟨775,0xd4e84001c20da06881ac0b8004,63,0xe6c5970394197a4b90b2e0c39064e1950c940692157448387719211242e3e44c3e988332142784b080f781efe393c7a78bbd177c2ebc397892112442f4c1838b2d20523b880000019159c0d3076e0c8f01d85e14bdc97f01d822c887868b1e1de43a087478ea21a805824016982a329c651cc9f993a⟩,
⟨807,0xd4e84001c20da06882c40d605c,71,0x1f3018e01a315740f8486b15d007a464487c896cf285237c4c8301d532a8562cb0815b12b685bc47bc0f7f1e9e2ef45df072f124224885e98bcd12ee2b3845d88e106983b746478eed1dd803b0bc917f71d822c88b04982a2d263410b480e4013c255e87278b0325d42c846a00f0d163c3bc87410e8f1d4404fc183994e328e64fcc9d002d⟩,
⟨775,0x6a742000e106d03440d605c,24,0x32503bb80d79029273a36fc596832725d42c8418380ec2f246538ca38d401e1a2c787790e82327e64e87478ea2⟩,
⟨807,0x1b23cd103841b209003881ac0a0005,13,0x9211e9e123c9d18439035e6498076179230546538ca38dbf⟩,
⟨2861,0x1a9d08003841b20d105801ac0b8005,58,0xac843928301c5424790e912463e2c5e013a31e9e1fd05be818118723b8c7771928064e4ba85908edc1dba3bb477600ec2f245ee47608b221e1a2c787790e821d1e3a886a0182a329c5b94af709301a9637541838d9d328e64fcc9d16091b7e5124b3009e12af4393c731002d⟩,
⟨2861,0xd4e84001c20d906882c00d605c,35,0x4e8c2b70f4f04802df461c8ee20000006459689ea13c2393c7311660069803b0bc9182a329c651c0168d401e1a2c787790e82327e3a3c7510d4b1baa0c1c6ce993a⟩,
⟨3979,0x6b242000fd07c83a01c20db06c030416e0b005001c40d6060,18,0x5840df11efe2c7071f8bc02b1c50e4ac60edd1dc003b0c25994e328e64fcb7296ff⟩,
⟨6483,0x5c01c20d103c81c40d6004,10,0x59712e4091e30e44908b7d01d835007710019⟩,
⟨6493,0x6a742000fd070836c1b00d106081c40d6004,41,0xd041a224bb071f8b08165c10f44a0848f12462ef87bf97022e0857a077198e632243e44c849906321458407a7995300323b7076e8ee001d8612c7608b221a8060a8ca71947327e64e8af716ff⟩,
⟨237,0xd4e84001f20e106882c00d605c,53,0x7f401da20cc4a781d5312a248c0ce190632142f00ac60f8b2c203b7076e8eec1d822c88c1516e52dfe5a40720157a13d427847278b0325d42c846a0013f32ba2cb44980d4b1baa36741838f0d163c3bc87410e8f1d445824ca71947327e64e801680ec⟩,
⟨237,0x6a742000e106882c00d605c,35,0x6498c9404391ddc123c61c892116fa3d3c07692ea164204fccae8b2d01d860a8ca71609005a35007868b1e1de43a087478ea21260352c6ea83071b3a651cc9f993a⟩,
⟨237,0x353a10007083440d605c,26,0xabd0bc01c9e3d3c5d78921124425dc07696e5060e3c3458f0d401de403b07410e8f1d4460a8ca71947327e64e8b04802d⟩,
⟨319,0x353a10007c83841be07103581700a0030,52,0x23c43b8c3fa05bb03380c7000003e104660f485ff8d042d5c37c41a60edd191e3bb477617f70e5e2a844f08bcd26ea4b0ca09112e2b685710b7895842b123de05de8f7f177c55e87278ec1164403b45d7892230546538ca3993f01d864e8b04802d⟩,
⟨319,0x1a9d08003e41c207103581700a0030,46,0xc9406541dc60c402b70f91165c0064590969e1c8a04fc961937527e044b8ada16f132145610ae0976b2b125680abd09e11ef03dfc7278bbd177c2ebc491034c01d803b4ae20ec116445824016982a329c651cc9f993a⟩,
⟨469,0x11883841a00c105801ac020004,6,0x8ff92c31f222cb800c9866⟩,
⟨775,0x353a10007c83841b407103581800b8050,44,0x23c416ec3fa0ee32d5c10f49618e3c1c8a3bb041995b42b883d6caf4169e16420754c85048f12ee03b4af71912320c253cc8599052c205bc46ec8952027e03b07608b222c1200b4c15194e328e64fcc9d0ee0⟩,
⟨1467,0x6c8c2000f906d03601200710358184062005,14,0x8f107f41dc664a0c93043916063bb0ca7194712ee123c41980ec⟩,
⟨775,0x1a9d08003e41c20da03881ac0b8050,40,0x2bf850c0a1f12c30b760c1c7ad95e82d3c2c840ea991232166418c82990a2c2056ccada16f11dc003b4ae20ec1164460a8ca70977091e253caf70dd912a404fc0761947327e64e8b04802d⟩,
⟨1467,0x2000fd07c83a01c20db06c03401820a0,10,0xb81143e2bd06398c891909320c5840af716ff⟩,
⟨2846,0x35921f908003f41f20e8070836c1a00cd06082e81600910358184098028,27,0x1a48a0a86ad23de1fd0b821518238057a0b069430194a6448c561906321403b0ca3993f2b8857b8b6b16e52dfe59c42dd92c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2846,0x1ac908003f41f20e8070836c1a00cd06082e816009104001c40d606102600f8050005,39,0x67846008180fe8506ca9811c0286047fcc561866322c5854b8215a01efe2c3c79d95c1163c39604708edd1dc05e48c25994e2b882ae85670bb701d8651cc9f95ee2dfe36fc2dd92c3⟩,
⟨2846,0x6b2449410007e83e41d00e106d834019a0ba058024410007103580f8050005,26,0xc8398e42b8238f879d8df116182c207bf958e2af4393c58f12c31dba3b80c25994e2b8858245db80ec328e64fcb7f8ce8⟩,
⟨2861,0x197708c03e41c20d903580e0040005,13,0x4c05d415f461c93a32ce236fc1a619291dda3bb8c941926⟩,
⟨3979,0x1a9d08003e41c207103581700a0005,50,0x8a04bd0afa30e4207937523c616ec59687f41dc63bb8c94192608722c780850b211dd864a477697922f3e03b47608b22305465384bb848f129e1c5449f0941125c20cc6ec8bb712a404fcb04802d01d8651cc9f8d4b1baa0c1c6ce993a⟩,
⟨319,0xd4e84001f20e103881ac0b8050,29,0x322274636fc2dd92c3165c3e2c6a58dd5060e3764497071512a4123c09f8ec1164403b06ce979230546538ca3993f3274582401680ed⟩,
⟨775,0x9282300c804c01ac0aa004,9,0x2400b6c30e42b70ee2000000641a600ec⟩,
⟨3979,0x5c02300c103881ac0b005102480e0032005,10,0x49487150e5e013062482ea06983b7076e80ec⟩,
⟨4578,0x3593a6e12503e41c20db06c81ac042019,25,0x1332af427843fb0e4f0ea21c543b08ef201d85824b728dbf060e4e8cb388d4b1baa3674bc9194e328e64fc7770ee2⟩,
⟨4578,0x6a744940f907403841b60d906802440e206b02e0144070019,42,0xc32902e312826cc7f6008008281fd8379004c0242478832a19281dc83b88777193418723e2c18c08bb11c20d30076182a2b8812c496196091b7e0c1c9d196711a9637546ce9792329c651cc9f993a⟩,
⟨6493,0xd4e89282000e106402601220710358144030005,24,0x20ca3f1880812cd2af434103fa0e4f188606046230c391ddc64a02bf856e01d85ee4ca71947327e64e89619609⟩,
⟨4578,0x353a10007c83a01c20db04881c40d605c,22,0x8f105b632ba0c1c9d196710b7603b0bc9194e01da04fc9619609005a24c06a58dd51b3a651cc9f993a⟩,
⟨6494,0xd4e89282000f907483841b209103881ac0a2005,17,0xf8b256816d8cae93a31b7e03b0bc9182a329c651cb048eea29e664fcc9d0eec⟩,
⟨6495,0x35920f907483040e206b02a8144032005,12,0x1f16171095a05b601d85e48c15194e328e53ccc9f8eec⟩,
⟨6494,0x353a24a08003f41f20e9070836c1a009103881ac0a2005,16,0x2b1855e871d0e4f1cb06574caf995e258658246a58dd51b3a5bfc775193a⟩,
⟨4578,0x1a9d08003e41c20db04881c40d605c,35,0x24984858c3910664e8c72c0ee200280c1c00c995e29e63ba88f109301a963754b6b0ace1176238477600ec1b3a5e48c15194e328e64fcc9d00ed027e4b0cb04802d⟩,
⟨6494,0xd6489281f20e903881ac0a2004,21,0x9e11c9e0cbc6230014187253cc7750ec1159c22ec470834c1dd803b0bdc994e328e64fc7710019⟩,
⟨6496,0x353a1e008003841b00d005001c40a2049,10,0xb55169a1a0832f471e8e3c18863104623193a⟩,
⟨6497,0x37ae26707c83a01c20da06c034018209103580c0052004,12,0x63815b83b212b31f220754ac5957a06983bb02588019⟩,
⟨6496,0xd4e89282000f907083681a009103881ac0a2004,44,0x32503b8c2740f9130fa08d4ad215ee0adc2edc5c78e581a5434d83a40e4f32c220cc42380141f3630e4cb015b432bc3b880000019159c22ec470834c1dd803b06ce9792329c651cc9f95c425865824b78993a⟩,
⟨6497,0x353a10007c83a01c209103881ac0c205c,58,0x4e08f8c118227f0ab715d4242e54bc4530f3b0d242c207ad95180cf21ab47bf95e82c1a5084b5716aa3224642cc50943e320c6414c85169e2c2057b865e8d041bb233206850d301a6c22ec4708edd1dc003b0c25994e328e64fc076813f258656d0ae21609005a5bc4c9d11e2⟩,
⟨6498,0xd4e87383940fd07083741b40d0048821c0e2051,4,0x163a5a78b6f993a⟩,
⟨6499,0x1bab07e01c40d605c,4,0x177a37647bc00ec⟩,
⟨6500,0x6a7449410007e83e41c20dd06c021c0e2051,17,0x134032124284ac91594224a5aa8abd0d041c9e33086640cbd2d3c5b7cc9d176b⟩,
⟨6501,0x49410007e83e41c20dc06c0340140060,5,0x158c2af438f07279609⟩,
⟨6497,0x353a10007c838412207103581840b8005,12,0x32ba4ad0a798eea32c2311872c0eec327e64e8016813f⟩,
⟨6496,0x1a9d08003e41c20da04881c40d605c,26,0xb550e3d1a0863986611909197a5648b4f16df2af46594727996132c04b0cb04802d01da04fcbb59963328e64fcb78993a⟩,
⟨6497,0xd4e89282000fd07c83841ba0d804801c40d6051,13,0xee332503e48c9304380872129465e99642d3c649cc948eed⟩,
⟨6500,0x1a9dcbb84001fa0f907083701b006b0300170020005,28,0xea09bc1b286690a7015f408589ea081e50489ba93f00edc2784cb28e4f32523bb407617922f3e6538ca3993f3274582401680ed⟩,
⟨2195,0x1a9d08003e41c20da03881ac0b8010,37,0x7f40242224c775056216063960695074832c83e487718eee3250649821c0439165c3bc8c9399291dda03b0bc9182a329c5824076996132c05bc409f9963328e64fcc9d002d⟩,
⟨2195,0xd4e84001f20e106d01c40d605c,32,0x13f82c205df0f7f2d5c37c4722958c2af427846820e4f094e126c449996132c05bc476e8ee001d860a8c25994e2c1200b40769963328e64fcc9d013f⟩,
⟨6496,0x1a9d12504001fa0f9070836c1b00d003881ac0a2011,16,0x1c8a5630b56157a1a08393c253849b01d860a8ca71947327e64e8b0496ff⟩,
⟨6496,0xd4e84001f20e106c01c40d605c,30,0x20785bb063016d8775056216063960695196408722cb8cb0034c32523bb4076182a329c582401680ed027e4788b7f889332c6651cc9f993a⟩,
⟨319,0x6a742000f907081c40d605c,34,0x2be84391f16127c4f50c3913c23bb87279928160606bc18393a32ce236fccb00d4b23c43754449813f32523bb40760d9d2f2460a8ca71947327e64e8b04802d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2195,0x375624a08003f41c20db06802000f206b03001600aa030,33,0x4b30aa64dd43b7010a1c7c0064c730f9132366470afb92192b125c04b820a1f0a8055e84f08e4f1dda5e48be916092dfe3cec54a1837329c35c855000ec⟩,
⟨4578,0x1a9d08003841b60d903881ac0b8051,47,0x4b3467807f40adc65742b102d4009802002701684021432f46820322199034287338e581cbe1d20449888212b22a446df9792305460dcca71609005a03b478b9963328e2a805de00ec1ae4352c6ea8d9d1e9e04fcc9f993a⟩,
⟨6493,0x1a9d08003841b607103581840b8051,43,0x4b3467812c30fe815b8cae856205a8013004004e02d085ab00850882197a34101910a751990342872c0d2a0e905e48c151837329c651cb04802d1e2e2a805de00ec1ae4352c6ea8d9d1e9e04fcc9f993a⟩,
⟨4578,0xd4e84001c20db03881ac0b8051,30,0xb95159e2c2457dcc89191731c6638872295892e025c1050f957a13c2393ccae91e22dfe3bb00761609005a03b4cb199471e9e04fcc9f993a⟩,
⟨6493,0xd4e88c44421ce0e504001fe0fd07b83c81c20de06e03681b00d005e02dc0e2051,19,0x3e4481f91fa1a0234086820cc22d0432f4bab16972bc45ca8b65159e2b2a64fcc9d1912⟩,
⟨6496,0x353a22c0fe070033c19c08003fc1fa0ef07283841b80c105d02e016e08003881ac0a2037,30,0x4bb865728601950349043d3250484c9068ee923dc54d06820cc2094a546c65e95e616585cec07617d2329c651cc9f993a2bdc562455d0ace⟩,
⟨6497,0x1c00cf067028010007f83841b80c105e02e016e08b04001ac06e010,12,0x12ee195ca1806540d2410f4c941213241a3b8c0761589⟩,
⟨6493,0x6a742000ff07e83841bc0dc06d03601a00c105c02dc10007103581800a2037,42,0xb65111c2db855c8b09951823de3e44cb08cbd094e330868215362d605ca8cb015da2bea57dccae9912322e6320c5e98ac30fa6284c4198e631c66388c738e451dd85f48ca71947327e64e8af71589⟩,
⟨2845,0xd4e88c42000e106f036011407103581800b8051,56,0x246251d88f78bcd207c54d091d995419f257d458e968231c8632cc8d970e2bb462f899f133f26804cdc99e9125214200647c8985a314257b8ac494062b2a5b7c6820cc2197a5a78cae8a1f2af427847278e4023c42ef07a7813f01d803b4b04802d32c6651cc9f993a⟩,
⟨6484,0x8e03841820a1035817009a010,11,0xd9405081080cd22cb820792c30edc64a477680ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7200e001b8036006a00d00198032006200c0017802e005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00191ebc654c183995e0030005c00b00150028004c009001100200c88007800e001a0030005800a03aa2cb80048008000e00180028004000600080008000 else (if page<2 then 0xe801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c275806200c2018002f8b5300bc017402e005b00b4655802c805800ae015802a805400a601480288050009e0138026804c0932012c02500490090011c0230045204e011002180420082010001f803e007a00f001d803a else 0x16602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e02180428084010602085b20081010001fc03f007d00f801ec03d007900f001dc03b0075)) else (if page<4 then 0x1e803cc07900f101e003bc07700eb01d403a407400e701cc039407200e301c4038487280e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0017e02f805e80bc017602e805c80b8016e02d805a80b4 else (if page<5 then 0x26804cc0990131026004bc097012d025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd01f803ec07d00f901f003dc07b00f5 else 0x2e405c40b80b1e02de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b60568596815902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a5014932be05200a38146028a05100a18142028204f87c5813d027804ec09d0139027004dc09b0135))) else (if page<9 then (if page<7 then 0x36206c01ed01af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba0173 else (if page<8 then 0x3d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c581899603bc07740ee01db03b407640eb81d6064e2c840ea01d303a407440e801cf039c387c0e681cc039607280e481c8038e15780e307f3038a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6036a06d00d981b2 else 0x45808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c10302050408080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed)) else (if page<10 then 0x4d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc117022d else (if page<11 then 0x5580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d else 0x5d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad)))) else (if page<18 then (if page<15 then (if page<13 then 0x65e0cb8196832c06560ca81948328064c0c94192032306420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c20183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed else (if page<14 then 0x6de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330 else 0x75c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca048307260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b88370)) else (if page<16 then 0x7de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af else (if page<17 then 0x85a10b0caa042b085410a42140427084c10942120423084465842108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f0 else 0x8da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e))) else (if page<21 then (if page<19 then 0x95e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c0497092c125424a049309241244248048f091c1234246048b091412242440487090c121424204820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e else (if page<20 then 0x9e013bc27704ed09d813a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0 else 0xa6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f1)) else (if page<23 then (if page<22 then 0xae015bc2b7056d0ad815ac2b505690ad050fc2b385660aca15902b185620ac215802af855d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc2990531 else 0xb5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be90f10af815ec2bd05790af015dc2bb05750ae815cc2b90571) else (if page<24 then 0xbe017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b884ad02e185c20b8217002df85be0b7a16e82dc85b80b6e16d82da85b40b6616c82d885b0 else 0xc5c0500316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c365cf030d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f1))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xcdc19b4336066b0cd419a433406670ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f else (if page<27 then 0xd641ac435806af0d5c1ab435606ab0d541aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034106810d0019fc33f067d0cf819ec33d06780cee19d833a86740ce619c8338066f else 0xde41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b3)) else (if page<29 then 0xe641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6438c07170e2c1c5438a07130e241c44388070f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f3 else (if page<30 then 0xee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a0733 else 0xf641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba0773))) else (if page<34 then (if page<32 then 0xfe81fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b3 else (if page<33 then 0x106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f5 else 0x10e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835)) else (if page<36 then (if page<35 then 0x116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a225044908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b0875 else 0x11ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6) else (if page<37 then 0x126a24d04998932126224bc497092d125824ac49509291250249c4930893124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f6 else 0x12ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936)))) else (if page<44 then (if page<41 then (if page<39 then 0x136e26d84da89b4136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb8976 else (if page<40 then 0x13ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8 else 0x146c28d451a0a33146428c45180a2f145c28b45160a2b145428a4cae8a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f8)) else (if page<42 then 0x14ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37 else (if page<43 then 0x156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a77 else 0x15ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7))) else (if page<47 then (if page<45 then 0x167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e03b05950b290ce22ca05938b2516482c8058f8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416042c045800aff15fc2bf457e0afb15f42be457c0af7 else (if page<46 then 0x17042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a90b5116a02d3c5a70b4d16982d2c5a48b48168e2d185a28b4416862d085a08b40 else 0x17842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b83)) else (if page<49 then (if page<48 then 0x18002ffc5ff0bfd17f82fec5fd0bf917f065605fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f804d98bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc3 else 0x188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c01) else (if page<50 then 0x190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c550fbc31506298c5218a231406270c4d1898312c6250c491890311c6230c451888310c6210c41 else 0x197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e06a91936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e32186428c8432a4320c6410c81)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x19fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf else (if page<53 then 0x1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b069591e2163a34a86948d281a4e34988148d25164434902de0c4f1a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d00 else 0x1af235e06bb8d751ae835cc6b90d711ae035bc6b68d6c126035ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a80658869f8d3e1a7a34f069d8d3a)) else (if page<55 then 0x1b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b483e946d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a else (if page<56 then 0x1be437c46f80def1bdc37b46f60deb0cf237a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb6376801680ed1bb2658c09f8dd81bae37586ea8dd41ba63748cab8dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db9 else 0x1c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df3))) else (if page<60 then (if page<58 then 0x1ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c72919551ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e225c38f471e19651c7638e8ca78e391c7038dc71b0e35 else (if page<59 then 0x1d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e71 else 0x1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc02c9867001d81c203b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb1)) else (if page<61 then 0x1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed else (if page<62 then 0x1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f16563d747ae0f5b1eb465687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f4432a23d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d else 0x1f583eac7d50fa91f503e9c7d30fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b)))) else (if page<69 then (if page<66 then (if page<64 then 0x1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad else (if page<65 then 0x205a40b0815902a205040988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc8cac8ff11fe03fbc7f70fed else 0x20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c82110411adc410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e)) else (if page<67 then 0x215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d else (if page<68 then 0x21d643a887490e821ce439887210e321c4438487010df21bc437486e195021b6436886c90d821ae435886a90d432b8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad else 0x225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f021de43b887690ec))) else (if page<72 then (if page<70 then 0x22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912d else (if page<71 then 0x235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e else 0x23dc47b48f611eb23d447a48f411e723cc47948f211e323c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae)) else (if page<74 then (if page<73 then 0x245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef else 0x24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f) else (if page<75 then 0x255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f else 0x25de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b325644ac495812af))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f0 else (if page<78 then 0x26de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330 else 0x275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e603419397272c4e549ca139327244e449c80b23271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b89370)) else (if page<80 then 0x27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae else (if page<81 then 0x285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee else 0x28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f05bb287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e))) else (if page<85 then (if page<83 then 0x295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca45148916945220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e else (if page<84 then 0x29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad else 0x2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed)) else (if page<87 then (if page<86 then 0x2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d else 0x2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d) else (if page<88 then 0x2bd457a4af415e72bcc5794af215e32bc45784af00b2c2bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad8995b2b6056bcad715ad else 0x2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb)))) else (if page<95 then (if page<92 then (if page<90 then 0x2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b else (if page<91 then 0x2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b else 0x2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab)) else (if page<93 then 0x2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c606bb17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb else (if page<94 then 0x2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a else 0x2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b))) else (if page<98 then (if page<96 then 0x2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab else (if page<97 then 0x305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb else 0x30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b)) else (if page<100 then (if page<99 then 0x315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b else 0x31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab) else (if page<101 then 0x325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb else 0x329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 36, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6500) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6479, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank48599) j)) : ∀ i<6500, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
