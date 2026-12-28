import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1b02a201d920010f040b080332dc01cf0220040a0603378a010703bc042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010133ac1010660402018f1058080667060102b250302d1651060130ff02d11078061a4d070101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a9010503a038040321050130a303b357201d050101802d13031d181c070133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a050202d0110f11450503255b02021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,509) else (if page<2 then (0x32a77c0460070950070232d35720030732d367104039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040701990f09030735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060202b30180121b1320060303d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301cf2109020420060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c030020501af30110f031e060230a102bb01801f10410603318a018040200404318a01800206018802ff31a4020460411f1809032d02a530e62f100839600804019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070204872f8503f60c11140b070301c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090201e01807030e050204872f8503b3231d1430070303c4041c1904032f9902891f09030520100f0a27130425100c100231a901802f0e2238060330e002cb20510f07290703018732ff38019f09110e082109042f8501eb04400c307f0901030420100d0402e933b40c022c300f0a07020e0b041c0f11030d0f060332dc01c0160a10010e070303c520020518031d0704041802951c0341531d040309042a030612040602eb3487290c1001020c0903050b00,635) else (0x1c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080333fc6122030503c0042510040331863b040801991c0c070301c11f180705030c07012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0101e01008073c0502380102202002021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c01032f8502b301e11e040404872f8503d1093908071008090301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f050201c0200f10030c06025b019d329b7c11180603019f2138030501c020180708070507013c0102039d300c03240502328c08670303202002021c0102300103101002020c0102380103180103080802020404050300,481))) else (if page<4 then (0x35b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050233fb300801c7040301af08093f040301e333c620205009112e080301cf210b0420050331c61b213807180818080301c0270a0e040332c701af0f030534ab0186020635aa07083a040401af110205338c02d3080185040602d30870150338060402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060236ff010806190504019d5b30e672020c2f180f0a100b032d30d002bb2f10080199070533b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f853603c01e0e100603028f2d33c60c0401a10604378a09200304180d04081d0b080c050900,565) else (if page<5 then (0x1c0011f010e050336a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336ef1001070729060301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a20030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b702052f85028b02160201a61a2511090504a80f0709040301e32d01f72f850494120507080201c0011622040301c0011f18040401c02117030436e3380505120106070204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090201e10a0c083c050233d16122030333fc610310040433fe07020e040501a708020707020f070334b3018612010e380c050800,592) else (0x2850804032d050403860d0102071206071108070b0231a93001873a07010624080130ff02ca03041107060b03130a1f110f062d162312012d33f901df120e050301c01f19030430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b0230df1f18086e331807024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c240402038c0441060e07060236da2503350403601f03060b0c21070332a55940241b091803180901039538040612030315080104872eea1c03a90188050233d010285006160438080231b8019f18030431e740300e0a1806030189018734c80206061711080332d458680f04033001cf12120c30060201e0130c032d05022008781f0403338450204709172807022e2d33af01803e061427080258575006130708111f090201f92f8503ea0921050301c10e12030301e302a42f8502d80192200a070301c0010e11040433c6112f0a0707031e08100609081b0204011e12022f8502b301b7092f050336d7071110012e06032d33fb01b73018050333ac0976030202111014050a00,620)))) else (if page<9 then (if page<7 then (0x31865b20083d1b060231865b200838061a070231b83740490403318a018002052eef02b35d23083817070232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050101b501b5019d2f8502f2413828080232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201b43293441b1205022f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f16011013e0602028f2d01f9308601db21071c20082c0b0232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a201914304042f8503b31f0e1302010c2009021f01402830050332f003a641071424060331b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f08110724050700,635) else (if page<8 then (0x1b1020e020d053c070202860332060705040291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f0502368f381f060a5c060133a3045d0a0557060102b343020402db1b3d41040201b632fc2040180f13070202f63d380952050102ba33bd145324050202a7319510085e16060233a3045d0a0c5006015b30fc02d2110e423e064f0901038131c108491f061b070233d1610f0c4b050133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d0202d231d8107e2205022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050235a9083860040333a34c030c1018060201b52d33d004019405042d31d101f807113057070401e12d33f25a1c090f070236e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c06035b34d60702077e0a203c050a00,602) else (0xe0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060700,450))) else (if page<10 then (0x19c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f080201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601380102180102300103101002020801023e01031e0208070400,472) else (if page<11 then (0x180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d201806022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a8100a0e050332d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920030501d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b6231820071809080800,595) else (0x31b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721060101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e09035b34ab0801c0040433df01dd020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110807051c080a00,513))))) else (if page<18 then (if page<15 then (if page<13 then (0x1b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050401c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0101e0130507052b06025b32f5107e3b050333ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204090400,453) else (if page<14 then (0x4872d31b6045c41060304872d31b604702d060331861f1c04019c21060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010160010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020003860d010202033030080131f3120e3e3a260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c02222030050401a040100807030c07040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f1f0a0800,450) else (0x20023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d101052d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c410c080c0800,425))) else (if page<16 then (0x10010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180023e0d0400,435) else (if page<17 then (0x2e930a302ea090f031610082d13480c012c01b401f831a60304290713383e0b013b2020360f0f3d070101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e54030222025c40011e051b0504012c0b15340f022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060132f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c0301018001032008380f0400,509) else (0xf091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bb7010124e1f09013709022f8501eb0180601f0903062f090233946d13601f03152908022e01b501f72f8501db30480801852a210b022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030101c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012f8502d91108090719101909022eea1b01bb0196193128017709012eef03aa081376050131d0071107090107073f090301e302d130f60721010e29162a500b012eef03aa083e4b100600,552)))) else (if page<21 then (if page<19 then (0x4892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030101ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f020333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090230861b02d801823018060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f018110e010915110800,416) else (if page<20 then (0x28010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b0133ef0140410311270702038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c02018070302140700368f01010180010131fe01b04f060a50110700,474) else (0x1c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440150300,471))) else (if page<23 then (if page<22 then (0x2f8501ba01b91739016f070133d6126e0301121b53030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41060133d130042d163d060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c30060101d8081f060a2006022eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31003042eef02ea211f0927060303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c010170300,484) else (0x2bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a020401b709011618050210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101c1010501c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a6f180800,501)) else (if page<24 then (0x39a01050396010503920105038f0105038b3c020434d43503091805012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d77908070907410801028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d4516e030333e767020432f5304f1f040335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030133d010413d232f060130a17201e8093f2246070201ff061220040234c2087803030851271f040234b3770f13160502028f01cb2f8502e2415f0828080132be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f0402400102082002012f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018190700,456) else (0x240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f030501806f10060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f3c0309181a0600,413)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x20010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d0601308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe01090813050204401b0300,463) else (if page<27 then (0x20838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d231f080135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f04012ef202d303130a031308165208120c0101c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b0403043906012001030408381d0400,502) else (0x318a018708022f200602318a01800806331f060202bf019c31d43c4f3009070232ac01804708350503432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503180701318a01800e290a20060234eb3f0808317f0603018041023c040334881b023c5f200a0702018040013e040433b301ff212136103007040180411e2005050301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c4738110502019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a1312380a080335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e090701308501f601f1182711070504200a000180010132e102cc01850e4c05015b33c5086d040335d81e384704031e0240030120010302043c03012008381f0400,572))) else (if page<29 then (0x329c060204328804084f040232b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a084804032eef03b30204329c0602043288010502043703032eef03bb020432880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e601800f0838111f0901370a010180601f03020c060201eb01e01f060b050203d92f8502b21b021c601f0909030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac01804708302106010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f20022f2018200800,495) else (if page<30 then (0x1c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e0301018001032004020202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b3084f20210600,419) else (0x100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a300707050235aa1237010605240700,393)))) else (if page<34 then (if page<32 then (0x32a93d02022e338f202604021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e01091708270800,437) else (if page<33 then (0x33eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717120602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030130a302da40030333ad070946040233c6010333983d43280400,465) else (0x34b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f0701039a4812030235a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f1008290600,453))) else (if page<36 then (if page<35 then (0x818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d7030301e333cf080187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f0140290700,414) else (0x35af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010131ba021e7404020c044003013e010132c214020210010304083803011001030420202d0400,432)) else (if page<37 then (0x33c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d0132e102ca031c060b50070e0b0803250d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040230e101a857060a20060201ff030607110f060201f7080622040302e833f60810040401ff060a180811060132f10e224e220e1207022f85028b01c01f20030e07012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b420608300700,596) else (0x2fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010333ae01042eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a0601018901b433ad211010070e030707290c0102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac350505174817100801038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a902043293670709310500,449))))) else (if page<44 then (if page<41 then (if page<39 then (0x1e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0133b8010371329b4b350401018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be020477310500,528) else (if page<40 then (0x1fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f06016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c070709071251360800,534) else (0x33a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d0701339d01021c03020202080f0901370f060b0f1a120101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e1514040334a5018518030401fe01110d0a1606023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d07370900,561))) else (if page<42 then (0x1f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c0720060201fb041111160906015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501019e31e02907070927530801029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370070f1221370700,508) else (if page<43 then (0x1d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060133ac01043381067a030232fb40710302019d309101c0490710055b080231e03709180851063a08000180010171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f380800,492) else (0x5a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0309092f050101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040e0f040201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc03111304190601019e2f854601c518186810084f050b0136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b11613a0800,504)))) else (if page<47 then (if page<45 then (0x7029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c021f031d0a07100111070902019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012b01012ed44302b348282021070133d01107060317071a02033b0b0233c93f111003043907020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe01140d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e010182050101803d0200,574) else (if page<46 then (0x2f8502b301800e320503018834a70183071a0f060203d930d90180030531a831080199040301f90611110e050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09270602019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a240702080b1b0a025d01c0112e090810164a400a00,542) else (0x31d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff0184067203030e08022f33ff018a7503010d2b080135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050235ad0184010b1007060234b3010601e332cf018602770f120116090132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108410a00,547))) else (if page<49 then (if page<48 then (0x20602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090134800c04220f1806014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a9372907070927490801140d021518101246080101b534a50477040201e333cf086f4005015b34b60864023e060135b2185f04040202023c030132e1038b3e08040202060202040438410400,376) else (0x10040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b322e0402338c080204339301402130050102db16014021062a07015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b072807091906013393014039090f06011c184815150e060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a7080642570703180103080602470400,429)) else (if page<50 then (0x35d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060102b33d432d130f060101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c04031010020210010308080803012001031002060301200404490400,365) else (0x33fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea10572e060130e21b02fa40261f060132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010101b501b430a303a3102d060201e17132a008300e22070103d931e101870302019d31d9503f04025b01b333c6221d20490700,542))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x31f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d0901200103040808030131d501e0100f410116200802600103041c020210010333db18090f0304031c0a100a02700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae4c0500,436) else (if page<53 then (0x40418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301339d1f066a060f060230ec02b11f03064e19060b040b0b01018001032008020202060202040408030101d718100302035107005a338e070168061b070101f00f030204050201af50020401f00f060318050133d010081c0d0e060132a101e00709083708061309020180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af10041438404e0800,381) else (0x1e333cf01800303028f33d279040e14060101f806011110050134cc1c040756050001800101080102042002011e01011010020135aa1030560a0c06011801021c0408030135af01910f070401060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f301800301038d04030c15050104030b0103120601039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0233f403041807020b1102030a1023240e0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180010131cf0401cd1c04030a3f0a160a0230b71b02fd540920060110021e03011004020202021c030110080202020618510400,397))) else (if page<55 then (0x40c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050101b43386205005091307012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01804808100f1003060b012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d1041040107010441010310311f03022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040235ad7e06030501fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f302022d33f10180030135cd69020235c838020335e818361c560500,402) else (if page<56 then (0x35ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe0105040810060135ad0188020301fe01090b0d5e06000180010104021e0301040802020206180301181b02d1018d040204100202020e100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e10050130d202cb1f760402339d1f1066040235af7c15030235af018b0203339d071870060f5c07002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104012eef02ea40103605017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e10590400,384) else (0x30319090305141c080206070a0705040818180902010e09070908011f080302cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c240802031c090305032d070301e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070230f61f0502020f0f0a10050a0b0208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a010f0907090308130a10162a0b011f0302043807030e2809010711070903050711180903180705040807190709190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090233e8071119070315070301a001901f090f19100f0803030d0f0702030c0d0209110502080a0f021f050c010e0a170111070a025b319702c80e113806041f050202081606081f090308130a10050a0901270c0134c20103135a020231ba1f0504083f070426090135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060135a90f314908050333de09680602060a0701045a1c040204600700,643)))) else (if page<60 then (if page<58 then (0x39301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b0804020206020204041803012801020712160302020e0202040c02020808100301048931e1043d0403028e33ac04402d15060232f3018b020330e101a84f08060a060108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050331e901e001021c09060401e01f0306040401e01f020602ca03041805050501ff030204040401e01f060308050301e01f030905050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b07082140600900,397) else (if page<59 then (0x33a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b01040397080402640500,362) else (0x188010135aa200472040133d010205e04017132a3020330a30104432eac039d030333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b030110010103db31ef0205048831c202085e050202d231e82009470502048831c2020839250e070108010135ea044408060501040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808080301100402020202040301019d31d930203e050233d702770f01690600,409))) else (if page<61 then (0x34d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104002d34e102025b01032d34df02025b010334b301025b34b1020201e333d70180030101e333ce1079040132eb0e122049080601018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04003694010135e301013481010133d30101019d32e6020132d06b0200,393) else (if page<62 then (0x35aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050102cb030408090707020803153e0c0102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e0802319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff730200,489) else (0x33b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab020101807b0600,461))))) else (if page<69 then (if page<66 then (if page<64 then (0x32a101c03003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac07180238050401c0013703042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f09081006042f8502d911090f1907090f090302ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606027901c02e0208071f070302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e601860200,543) else (if page<65 then (0x1af18191004041e120e01090606041c140c0309040f070302d9083007080505070104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b02090709030c1907031c090202c9100f11080710070333c907210f110117070434a3070718022f09070f09027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060301e010080106050331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e0100b04033e07025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d0231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e080333c907070a07072a07040106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb01c0300807210101870900,521) else (0x1c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03060406070709050307121f0703060f070201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d603070907030c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a02510291100f30050301af121f030431d0281703070717070302ac210137040402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f070307110604100f3803051220060106050301d70a1a04040302d90804200c04060402ca460307110505019401c0042c010303070302b81f021e040602b423020b131a050208031a1f05010805021001d010080a0706032e070a020389020305170304030509020c2402080c030c11100309030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020100f050501870700,499))) else (if page<67 then (0x3f0307070709060301b718240507050212061a10040301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a07070302ac070711090f0b0601210a0201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401b7180821040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c001370304081c0c190404018801b60a300807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f19100f0a01870a00,515) else (if page<68 then (0x5b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060101a31d020502a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030432a101c03008040401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c938020502b3013903061001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063807070709071201870800,474) else (0x318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060107110709010818070202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f08024f01b0220e12050301b728080a040302b1070831040402b8081021090e060233c907110e11050402bd100206110e0208070504110707020b041907032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c110304030c09030920040808032d32f901df030531c401b60a1f04050a0e020807120604070402a5030801c107073a04057501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f01870a00,482)))) else (if page<72 then (if page<70 then (0x31d501b3019f4104042f8501a201b007182206042f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0201880800,566) else (if page<71 then (0x1030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d1120703021329071101880b00,474) else (0x2f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e02040705021a0f050407240c030402891008071905030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b0115070102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b3370920040213029d0e01091b130a1f0902319802c927180403080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c01890400,473))) else (if page<74 then (if page<73 then (0x2b5010602b0300c030918060101c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f70c0222018a0500,473) else (0x2b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2003050183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d0101c0031d030d0f0602141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8300c030918018c0700,403)) else (if page<75 then (0x1c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a030308060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af300e010918018e0700,419) else (0x1f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e020807060202060202040418030131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e31003050719100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702101802022f8502f3270810050201fb04030d040240010320080801910400,388)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310104001910400,412) else (if page<78 then (0x200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380901960800,440) else (0x2b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab110701400501200103080202022f8502cb0705130207013e090120010308043c030101f807030528050220010308010333ef010401b53393020402af180110040202b00304071a0f0602020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e030809012f8502d208190f181107080140020601990400,421))) else (if page<80 then (0x1bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c020111300601029e241a06041d060102b73c02010918019a0700,419) else (if page<81 then (0x1c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c042908021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d03019d0900,416) else (0x2bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701030411070603080f2109010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff0603081001a00700,441)))) else (if page<85 then (if page<83 then (0x1004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0803010605020a010315090e120b0102b1170118090f11070134a3010d010901030d0a07160a0c0102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b4450301a50400,391) else (if page<84 then (0x2be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d070718060431d101f807110e0220070202b007071107041e070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f030207360602400103100206030140040401a90400,442) else (0x1fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa01084001a90700,401))) else (if page<87 then (if page<86 then (0x404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c0702030c0913080408110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff0501083a0801af0700,431) else (0x1f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c10106030513200601b80a00060240030101f80304030e310601080103021030030102a4021303022501f8030411042d070132ab01f807070a10060201f906051309050202b0010631d101f80711040402b007070a0e02210701080103022002021010020201f80705130a20060102130a061d050101fb04030e27050201ff05011b1d050202041805011a060232ab01ff070a0709060301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a01014008020138080401b30400,496)) else (if page<88 then (0x1fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b0218090101fc0318090f1106011401eb0a0a0d03110c080131cd01fc01020c023003080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e040131cd01ff04180605150608013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101f9060a1719050201ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f8030601e1010601c10702055b31cf01f80106110e0703019907070a07070220080101f807050c11050201e331cf01f80711050402b007070a10011f070102b00711030502b007070a0707041e01b80900,500) else (0x80103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc030306083001bc0700,412))))) else (if page<95 then (if page<92 then (if page<90 then (0x2ab11070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c02021801030808020218040401c50400,316) else (if page<91 then (0x208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020234a7010433d001045b33ce1f030302b70718030333e8010402af1107011001c90600,342) else (0x80103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c030120080801cf0400,319))) else (if page<93 then (0x2d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c01d70200,372) else (if page<94 then (0x8020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b10c0201e40400,304) else (0x1ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f704000402060301040401f50300,289)))) else (if page<98 then (if page<96 then (0x1b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f402a10200,280) else (if page<97 then (0x34e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc02cd0200,278) else (0x1910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f70200,278))) else (if page<100 then (if page<99 then (0x6701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a03970200,250) else (0x3c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b03c10200,218)) else (if page<101 then (0x1533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014003e90200,232) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014333bb0200,167)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6500 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6500, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3375,0x353a10007083781b007103581800b8051,39,0x109041b8ac3130248a0a210d2f318263f0725843d096a32f8b598a3115ae231447597b432c63790b018de2177234c0727159c144e27a4597195c1ec63784caa194f2b1a3974b0f0de5⟩,
⟨6500,0x6a7438010007083200e206b03001700a204d,30,0x41b842413026524a210c38087a310025a88c511d65ed0cb196031bc42ee4727159c144e27a4597195c1ec63784caa194f2b1a3974b0f0de5⟩,
⟨6501,0x353a1e108003841bc07103581800b8051,61,0x158521f258a00d5952b00403c049000fa5187010c862104b71a085524a5a96c52bdc5828b0615b12e8057d0b598cbe32c8649cc9618c1312462d8c4c18f831ee63f077f97a72fce658cb018de217723938ace0a2713d22cb8cae0f631bc26550ac68e5d2c3c37946e313af2d0234bcca78d30⟩,
⟨6502,0x11804f026012006b02c00dc040010,4,0x2c8112c0050f00⟩,
⟨6503,0x5002300e1060828413008003881ac0b0037,12,0x4ca0be422e056209406598a1212d30ef60d707800b2e⟩,
⟨3375,0x1a9d08003841bc07103581800b8051,38,0x5cf8d46327a6374c690ef71dea3c04c5e0c3832c8310065f16b31c98659ccb29681275e371869797a72fce658cb0f0de41bc465705dc8f631bc26550ca78b2e1a6027a472e8de5⟩,
⟨3398,0x69b823009e04c01ac0b0037,5,0x2003563bd47808b2e⟩,
⟨1074,0x6b242000ff07e83841b80da06a834019a0c105c02dc13c09804001c40d606002c012006e010,31,0x47fc971944208646598c609892313054acaf7074731f663f07218e3f1c703924b1f8e5118703518cb38f00165c5e9cbf3996332b86550b01959c⟩,
⟨6500,0x1ac913384001fa0e106e03601aa0d006082e014007903881ac0c0010,22,0x41b84241302510856198c12bdc63f071f8e4915ae231447596031772567051389e9165c6570caa158d⟩,
⟨1074,0x359226708003f41c20dc06d03541a00cd06082e013c09803c81c40d606002d8120036010,23,0x70830c800a083e4b4ca0119641b8c10c846288eb327c3c00bd397e732c62ee4ac68a2713d22cb8cae1954⟩,
⟨1074,0x1ac913384001fa0e106e03681aa0d0066830417009e03c81c40d606002d8120036010,4,0x32c838b89c28432⟩,
⟨1074,0xd4e84001c207103581800b8051,35,0x10c83030cbe1b9e310825b8cc32de85b7c6c20d042df650ecb618dfe1a5e289c4f48e4e1cba3bcc6478b2e1b46658cb0f0de51bc83788cae0f631bc26550ca78d30⟩,
⟨3375,0x118833c12208f,3,0x3e94825120b⟩,
⟨6501,0x2310e703b81ce0de068033c11c04e,5,0xfa5227248ac67e8d01⟩,
⟨6504,0x6c8c3c210007f83f41e40de06e03601aa0d0067833417804e,18,0x82791ff1f4a482ccb296c52a565d00afd95e42d58649cc6e98fb31f063dcc7e16f1⟩,
⟨6505,0x37ae0e106082840e206b03081700b0038,11,0xca82b8041f25a60d70c9f0f001cce12acc1f8b2e⟩,
⟨6506,0x35920e106e03681b20d506803341820a004f01e40e206b030816004001b,30,0x82904240cca04b05cf80200c2a163c77b8ef532921a80c9e8c381cbe4cd0b4088c511d65e9c6328e67095660fccb1995c32a82cb86b00d7b⟩,
⟨6504,0x364610007f83f41e40e106c03541a00cf06682f014004e,4,0x28a265a0b6196b3⟩,
⟨6506,0x1a9d08003841aa09e03881ac0b8051,48,0xcca0ca89650b9f0b1e397c77b069e0d401b18cb4196a06b83c0077f97a7307e3790b018d300eaa399c6820d0a2d6632f866499691a5c2aa47b18de1165c58786f296f11bc418186b00d7b191e34d8219196332b86550ca78ef3⟩,
⟨6504,0x1b2308003f41c20d806a834019e0cd05e028013e09a04001ac0bc04e,20,0x1f40482c879127e1648626058818f731f83e50a2899681dd83bcc77f986032c66570b599433⟩,
⟨6504,0xd4e84001c20d503881ac0b8051,57,0x1052084819940b0032a173e00802c78ef71dea6524c9e8c381cbe4cd0b40996832d419243030d601af62314475835c1de6323cbd38de42c062ee4698075518ca399c255983f1a6c341068516b3197c33246f119691a5c10c85548f631bc22cb8b0f0de532c66570caa194f⟩,
⟨6506,0xd4e84001c20d903881ac0b8051,61,0x15f42e80649c88418770442455840084240cca412837f816000480ca85cf80200b1e3bdc77a9949327a30e072f93672cc85a0446288eb06b83bfcbd38de42c061d546328e67095660fc6820d0a2d6632f86648de232d234b82190aa91ec63784597161e1bca658ccae19542dbe65a0ca78d30⟩,
⟨6507,0x1bab125089443a0e706f03681b00d7067824410e07903881ac0c204e,15,0x1a8072f90b2212a1b189a717522d8a5d5867a104a307e658cc671662⟩,
⟨6507,0x1ac912508c444a21d07383781b40d806b834019e0cd04501e40e206b030816009c020,23,0x53a88d487ff064064f402a012c173e07c42b8196b00403e9477f97a7307e658ccae195415522cb873398ce⟩,
⟨1074,0x6a742000e103881ac0b8051,43,0x4a1c915920b32d65988ba015f4324e6374c7c18f931ee63f0a28996a2d7e5b7ccb419692d6632f86820cc91a1434b83aa84321a603bfccb199361bc8580c6f1195c2c3c37945548f631bc26550ca78b2e⟩,
⟨3376,0x12503841b008b0358120050010,10,0x225993b1f5e64f461c07fd1dec3bdc81d8eff⟩,
⟨6504,0x12503841b00860358120050010,14,0x3ff993d1f5e64ec225193a18703e9877a8eff327864f87800d30⟩,
⟨4245,0x74036019e0c90580280122087,4,0x319c61e084a907f⟩,
⟨6505,0x1a9d08003841b009003881ac0c205c,43,0x63e489094510ffe37f8c9e870f32d264ec2f401f1089615c0c140de415522ee476809810e44399cb5981e6004065a0250092b111a349cb0f0f2a16f460fccb18f631bc22cb86f284321bc46570caa194f⟩,
⟨6506,0x1bd707403841b00cd06482c0140098048822810e07903581840b8028,17,0x12520cca40fc19505e830f6163cc68993d202a1ffc4009031204a0d705548b2e⟩,
⟨6505,0xd4e84001c20d803881ac0c205c,44,0x1bfc514438798fc0bd047482c78801327a30e072f996a25a665a4b5981e6004065a069818281bc837885dc8b7a1da022346938f2a13021280391092b08643d8c6f0983f32c66570caa194f165c58786f28e67⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨3037,0xd4e83e01d00dc06c83401900c105d02c014009104381c40d606102e0120050020,38,0x91d0fcf17ba61e8c4713710cca62a4c5318a531d8022c195108c23a4018037f858f100264f461c0e5f06b85e9cc1f99632c063788cae0aa91ec66550ca78b2e1cce371881d8020⟩,
⟨3037,0x1a9d07c03a01c20d9068033418209104381c40d606102e0120062028,42,0x8271070206053782af07ff06f40b9c02a00b0011613c008a8d791ab259f4b3d8bdd1dfe64f87800da32f4e5ed0cb196031bc465705548f6332a8653c4c089590e442cb87338dc61cea39b881d8020⟩,
⟨3037,0xd4e83e01c20d9068030410e07103581840b8050,32,0x1af213c06ac808b2cfa59ec02a011203e215c05ee81e60040368cbd38aa916f43b404468d271e541c884958f63307e658ccae1954329e2cb87338dc6⟩,
⟨3037,0x6a742000e103881ac0c205c,32,0x116015027804f7002435e46a90ddd1a5215f477a8bdd1b8c65a47338da32f4e37905548722125610c87b18de1307e658ccae1954329e2cb8b0f0de5⟩,
⟨6505,0x6b241c20d904301e40e206b02800f0064020,19,0x4b8009057d1aa44e906ee8c381a523bd46d197a715522de8c1f996332b865505970dc6⟩,
⟨3364,0x1ac908003fc1c20dc06c83401820bc05c02dc14007903881ac0c0050,16,0x2e2c39447260d2431f6629cc6018be287e2604495983f32c66570caa0dc6⟩,
⟨3364,0x6a742000e106c81c40d605c,36,0x32ce4e1469216b303cc0080cb489941b8c5e9cbf3984c1bc8580c6f10bb90e4425204958432307e658cb0f0e4e2b1a289c4f48e5d17ba3794597195c1ec63784caa194f⟩,
⟨6506,0xd6484001fe0fd07083601a00c105b82c0140060,5,0x18fb3180392ca1f9603⟩,
⟨1074,0x353a10007081c40d605c,48,0x1000a082c683750a8e112c08b041f28484b4c9c2940232d40080cb40d24144e56344f48e5d17ba252039104a0130222344958b7a1a4e10c85548f631bc23788795193e1e002cb8bd397b4307e658ccae1954329e58786f28de4⟩,
⟨3037,0x364610007f83f41e20e106c034019a0c906082c00d6060,12,0x1ca65b90c7d190f2ac25588aa60ea91d623bfc78296b3⟩,
⟨3364,0x8c02280f204901b8080032005,2,0x2eb812f⟩,
⟨3553,0xdeb8270130090035817006e004,14,0x108ef6327464f43318665064415f4005002006b864f87800b2e⟩,
⟨5452,0x1bd704e026012008a04301ac0b8037,11,0xc88331844a32743e982be835c327864f87800b2e⟩,
⟨3037,0x1a9dce884001fe0fd07083601920a103581800b8031,23,0x125421e91f2197c55885ee8ea915ae3ac478297b432c665706f20f1c08646550ca78bca165c58786f28ef6⟩,
⟨3037,0xd4e84001c20d805082600f206b030017006e031,31,0x2981ba844b0abc16346920c3817ba2520bd397b41766289c3bd8116327c3c007808ef60352378496994022c3c2aa45970de532c66570caa194f⟩,
⟨6507,0x14008e03841820a104c01ac0b80370180060022005,11,0x2981ba8afa0abc1588597077b022c64f87801402⟩,
⟨6507,0x37ae0e1060828413006b02e00dc060011,15,0x199434f0322017a65ac1ae0f00165c5e9cbda17e7284837849699402⟩,
⟨3037,0x6a742000e106c028413007903581800b8037,34,0x30c85e60b1a64ec266867a32cc112c20f996b17ba04586f0942425a650083bd88c511d664f8780194e32943c0c59717a72f68658ccae1954329e58786f28f6a⟩,
⟨6508,0x6c8c4ce23111607f02000ff078830416e0b104c01e40d6010,31,0x43e439f87d22b2455fc1970179240e3e943ff8ef6327a1634c9d844b00140d7077f993e1e005f38cb18aa92c062ecccae0b2e13024baca6618b6⟩,
⟨6509,0x6b244ce2310e403c41c20d8068030417c0b105002600f206b01b8064022005,38,0x815943b20323aa47d281b01bba30e040087fd0fbc17982eb832e01181160462835c1d623c14ca7194a1e065e9ccb18f6a1552289c597195c32a8260497594cc31302354a9d88eb⟩,
⟨6510,0x1ac913384001e20e106c03401820be058828013007903580dc022005,34,0xb0596e42bdc5d20b7892072bf2480881d80bb0afa65b477f993e1e005ed0cb1960331f863eca9d992c31ee6338c7c992731f0392c5d98e7c144e2cb8cae1954⟩,
⟨3037,0x353a100070836016e09803c81ac0b8037,32,0x243e3e806f0802032dc65b0c93989225d663ecc7c18f731f865a87258bdd1cf8567053799631bc83c702191603176658786f28a27165c6570caa194f⟩,
⟨6508,0x8c02600f206b03080dc022004,11,0xa7417c85e8049815f4000002006b82aa423b0b2e⟩,
⟨6510,0x11803c818407002000c8044014005,2,0x4605e8⟩,
⟨6511,0x6a7419806b0308170022005,3,0x12d00f30cbe⟩,
⟨6512,0x1b23ce884001fe0f106e03601a00cd06082c410e0790358044010005,31,0x5d20b2016c722666444c67192932505ac876815ee18700388561804b0ffe2288a66098115ae23144758eff2f9c658c5548f012d6e2ecccae0b2e⟩,
⟨6513,0xd91e7441e20e903580dc022008,10,0x3ff82622a023b401ae0eff165c5f38cb1995c⟩,
⟨6514,0x36479d108003c41c20dc06c034019a0c1050021c0f206b01b8044010005,15,0x5144b7218fa321e5534ab0956232e265c077f8f051766289c597195c⟩,
⟨6508,0x6a742000e106c0280130079035817006e011,43,0x55888f914cc1d521ffc61c0089010665c8cb78f01327a40ec05d858f0afa65b8cb6047609820d707588f05327c3c00bd397b432c658786f20f1c08642aa45d98a27165c6570caa194f1cba56345ee8de5⟩,
⟨6514,0x1a9d08003fc1fa0e807083601600a00358170020009,22,0xb7214512a9a5acc1d2008b0100002cc7d190f32265584ab10eff1e0a58786f28de41e3810c8caa194f⟩,
⟨6515,0x33a20f107482a00d6009,6,0x17f07ff18705a3c780835c⟩,
⟨6516,0x36460f107482600d6009,13,0x80118700bf017e858f327a3aa4cb9950106b83ac477f8f05⟩,
⟨6514,0xd4e84001fe0fd07083601400980358170020009,18,0xc9e87ff32760224225800a29984baccb91974327c3c00b0f0de51e3810c8caa194f⟩,
⟨6517,0x8c02601200790358184020008,10,0x2a05e80b1a112c005072f327c3c005548b2e⟩,
⟨6518,0x4600f20610208064010005,4,0xa816b42f40aa9⟩,
⟨6519,0xd6483fc1e20e806c03401820a004c02440f206b0308170030005,36,0x6f4157808b033524a40f1861c01f002e21ffc820108123a461ecc8919132ac42b5c475835c1e0a64f878017b42f9c658c5d9995c32a82cb8975903b0afa3c04c9e858f⟩,
⟨6520,0xd37e6902f014808e04001fa0f107083401900bc058028013009104382000f2068030816c0b00380100060010005,14,0x1bb055e078c41bc820187b325657ec7a605022d6e5acc54d007f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6521,0x6a742000e106c0280130079035817006e005,52,0x32f01c8862f02c81ac005c43ff8c3814fc54047548ed032ee3c04c9e858f0afa65d856b88eb1d623bfc782993e1e005ed0be717f83098379055496031ed24baccba9972144e2ecc597196c1cba56345ee97a732c6657078e043232a8653cb0f0de5⟩,
⟨6508,0x353a100070836014009803c81ac0b8037,24,0x53a003c2f4024c0afa0000010197932e465b01ae17a732c62aa45d98a27165c6570caa194f1cba56345ee8de5⟩,
⟨6521,0x6f5c1c20c105082600f206b030817006e008,17,0xa606ea25202af196b32ec65d459717a72f681dec08b193e1e003784a0112d3⟩,
⟨3037,0x1a9d08003841b009803c81ac0b8037,38,0xc550fff32261ffcab1008932e80c80cbc954c1dec06c06f0942425a650085e58bca32d83974ac68bdd144e3c14c9f0f002f4e658cb0f0de51bc83c702190bb332b86550ca78b2e⟩,
⟨5452,0x353a26612504001fa0f106802841300900358170012005,25,0xfff1f4a62a8c89955e2d6e1ffc1d20ef60112022c04001f9327c3c00cb1995c064065d0caa194f17942f2c597161e⟩,
⟨5452,0x353a26608003f41c20a104c01ac0b8009,15,0x8d42be800a00000080aa612d306b858786f28de41e3810c8caa194f⟩,
⟨6508,0x9281c20d804c01ac012004,8,0x32d00bf017c823a0afa0000010035c⟩,
⟨6521,0x9281c20d804c02180d6009,6,0xcb402fc05fa0be42be835c⟩,
⟨6522,0x353a10007083601300790358170032009,48,0xc1819243030dd31ac029f83fb17a930585e70bcf02110d8c3e50cb9032a09860bf017e85ad05f217a056b8e9e06b83ac47798c8f1b465e9cc26196308642aa472e8f692a9827a45ee8bb332b86550ca78b2e00480210cb60de5⟩,
⟨5452,0x353a10007083601300790358170020009,34,0x8ac187b208c644c34f12e525d61b1822599722c3c0c80cba0f1c086455304f48bdd17666570caa194f165c0e90045808032d865e46f2858f0b1a65e8c9f0f00⟩,
⟨5452,0x1a9d08003841b009803c81ac0b8009,30,0xaaf11f229981ffc61c008201065530780993d0b1e65e881d99792d6e0e90045808032d865d0b0f0de51bc83c702190bb332b86550ca78b2e⟩,
⟨6508,0x12504a02000fd07883a01c20dc06c034019a0b004c021c0f206b01b0060022008,51,0x4f589ed13f12884514498414020abc01105fe97c32266086861c02b802e21ffc025849521fc4cd8a4995dd2c5063ecc9398ce318262a8c49188c3224643cc8819132abc555856b88eb327c3c005548b2e2c06587801200202d6e3c04c9e858f⟩,
⟨6514,0x1b23ce883c41d20790358044010005,11,0x12c61c15011d523ac477f8f052f9c658ccae0f01⟩,
⟨6508,0x353a100070836013008703c81ac0b8011,68,0x266c4a8c9e616280abc649c06418b131645f144ea021a0fa442c4abf869e02f2232c56186c60ffe22c0451197029985480a9d8bcf17a22f284c0996c32e464f4b5b80bb0b1e65bccbb002400402b5c46288eb327c3c00bd397b42f9c658c6f20f1c08642aa4b018bb332b86550ca7961e2a98130423b0b2e1cba27a45ee8de5⟩,
⟨6512,0x2500f106082c40d60380130090022004,8,0x2e0c98a66098115ae2314475835c⟩,
⟨6522,0x4a00d60380148098048011,4,0x9100c981ae0b2e⟩,
⟨6523,0x49410007e83c41d00e10680334160086,11,0x32c4915920a31b03e94c8799132abc5adcb598ce8⟩,
⟨6508,0x1a9d08003841b009803c81ac0b8011,53,0xcf331ba3e94c8719132ac43e506820dd31a1e1c3c25a0cbe32f665c07680a9a1ac01408127800000240cb0149029d32dc17a02be996c08ec0d7078297a72f9c60a0c2619632c3c379078e043215522ecccae1954329e2cb872e8f6913d22f746f2954c⟩,
⟨15,0x6a744cc10007082600f206b02e0040010004,46,0x6820cc22d881c3cba00dd32e9a3e5065f155f2abc5588cbd8ed01534358028100120524003c2f419130afa002c0100eff1e0a60a0c260de415522ecc5970f6925d665d472e97a732c6657078e043232a8653cb0f0de5⟩,
⟨6512,0x1a9dd3783a01b00cc058028012208703581840b8005,6,0x6821095198407c00f30cbe⟩,
⟨6512,0x1a9d08003a01c20d804c01e40d605c,50,0x65c94332e2e58f4a28908131f66310c89190f3220552c972954d2aac5adcb598ce832e01a7836319771e003790b018bb325a64baccba8f1c086458782be8f01327a163ccbb000f32d8553072e89e917ba3794bd3996332b86550ca78b2e⟩,
⟨15,0xd4e84001c20d804c01e40d605c,53,0x72232f00b2062f0d600ffe05c461c0a7e2a023aa476819701e0264f42c7857d32ec003c97592d332ea65b0aa60f691cba27a45ee8ad711d63ac477f8f05327c3c00bd397b42f9c5fe0c2619631bc83c702190aa92c062ecccae1954329e2cb8b0f0de5⟩,
⟨3037,0xd4e84001fa0f107083601a00c1058026412208704001ac0c205b,34,0xb5b9563197c57c86610f9407c62c306878d0408122c90833115b28843fb87f7992b3226408c8318eec191e3bfcc06186032c66570caa194f2c064e4c9c28ddd⟩,
⟨5452,0x8003f41e20e907283701b40d0067033417804c,5,0xcba32525948afc96b7⟩,
⟨6508,0x3e210007e83b01b80d805e028013208a,5,0x15fb324e478cc879913⟩,
⟨6512,0x6b2449410007e83c81e20e907083601a00cd058026410e054,24,0x2d7e51446ac98fb21b264a8aa616522bf25d00aad996c2d6e5acc67419541b46580c9c993852c3c40ec6ee8d60⟩,
⟨3037,0xd4e84001d20e106c02c010e07903581840b8005,30,0xc9d993d08963c04cb781f032e02f746b00a7e175a3bfcc2619632c3c37946f20aa917666570597000f1da03aa478e04321e0a3ac4caa194f⟩,
⟨6506,0x6b2449410007083601a00b005001e40d6060,10,0xcb50a272b1a27a472e961e17666570caa0b2e⟩,
⟨3681,0xd4e84001fe0fd07883a01c20d8068030416009904382000d6061,30,0x926123f2d664cbc9010e6123b2478c83191dd30de47ecc94990f321c644caa195e7288a5584ab10eff1e0a6570caa194f2c064e4c9c2903b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨3681,0x6a742000e106c033016008703c81ac0b8005,43,0x112c833066330f44770c601442164834105880cc21a6c0568cb781e6197c3bb0779993e1e005ed0c3019632c064e4c81d8f941cc22f745d6996a270a003c5d98b2e1e3810c86f2161e1bca6570caa194f⟩,
⟨3037,0x353a100070836016008703c81ac0b8005,21,0x196c2abc5adcb598e6117ba40ec78e04322c062ecccae1954165c65a89c2800f2c3c37906f2994f⟩,
⟨3681,0xd9189282000f1070834019a0b004301e40d6061,30,0x658922b241463687d29929325657ec7a60a9a18bc30e07548ed032f65adcb598ce81d623c14c2619631552580c5d9995c2c3c2eb45970ef5⟩,
⟨6519,0x78838414008b0358070030010,3,0x64f42080ef6⟩,
⟨3037,0x1a9d08003841b00b003c81ac0b8005,37,0x17402e9a5548aaf19131f4a65dc6820ea9198405680f8196f03cc32f87308ef517ba65a87588eff1e0a5ed0cb18de41e3810c85d9995c32a8653c59705f5270a003cb0f0de5⟩,
⟨6520,0x1a9d07883841b00cc05c028013209003581840b8005,31,0x43b475481f031a23c048ee993d1f4c198cc9d8d0432ee11282258cc202b465bc0f30cbe1d623c14c9e193e1e002cb8bda196332b86550ca785f5⟩,
⟨6524,0x6c8c2000f107083601a00cd06082c413208a03c81ac020005,40,0x324e6334af5901521b440a87548c38066a2b0c3ff817111443c04c9e8fa6327611282258ad7118a23ac1ae0eb11dfe3c14c9e193e1e005f38cb19393270a260497594cc2d6e2ecccae0b2e⟩,
⟨6525,0x39210007e83b01b80d805e028013208a,5,0x15fb324e478cc6698d1⟩,
⟨6526,0x1a6f0e403a01c20d80668324132087,2,0x80a902a⟩,
⟨6527,0x6a742000e106c02280f206b0308170092005,37,0x18fc28a247746ff00f50e1e64f4257004b01063178bcd17ce3050658c4c094cc175a5acc5d9995c08ec65f0cbc12eb270a4e4c5ee800f1e3810c86f2161e1bca6550ca78b2e⟩,
⟨6526,0x1a6f0e403a01c20d8066826410e048,2,0x61c197e⟩,
⟨6528,0x35939d011804001e20e106c034019a0c105d82800f206b,13,0x16df1de457acb101451325663f0b5996b717666570caa0b2e⟩,
⟨6529,0xd4ee9b82000e106c03341140790358170040005,33,0xa606ea19e8282866223b26600c9e8ac21e022b5c59717b432c665709c9938511a622c4a9008c52a7623accbe0bdd001e3c702190de42c3c3794caa194f⟩,
⟨6524,0x353a100070836011407903581840b8005,45,0xef12dbe57aca28993b273247f4c9598fc32743e8c7d10fa51f4c65f87548c38330265fccbe847632f83ac47828de42c0654eca9016b32d6e65e09758bdd270a4e4cb0f0de5001e2ecccae0b2e1e3810c8caa194f⟩,
⟨6520,0x1a9d08003841b007903581840b8005,36,0x14c0dd4089867a08961988c9d98dc327a32c477b077124564828cbe16b72d6633a0cbc17b432c637905d9995c165c4e4c9c2800f25d62f7478e043232a8653cb0f0de5⟩,
⟨6524,0x1b2311087f82000ff07e83c81e20e1066830417c0b7,10,0xb0515b12dc85d20ba016202be85accb019927⟩,
⟨6525,0x1b2311888b04421fe08003fc1fa0f207883901c20be05e02e016e0ac0540280132037,10,0x52f938a26705b90b0515b128fa5d20ba01886⟩,
⟨3037,0xd4e84001c20d803c81ac0b8005,50,0x9a10fb7266040ec982120726b056a0af716f42bfc5d34afc974932fa649cc9618a4316c6218c7d98f831ee63f07258a272b1a27a472e997829985480a9d8bd117ba3bfc6f20f1c0864580c5d9995c32a8653c5971393270a003cb0f0de5⟩,
⟨6520,0x35921e107883841ba0d805c0280132079035817009a004,32,0x1aa413e830a837d0d400e0c1d6067a24fa1988779193d00143bd83b8920b24243ed47d2989830f663dcc7e0da32f68658c01016f417666570caa0b2e⟩,
⟨6525,0xa603300d606102e013403a011,5,0x3a509680eb07758c8f⟩,
⟨6527,0x1a9d10e84001c20dd06c01e40d605c,57,0x70f0d8231786b00c381a7c29f87548ed02ac4644c00592eb001465f436306a0175a49f472506651de464f477b077124163ed47d018931d623c14c0298283098658c6f20aa91dea0080b7a141832f032f8b598bb332b82cb85ee9385272658786f2800f1e3810c8caa194f⟩,
⟨6529,0x1ac90c803401980b0050026412208a03c81ac0c205c028013403a004,39,0x133432005021ac01c3c54d0be510c8317861c00172368160c8a583c617b60e9456b88c511d63bac647993e1e005ed0c0298283098658ccae1954155217d477a8020175a19e833a0b2e⟩,
⟨6530,0x6b2433019007883841b40d8068033018209c04c81e40d606102e0134020004,22,0x8da11791d5234f8cc0866332740084005921225d600287588eff1e0a64f8780195427264e1477a8020⟩,
⟨6531,0x4e01ac038004,8,0x1dec0084c9e993a0cca198cc9f0f00⟩,
⟨6532,0xd6489283c010007083601a80d005001e40d6060,7,0x289c4f48e441cba2cb8cae1954⟩,
⟨6520,0xd4e84001c20dd06c01e40d605c,29,0x197d33046610cc1988130ec65fccbc0cbe2d665060b761714300a658c6f20f1c08642ecccae1954329e2cb89c99385001e58786f28bdd⟩,
⟨6527,0x353a1000708360198079035817003a011,33,0xcf31a0863747d28a27096663dcc7e09e9074a392472e83ac32fa3bac6478b2e300a658ccae0de41e3810c8caa194f270a003cb0f0de500402f74cbc0cbe⟩,
⟨6533,0x4620fd07082f013a086,3,0x487c7d29892⟩,
⟨6527,0x1a9d08003841b00cc03c81ac0b8011,53,0xd0417fc596860a16351d5230e062f0bfd0e1e2f6cba00dfe096811d85d695f928a23924c9598fc31a26614cc1997f1d623bac7760c8f1dfe3c14c02980c3050658c6f20f1c0864580c5d9995c32a8653c5971385001e58786f28ef500402f74cbc0cbe⟩,
⟨6519,0x24a08003c41c20df06e03601780990358070020004,21,0x13d627dc4d6c9841304258a6224c469881265047707d10fa0330665dc2fa9393270a5878010000a⟩,
⟨6529,0x1a9d07883841be0d8068033018209904501e40d606102e0074020004,15,0x3410b608cc233046604c4098761f40653c9c28020197c4bac0050689⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨6519,0xd4e84001c20d806601e40d605c,42,0xafb96112dc83e505860b24258a6300c3d187724246604cbb8dfe28a264acc7e0bad001665a8975800a32fe3bfcc3019631bc83c70219160317666570caa194f165c4e4c9c2800f2c3c37945ee9978⟩,
⟨6527,0x1ac908003c41c20df06e034019a0c104581e40d604c,16,0x2dbe5c5cb1016b23254636c7790cb11dec48ac90516b717666570caa0b2e⟩,
⟨3681,0x359224a0f004001e20e106e03601a00cd05001e40d6004,25,0x16df1de25880c9d95eb325664e88ff8fa41f4a0084cbf95202a763984a288e492c3c008067416b717666570caa0b2e⟩,
⟨15,0x6a742000e106c01e40d605c,26,0x658922b241463607d298f831f83984b5b8ce832ee65e00100bdd270a003c5d98b2e32b858786f28de41e3810c8caa194f⟩,
⟨3037,0x1ac90f084001f20e806c03040d605c,12,0x1ae63564b1296fa2dd66470ae418f91b466570caa15d8⟩,
⟨6519,0xd6488843fc1f00f004001fe0fc07b03c41d00e106d03601a80d006082f80d6060,14,0xb5a93f82abc5d20a010bca2c14394c72216e41dfe2cb8caa18ee⟩,
⟨6520,0x1bd7070830414206b02e013406e030,4,0x32d610f49c297b4⟩,
⟨6529,0x1a9d066027013006b02e013c06e011,9,0x1e61bc212cc260996332b86550ca78cbe⟩,
⟨6530,0x32ee09e04e01ac0b601b,7,0x1864331993b118a23acc9f0f00⟩,
⟨6534,0xd6488903e01c00c804001fe0f107403841a00c105f02e0140091,7,0x4824af3155f2884557890912eb⟩,
⟨3653,0xd4e84001f80e106e83600d605c,68,0x758660c1d281e60966112ccc319821a081818a1d96c31bfc3914cbc0cbe2d5e5040647980512b827a4ae3991c30f6567877f96e732ee64b0c8d159c32365738aea0f4c15dc3bcc7758af930b2658caec15b32b1a39746ee8d601ae63e505e18bae1bc63e34cae0b2e17ba5d807b1800f1e0a3c7021919541bc858786f2994f⟩,
⟨3653,0x6a742000fc07083600d605c,44,0x2e905ad465f155f2abc65e05e50e491c8a57504f48ddd1f2839747a60d6017862eb84ae0aee15f235cc6f18f8d1dd63bcc77f8b2e30b2658ccae0de42bb02f74bb00f051e3810c87b1800f32a858786f2994f⟩,
⟨6519,0x7f01fa0f9078838419a0c1,3,0x58a4b5b96b3⟩,
⟨6520,0xd4e84001fe0e106e03600d605c,47,0x185430306651b9e1a80c9e8d84243e3bd8a1d96fb1bfc4808a288ef3191e368ccb1995c17ba580c7ad17802bb06468c49191f2a7651405e515611dfe6474b128b2e2ec03c1478e04321c8a3d8c0079954329e3790b0f0de5⟩,
⟨3659,0x6a742000ff07083600d605c,56,0x758002833283a503cc64f466108a21a082b0cb6315692c145c0473c14182de865e072592eb17a22f28ab08ad7118a23ac7758c8f1dfe2cb8c02996332b837905ee9603323a64b0c8d16252ec03c1465f19771eb45e00aec0e451ec6003c78e043232a8653cb0f0de5⟩,
⟨6520,0x2310a604701e20e1068033018206b030817009a01d,6,0x975800b001465f40ad0b2e⟩,
⟨6520,0x353a1f907883a01c20d806803301820a004e01ac0c205c,25,0xc381e02473c90912eb187e64f4225996f03cc1994331998332f064f878017b4300a658ccae1954329e61ecc8f8cbe⟩,
⟨6530,0x353a1f907883a01c20d8066030414009c035817009e01c,16,0x239e4bac61c044b1dec3c0461f04b3327a07983328663330664f87800cbe⟩,
⟨6534,0x8f04001fa0f907883a01c20d8068030416e0b005002780d605e02780f8040016,24,0x7d4112c1e6193b0d4064f490908b023fa54c4ac9953d119a5578a258ad7118a23acc8e187b323e6444c8e9625⟩,
⟨6535,0xa603300d605c027813403a011,5,0x3a5075812cc7758c8f⟩,
⟨6530,0xd4e84001c20dd06c02800d605c,54,0x1ba80ad02260028cc392eb330c660857d073c0a9e2c306820df714085afc6ff158d13d238ec7250e5d32f02cb8bda17bb300a6180cb18de417ba5894bb00f05197c65dc7ad17802bb03d8c0078f1c086458786f28f941c966570caa16f4329e5bb0a0c0e45⟩,
⟨6529,0x6a742000e106e83600d605c,40,0x1a085b10cc0974013d25d3472e955f2abc10f4737938517946608a0c0eff165c5ed0cb1995c1bc86444c8e96252ec03c1465f19771eb45e00aec0e451ec6003c78e043232a8653cb0f0de5⟩,
⟨1085,0x6a742000e106c02840d605c,40,0x33060798cc384b31a085b10aaf843d28042f2859717b4300a658ccae0de432226474b1297601e0a32f8cbb97402bf266047ad17801e3810c8aec0f63001e580c722961e1bca3bfccaa194f⟩,
⟨15,0x353a10007083600d605c,39,0x4938975923a28964f80af419781ee03924a28043d2c5466047259977324061bcc49191a323e3d68b1297802c0639145ee97602bb03d8c0078ef31e0a58786f28de41e3810c8caa194f⟩,
⟨1085,0x1ac912503e41c20d906602400d6061,17,0x193d1e0206f00f4801d1ab24ed4b4316e92df02cb86d197a732c66570caa0dc6⟩,
⟨3653,0x353a0e106c833015009003581840b8005,21,0x58d274804b00f807ff1dec3c04c9e993b08961d54cb781e6327c3c00bd3996332b86550ca78dc6⟩,
⟨1085,0x6a744940e106c833015009003581840b8030,33,0x57d27480a7461c024210c809e419202fa096811d877a8017001400000100e4515523d8c21e8ad7118a23ac1ae0b2e2f345e9ccb1995c32a8653c6e30cbe⟩,
⟨3659,0x6b242000fd07083641a00bc054028013a090035818006e004,24,0x144e3d8cb8b13b51c5c39302be98fc000c661400b800a00402b5c46288eb06b82cb8bd397ce32c66570caa1418⟩,
⟨5200,0x6b241c20d904c817009a005,14,0x27801cb022a35e46ac8f63274e4ea89da8da332c66570caa0dc6⟩,
⟨6511,0xd4e83841b20cc05b82a012006b02e00dc060005,27,0x35640e5967d2cf60e9061c00a80208112c2c6813e0ffe3c04c9e81bc28a064f87800b2e1b465e9ccb1995c32a8653c6e30cbe⟩,
⟨1085,0x1a9d08003841980b105002740d605c,35,0x4ed47b1857d17660018725801700140080cb7958d13d2397421e94cc25d6260456b88c511d60d7059717a72f9c658ccae0de41e3810c8caa194f001e501cb0f0de5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3659,0x1bab08003c41d00d006082e016e0b005001e40d6037,6,0xace1445144e2ecc77f8b2e⟩,
⟨6520,0x353a10007403841980a004e81ac0c005c,44,0x116006ac92208cd28540f18a2103a42b2c072c6b99413003a35649da96862dd25be07b18e4b2b1a27a47270e5d15ae23144758b2e1b465e9ccb1995c1bc83c702191954329e37180078cbe280e58786f2843d⟩,
⟨6529,0x353a24a07c83841b20cc03581840b8038,19,0xb9c0400f01074807a40e5801d1ab24ed4b4316e92df0368cbd3996332b86550ca78cbe⟩,
⟨3653,0xd4e84001fa0e8070833016009d03581840b8005,31,0x463c722904e204434bccb298dd330a62a8c8719132abe5b106820cc203cc32f873b17402a9639d400794072c3c37946f20f1c08643bfccaa194f⟩,
⟨2828,0x5f82c00c104001fc0d606102f01700b0050,4,0xe521c3c5860b2e⟩,
⟨3653,0x6a742000fd07403841980b004e81ac0c205c,34,0x5d78b0c1984344468216c41f28557cab11913330a008072297402a963bfc7828b2e30506180cb1995c1bc83c702191954329e371865f14072c3c379473a800f⟩,
⟨3653,0x1a9d08003a01c20cc05002740d605c,10,0x5d70de31f1a3914cbc043d165c6570caa194f⟩,
⟨6520,0x1a9d12503841b20cc04081ac0c205c,9,0x19811ec62aa87b48b2e32a8653cb0f0e7c⟩,
⟨6529,0x353a24a07c83841b20cc04e01ac0c205c,10,0x2bb05c61ab266049da96e92df02cb86d1994f⟩,
⟨6530,0x1bd704c01e40d606102c015409a020,6,0xf180121af25e9c5548b2e⟩,
⟨6534,0x11c066032013806b030817009a005,6,0xc9e8f010cca07c00ad0b2e⟩,
⟨6535,0xdeb827013006b02e0160070004,6,0x195057d330600801ae0b2e⟩,
⟨6530,0x6b241c20d9066027013007903581840b804d,16,0x330c5a04cc38ddd1ac0660839a193e1e005ed0cb1995c32a837185548b2e⟩,
⟨5200,0x1a9d12503841b20cc04e01ac0c205c,23,0x2f9461c04e91dea13e86bc998300403564a2813a4274e4ea8cc10f633302368ccb1995c32a8653c6e30cbe⟩,
⟨6529,0x1ac9070836413806b02e0134070004,20,0x9e013e86bc8be51ab23d8c61c13a4274e4ea89da8ef5330e660c0100da332c66570caa0dc6⟩,
⟨6530,0xd4e83c41c20d9066030416e0b1035817006e005,4,0x32de53309758981⟩,
⟨3653,0xd4e84001d00e106602800d605c,44,0x2402491077b191b28840f18c9e8a632b2c0e9033297142f00580c0e5815b1ae63564b7496f82e0c3d8c7259982330227c8ac689e91c9c3974a280e45197c2cb86d1995c2c3c37946f20f1c08646550ca7800f⟩,
⟨357,0x353a10007c83a01c20a004e01ac0b8005,63,0x112c0690d040d1c059461c16992d3c21485e48ef61e0232c43ef193d2496235439f01bc29985480a9d92eb17a22604aaf191131b461bcc94992b32ee5adc6b98d592d604ed4b4316e92df05c1846288eb327c3c005970da32f345e9cbe7196332b858786f20f1c08646550ca78dc6001e33a07228de5⟩,
⟨6530,0x3fa0ec06e034019a0c4056027012004c,6,0x656124b31b461bcc94992b⟩,
⟨6534,0x6f5c4940f107083641740b10358120010005,15,0x4e900330c380fb0228877c8ac315ae23144758dc6130254eca90161e⟩,
⟨6530,0x6a742000e106682c413807903581700aa005,35,0x64f478081bc18704ebcb4095ec330c5ac8cc1008b17fa13c00ea01151af25e9ccb18de41b8c003c67416b32d6e2ecccae0b2e25d6548078e043232a8653cb0f0de5⟩,
⟨6530,0x353a100070833416209c03c81ac0b8005,31,0xcd461c01710ffe3c04c9e81bc275e5a046ee8d6033045330975898115ae23ac1ae0b2e2f4e5f38cb1995c2c3c379478e043232a8653c6e3000f⟩,
⟨6534,0x359227e11088743880fb07b03c41d80e807203841b80da06c83501a00cd05f821c0d604c,18,0x8270cfd1a44528065c96642c225d20b1e96df1ee05a047798eff32a86374c9015e8⟩,
⟨357,0x1a9d08003a01c20a004e01ac0b8005,53,0xbfd09e00454b1b8d522d3e3774cc30f4e153a2f08a210f4c2bba58a0c9398d831886304c879910321c644caaf154b2a9a5558cbd99822d6e5accb018bb315523d8c0b28b2e1b466130cb1995c326c58786f20f1c08646550ca78dc6001e33a07228de5⟩,
⟨6536,0x1b2307e03841b20c104e01ac0b8004,10,0x9da99871ec62aa85d98de3165c658ccae0dc6⟩,
⟨357,0xd4e84001d00e105002700d605c,45,0xf6913d22a6813108641af230e06ac8f6327484e9c9d513b5330e0be8429001700145330975997b33103bd4010016515ae2314475835c165c368cbe7184c32c66570b0f0de51bc83c702191954329e37180078e45⟩,
⟨6536,0x6a742000fd074038419a09d04802180d605c,46,0x77b193d1f4c64ec225044b096c2c306888e5d1a0827a45e096a7144e3e50ba00f632e90505ccbb96c73256644ccc28eff327864f87800b2e30506180cb1995c1bc8371800794072c3c3794a0716b71e3810c8caa194f⟩,
⟨6537,0x6b2449410007e83841b20d0054024010007903580c0020005,29,0x93032ea3564044967d2cf64e90b408c38066a05c43ff8f01327a64ec2258ad711d60d70c9f0f00165c368cbd397ce32c66570caa0dc6⟩,
⟨6538,0x6b273a210007e83c41c20d906683041620a004e81e40d6005,30,0x998130727806248c9593d32bd857acb408c38066a2b0c0b887ff11443c0456b88c511d60d70be7196332b86550a03898117a22cb8a6616b7⟩,
⟨6539,0x353a10007e83a01c20b105001e40d605c,38,0xc9518912bd64df477c8c3803a835e46ac93a4274e4ea89d781bc327a66285970da32f4e658ccae0dc6001e501ca9d95202d6e0080cc412eb1e3810c8caa194f2c3c37940b28e45⟩,
⟨6536,0x1a9d08003f41d00e105882800d605c,50,0x1701c9078c022461c123c02e21ffc7809200312464f408a992b03783564cbb93b52d0c5ba4b7c0f633316008081d998815ae23acc9f0f00165c368cbd3996332b837180078e45280e0594975953b2a405330b0f0de51e3810c8caa194f⟩,
⟨6539,0x35920fc07083640d605c,9,0xddd2e0c35807b18d7317662cb8cae1954⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨357,0x6a742000e807082800d605c,36,0x285a3dc09ea93f02bd04c1ca2113362bba58a0c93992031826248c46190f321c644caab155e33105adca07140702ca3914779961e1bca379078e043232a8662c007994f⟩,
⟨3653,0xd9189283f810007e83c41d80dc06802c014009d03c81ac0d0058,19,0x5108c608bc232262a68aad8f4c2bba5d00b1414171dfe6130cb1995c2c0658785548b2e⟩,
⟨3653,0xd9189282000fd07883a41c20da06803341600a004e82600d6058,38,0x726169c32ea58dccb916522a9864f4ba001bc2ac6556c010106f31f66444c6d198530f664a8c94992b1c8a3bfc59717a732c66570b01961e1da03d8cbb00f0532e833a0b5996b7⟩,
⟨1844,0x353a1fd08003841b40cd05802800d605c,60,0xabc0dd457f19760e682a687260bc12d380f187ca1637195a5b18b29154c2e80558caad98fb32226368c69192a3252649877f97a72f686130b01961e1da065d067416b32d6e0458c9f0f00330e3914cc58de41bca2aa47b1976002ca3c1478e0432165c4ebc6e3000f32c66570caa194f⟩,
⟨1844,0x1a9d08003841b40cd05802800d605c,36,0x288463045e119131534556c7a615dd2e8058a0afc87342d6e5acc77f984c32c665706f20dc62c06662c007961e1bca3b405548f632ec005947828f1c08646550ca78b2e⟩,
⟨5452,0x6c8c4941fc08003f41e20ec06e03401600a003c81ac0d0058,19,0x5108c608bc232262a68aad8f4c2bba5d00b1415f91dfe6130cb1995c2c0658785548b2e⟩,
⟨6536,0x1a9d08003841ba0da05802800d605c,52,0x1a8c30e099e0c3e27963410af716c62c185828c961887312662f0ace143f144e56344f481e61cba661c9b396f91cea5060b7a17072f4e658ccae0dc62c06662cb0f0de51d523ac45548f632ec005947828f1c0864655059713af329e003c65f0734⟩,
⟨6535,0x6a743c010007083701980a004e02600d605c,33,0xc38187c3518682143b2d86289c4f481e61c983974cc394502f4e658ccae0de51bc837180078ea91d622aa47b1976002ca3c1478e043232a8653c5970cbe⟩,
⟨6540,0x359224a0fe078033819a08003f41c20dc06d03641a00a004e81e40d6060,16,0x26104f54af2133428765b7c51396f713d2393072e8b2e32b86550b01961e⟩,
⟨6540,0xd4e87f038210007703841b80da06602800d605c,39,0x34106810cc21cec66300f300201f40487ccc3969731f66238c6e98d2310e6300c5e98bc1bc83d8cbb00f05275e32f8b3397402bf23c7021916033316003cb0f0de51dfe6550ca78165⟩,
⟨6541,0x6f5c49419c07e83841b80cc050027412806b03081700b604d,13,0xd360c0c0e9432483c6261048dc7758ef3191e6014b01961e⟩,
⟨2828,0x353a1fc08003841b40be05802800d605c,56,0x161833086e98d041f285954b05169732586374c69188d331a358053f145032f039d87271331288460a0c26186032c66570c9b0aa9165c32f8baa16672e8057e4b01961e1dfe6630bac954c1ec65d807828ed0331637180078de41bca059478e043232a8653ccc40734⟩,
⟨5200,0x1a4208c03fc1820bf05602600d606102c00e0028008,8,0x53664f439a8efc285a550c7800b2e⟩,
⟨5200,0x3757a4206082fc15809804001ac0c205b02c00e0028008,10,0x5880dd31f2851407760ef32f4e6180cb18b24⟩,
⟨2828,0x1a9d0fe04001c20da05802800d605c,46,0xa1f8a272b1a27a472e9450158657a06b015fc1af23d302810a9a17842c30cc617592a62553056b984c32c665706f20dc62c06662cb0f0de51da02aa47b197601e0a2cb8cba13af001e059478e043232a8653c39a1988⟩,
⟨5200,0x37562670e003841820bc05802800f206b,5,0x143f144e56344f48b2e⟩,
⟨1844,0xd4e84001c20da05802800d605c,38,0xc9e858f1e0265d80f80e5d28a00080cc2998731f66304c95192b1618662039a1974275e2cb8bd3996332b8580ccc5800f2c3c37947548eb11ec65d800b28f051e3810c8caa194f⟩,
⟨1844,0x6a742000e105802800d605c,37,0xe4c31f65c58c600f9428a02f045d68f69153435e46a917141bba1cd06d1984c32c665706f20dc62c06662c007961e1bca3b405548f632ec005947828f1c08646550ca78b2e⟩,
⟨1085,0xd4e899c2000e106602800d605c,24,0x330265bc21e8cbe001e540477f8aa91ec65d800b28f05165c260497587341e3810c8caa194f2c3c37944f4958d⟩,
⟨2828,0x4a015009003581a006e004,9,0x26205f4005c0050ad7118a23ac1ae0b2e⟩,
⟨1085,0x6a744ce10007082800d605c,45,0xc3803a835e44008d5901c44e9c9d5044b037864ecc9e998a33042c3021e89e91b465e9cbe7196332b83718cc5800f1da03aa475895011dfe2aa47b1976002ca3c14597098125d61cd078e043232a8653cb0f0de5⟩,
⟨357,0x353a10007082800d605c,43,0x64f43ff829b058c1cbccba13af1bba35803d1050214fc2a687b48e5d087a4bac4c0873415523d8ca8097601da0059477f8f05327c3c0059717a72f9c6130cb1995c2c3c379478e043232a8653c6e3000f⟩,
⟨15,0x1a9d08003840d605c,31,0xde8053055e011865accb309f2022c37844f4942425a64e14a0114620ef605946e3000f2c3c3794bda17a732c66570caa194f06b864f87800b2e⟩,
⟨357,0x19d0070830414206b02e00dc022005,16,0x6ea5ebc053067a2f44045833280f6270a50083bd993e1e0064f44f90b2e⟩,
⟨1074,0x8e017008202000e8050022005,3,0xdd4053067a⟩,
⟨1085,0x99c23210007083641820bc04801ac0b8031,46,0xb7911151f18540cb7c8a731bcc3c6c49f896712962570250098115ae3bac779995d1d243ac474f195113e42cb8ac7958d02ca112cc9d993d13d2008077a8f013298003cc2a17a232b86548cb197a7329c65287818dc6⟩,
⟨1844,0x6d404ce10007883a01c80d006783041780b0053028010e06b,20,0x14dc5108a5018c1321c644caaf91392d883a3474f0eb11dfe6544ca7194a1e0627a4ac7958d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1844,0x1b7cd37099c2000f1068033c1820bc05802a414006b,23,0x54b4900955e28846440c5f18a6292e446cba487342a06441c77f9951329c65287818ef51dee563cac6995f⟩,
⟨2828,0x36f9a6e13388442000f106783041780b0050026012008103580f006000c,35,0x30847648be8051c00ac0bc80e202de200439a0f2a1d3c3ac4c9f0f002b1a27c84f48b2e0224008077a97cb3058351c13982f90b1e0d703bb1797089664ecc9e8f01⟩,
⟨3556,0xdd503c01c20d904081ac0a2011,10,0x61d1686095e2f1878d0f04329c65287818b2e⟩,
⟨1085,0x13384642000e106c8304130090035817007800c,67,0x30847648be8051c00ac0bc80e202de1f605860f2a1bc81b601fb0d0303f609b01398272087a23144758e9e1d6264f87801949004856344f9016513d20be41ae178e2f425f2cbcb982c2f485f94bd29952329c6528781995432b8658cbd394070cca10c8bd797a20224163c3bb044b3276008077a8b2e327a3c04ca6000f⟩,
⟨3556,0xd37099c4220f106082c413009004081ac07800c,37,0xc211d922fa0147002b02f203880b787d81e5423144758e9e1d6264f878019492b1a27c84f48b2e0224008077a97cb305809cc4c082f90b1e0d703bb1797089664ecc9e8f01⟩,
⟨3557,0x37ada6e133884428010e08003841b00c1058828013a09804801ac07800c,49,0x15cc1c6e5a507c98cbd18742eec25a84af178c3c686f206d807ec07ec1360273130223ac77f8f0432ba3a487588e9e329c6528781802400403bd473e09f213d22cb8ac7958d0eec0be42c7844b327664f4780835c2f2e6550cae1963⟩,
⟨5452,0x69b84ce24a08c84001e00e106c02800d603c0100044018008,44,0x1f1839205dd0bc601f61b6065e83f6096a351c0fd826c04e6128078d08eb32ba3a487588e9e329c6528781993d1e0200900100ef51cf827c84f48b2e2f1c5e84bd797a22f2e5e90bf297a532a86570cb197a7⟩,
⟨2828,0x6df3591a6e133884428010e08003c41820bc058028013009003580f006000c,25,0x6d816180fd868181fb04d809c8475994a1e0600900100ef513e427a4597077605f2163c225993b327a3c041ae1797⟩,
⟨6507,0x1a9c13384642000fd07403901b00c105f02f01600a905001ac062019,24,0x14e625fc2f691ee3182512ca210eff329c65287818f011dee65304f909e92b1e5634cae19632f4e25704a58b2e⟩,
⟨1085,0x99c2321000708304130090035817007800c,67,0x5258c55120012fe564ca9e8a6e32d644541be8f8c2a06441c6f3093f12b82c30aa60de5087a2b5c7758ef332ba3a487588e9e32a23bdc5ec158f2b1a05944f482f906b85e90bc717a130a85f94bd29952329c6528781995432b8658cbd394070cca10c8bd797a20224163c3bb044b3276008077a8b2e327a3c04ca6000f⟩,
⟨3557,0x26712504642000fd07883841b80d806802f014008e04001ac09c03e,32,0x2e8457e4cb2992731ba5b0cb6318f831ee63f01a10e491c902b5c46288eb06b865747490eb11d3c6544ca709e91cf8340ccaa195c32c65e9cca50f03⟩,
⟨5452,0x69b84ce1c008c83e01e20e106082f014009804801ac0b003d,41,0x1790fb01f44a1f829506842b5c46288eb327c3c00cae8e921d623a78ca8994e32943c0cca4958d13e427a43bb011200403bd417c858f089664ecc9e8f0106b85f2cbd20afe15f42bdc4a40b2e⟩,
⟨6507,0xdd504001fa0f907b03c41dc0e406302e014c06b,7,0x5278bc0175e1dfe6538ca50f03⟩,
⟨6507,0xd37099c23210007883901c20cf06082f014009804801ac0b003d,40,0x325862f0b0516c32b3855301a1196b22725b108858a731d1a2b5c46288eb06b8654477a89f213d2563cac6995c32be6548cb1994e32943c0c57d0af71f182be4597195d1d243ac474f17a7⟩,
⟨3557,0x1a6e13384642000f107083701a00c105e028013009004701ac09c03d,32,0x2d825c14726154c31f66304c951926325657e4cb58dc61bca3bfc5ec0e7c15f42bdc7c60af9165c65747490eb11d3c340ccaa195c32c65e9cca50f03⟩,
⟨1085,0x4ce119080038418209804801ac0b800c,73,0x18fa31c0393067e16c12dbc35ec721113517c432f47680c3a096a24d013a8f1a1bca10246a38d0306fa2ff4136027304e43e30015894815f42be43ce843d1dd63bb0782195d1d243ac474f194e32943c0c73e016513d20be41ae17e930785e5cbd2195432b8658cbd394070cca10c8bd797a20224163c3bb044b3276008077a8b2e327a3c04ca6000f⟩,
⟨3557,0x99c3c211908003f41d00dc067833418c0bc04382000d603e,30,0x89816c5068456b874695f4324e6470c7d18f831f263dc56b88c511d60d70cae8e921d623a78ca889e92b1a657cca919632f4e6538ca50f03⟩,
⟨3557,0x4ce11908003841b80cd06082f014008703881ac07a011,37,0x16c11ca039307248de5226a340c76804b71a8e30e849a092c122a3e3057b8afa15f23bac7760f0432ba3a487588e9e329c65287818e7c30785e90caa195c32c65e9c2500b2e⟩,
⟨3650,0xd6469b84ce1700a004001c20dc060828010007103580f0040011,19,0x38508268d030d4012dc6a386b212581b60ca50f031e023bd4ac68e7c13e427a42500b2e⟩,
⟨5452,0x6eab58e0f907083681b2078,2,0x7b016f8⟩,
⟨3557,0x1a6e13384642000f007083341820a004e81ac040011,47,0x38e4b72191e32363934b13159f2a985e00ad995a11f183e4c5dd0bbb17722f187210de51e343bfccae8e921d623a78ca7194a1e06563473e183c2f485f94bd2995432b8658cbd3940701f6008077a8b2e2f5e5e88c9e8f01⟩,
⟨6507,0x1e108003f41d80dc05e028013a08c,7,0x4cd8afd9236324e6248c7c18fc⟩,
⟨6511,0x2000fd07883701aa0cd060828013a08c,5,0x1892325648f4b101407⟩,
⟨6511,0x6c8b3a026708f04682000fd07883841b80cd060828011806b01f0080038019,26,0x29785090d401848a1c0ddd2dbc65bcb7b8dfe1c983924cb596b715ae6538ca50f0317b02cb84f48e7c280e1994c9e96aa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨6520,0xdeb099c2f814008f04682000f1070837019a0c1050023010206b02e0080038019,42,0x72618fb2e2c6478aa615d51c7c56cc7c98f4c2ebc1b485770aed178e3e30cb7895c16342be87758ef31dfe65747490eb11d3c6544ca7194a1e062cb8780994c001e27a473e158f2b1a6570cb196aa⟩,
⟨1085,0x26708c84001c20c104c02400d605c,56,0x28761a8072606b2018a65accb796b71f183798cbc16aa1bca03ec65e80a8078c10f4a03866508646550cae17e530a85ebcbd417b532c65e94bd117a12f4e3bac779994a1e0665747490eb11d3c2cb873e0165089664ec4f487760224163cc9e8f0100403bd4ca6000f⟩,
⟨6511,0x4ce10007e83c81e20e106e036019a0c1050027c114087,24,0x2db044bc87d97392b02481cb1015f92d645108c9398c1316c63ecc7c18f731f83924b550e7c2b1e50a8ac69603⟩,
⟨6520,0xd37099c3c210007e83c41b80cc060828013e09804801ac04c01e,49,0x123d0cca5b68064112f2f9655fc87d81792e72493890387d8130257e4a211927318261bcc4918b631f663e0c7c98f731f82b5c46288eb1dfe64f878019491dee008077a8bd813e427a4597158f089664ecc9e87761e0250a8ac69603⟩,
⟨6529,0x1a9c13384001fa0f107083701820a004f8260120076035816404c01e,38,0x3ec016f289602e4baf19540bda65706fb8c37287637f8b3b8e4d1c9265e0cb788c511d63bfcca7194a1e06652477b8e7c089664ec089058f327a3c040100ef532983718a15158d⟩,
⟨6530,0xf004001f80f107083701b00cc050027c0ec06b0300170028011,31,0x2bb8c2b8f8c0f441e74c019805017203f4caa195c1bee30dca1d8dfe2cee39347248eeb1de6323cca50f0332ba3a487588e9e00403bd4ca6000f⟩,
⟨6535,0x1ac807e03300d605c0248050022005,18,0x57718571f181e883ce9803300a02e407e8eeb1de6323cca50f0332ba3a487588e9e⟩,
⟨3037,0x1e108c04001f80f106c033018208a03581700920370100064022005,8,0x17ba5d807b19954330e34907828112⟩,
⟨3037,0x99c2000f107083701980c104c02400d605c,63,0x61506f317c9178e3e300bc832e127e20048561125186e2f74c5518fb31f8660856b8eeb1de63bfcc9f0f0032ba3a487588e9e32a26538ca50f031cf8563c6e310b128545634cc0854f0a800a083bb011213e40be42c7835c01ae06c05cf843d165c3bdc0b2844b327664f44f480201dea3c04ca6000f⟩,
⟨6530,0x26711606a02000fc07883841920c104c02400d605c,52,0x30a83798be48bc71f1805e4197093f100242b08928ad71dd63bcc77f993e1e0065747490eb11d3c6544ca7194a1e06563c6e30b9f1dee42c4a1501b02b1a1500141043d0eec04480100ef513e427a459702f90b1e112cc9d993d1e026530007835c⟩,
⟨6535,0xdd5e90b3442670e003f01e20e10608280130090035817004c005,25,0x143f280e1f607ca066502f225705e183222f9c378c7c69963118a23ac1ae193e1e0056344f909e9165c112cc9d858f⟩,
⟨3037,0x4ce10007883841b80c104c02400d605c,52,0x14da3774baf0d510bda6570cc385d3186e6608c6098aa31f663f072496aa17ba6604ca7194a1e06652473e01650dfc035c6e30b9f1dee50a80d8158d0a80153c141043d0eec04480100ef513e427a459702f90b1e112cc9d993d1e026530007835c⟩,
⟨6530,0xd3707842000f906d03601820b803881ac0a0049,13,0x17ca031c60ec4008d272a083b40ae418f71dfe2cb80100ef5⟩,
⟨6536,0x17107f03f00e206b01f00e0060020,8,0x1e4c1b7cc1f995d1d243ac474f0b2e⟩,
⟨6540,0xdd569b84ce10007e03e41e00e106e03601820a004f81ac0ac05402480f8040011,27,0x3e185dd0bbb122a6620a1d8e4d3304377425784a01aa23c68cae195d1d243ac474f194e32943c0c73e09f213d22cb8ac7958d⟩,
⟨6541,0x13384001f80f9070837018209804801ac0b8049,55,0x29b47268f151bba50ec4008d511f2805e478e095c17865f386f10de31f1a658ccc60eee327c3c00ca7194a1e0639f00b286fe1b8c50a80d8158d0a80152414107760224008077a89f213d20be4225993b06b82f742e98b9f087a2cb877b858f327a3c04ca6000f⟩,
⟨6541,0x99c2000fc07083701900c104c02400d605c,24,0x1bc43c4c2f6998d1a4830dc777194e32943c0c0100ef513d21dd82c78b9f087a2cb877b993d1e0265300078bdd⟩,
⟨6542,0xdd584001f80f007083701b00c905f02e016e0a004f81ac0c005c,21,0xe4d31f650ec8560f941e262f0c6f10bb31bc63e347770eff329c65287818b2e21623bd4ca6000f⟩,
⟨6543,0xd6465d81c20d106482400d605c0180080010005,9,0x180003c25e5465e805d2ce2351cca50f03⟩,
⟨6541,0x4ce10007e03841b80c104c02400d605c,56,0xdbe24ac5e30f62215812dcc7d8d031c923868cc784a032a83c68cae198e331a3bfccae8e921d623a78ca8994e32943c0c73e158f02ca37185cf8ef7216250a80d8158d0a920a0821e87760224008077a89f213d22cb817c858f089664ecc9e8f013298003c1ae0bdd⟩,
⟨6542,0xd3708c42e20ce05f02dc14009f03581580a004f02400c0040011,16,0x1bfc2ff8236821f2f305fb0c03183d30723ac47760c8f1dee00900100ef5⟩,
⟨6542,0x359026711884001f00f0070832418209804801c40d605c,45,0x46d28765e687ca196317762f18496998e096e340c70d198f1dd63bb0ca7194a1e0639f00b282f90b1e0d7037f09f20eec37185cf8ef7285406c021e80201dea27a4ac684a0165c112cc9d993d1e0265300078c85⟩,
⟨6542,0x13387842000e106e032418209804801c40d605c,49,0x13cc21e407084010b152fce20dc5dc99631ec66570caa198e28846304c4c159f31f8563c0b28dc6173e3bdca1501b02b1a1524141043d0eec04480100ef513e427a417c858f06b82f74b01998d09402cb8225993b327a3c04ca6000f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨6542,0x99c2000e106e032418209804801c40d605c,35,0x65706fb9954287637f8cc78e4d1c92663873e0165036037185cf8ef70a9e0a0821e87760224008077a89f213d20be42c7835c09402cb8225993b327a3c04ca6000f⟩,
⟨6544,0x6b274dc26708c03841b00c104f81c40d605c0248080032011,38,0x91e1436078c6248401066508da09d4acf144b2c0604ac191179a06643788cb18ddd1ec6657009819541dfe64f40b28f0105f20d70a15158d09402cb86920ef700403bd44f484af⟩,
⟨6545,0x37ae0ce06081c40d605e02c814009e049,7,0x30186938bfe307e60307760c8f⟩,
⟨6546,0x1fc0ec071035812407c030,8,0x3078617448a8b1717763bb07798b2e⟩,
⟨6547,0xd6469b81980900358124060020,16,0x2f32601037680fd197a3bac647994a1e063bdc0100ef5089664ecc9e8f01⟩,
⟨6548,0x1a6e0f004442000e106c033414009f03f01ac0c0011,16,0x1c9a03eca1d97af1f265e54bcd195d1d243ac474f0b2e327a3c040100ef5⟩,
⟨6548,0x3591a6e0f004001c20cd060828013e07e03881ac0c00590248080022008,28,0x1f266644a1d8dfe192a5a947268e49281c1994053027533286528781995d1d243ac474f193d1e02008077a8dc6095e33a05ec0b2e⟩,
⟨6549,0xd3708c443a11007083341820b7050027c0e206b0248080022008,22,0x91e940e280e5b603329438286c02981e3046d04ea3bfc77b993d1e02008077a942a09402cb82579892⟩,
⟨6530,0x4ce100070832018209804801c40d605c,49,0x19821bba17b46a599632f285e68cca98f731f86650cc99992332012bc2e98c371ddc3c0c73e158f2b1a059437f01b01b8c2e7c77b85490a9e0a0821e87760224008077a89f213d20be42c7835c09402cb8225993b327a3c04ca6000f⟩,
⟨6544,0x35919a210483841ba06b02e0140022005,8,0x197a078407d98002f5e65287818b2e⟩,
⟨6546,0x3590267080038418209804801c40d605c,47,0x1fdc0bc892b1a4e60a8be4983a332012dc6818e1a331e3a78758994a1e0664f8780158d1cf806c06e30b9f1dee1500141043d0eec04480100ef513e427a417c858f06b81280597044b327664f4780994c001e3214cc71982⟩,
⟨6530,0x267080038418209804801c40d605c,20,0xcca50601910de232c66570caa1992331c66081ae0b2e13d2112cc9d858f327a3c04ca6000f⟩,
⟨6535,0x1ac913384001c20c104c02400d605c,43,0xcc8ae38f6312b8661c5d98de328305050332832217ba658c78e195c32a86524ac7958d02ca37185cf8ef70a800a0821e87760224008077a89f213d22cb817c858f089664ecc9e8f013298003c1ae1982⟩,
⟨6542,0xdebeb204ce10007083741b00c104f81ac0b8011,20,0x1c34340c6a384b303c232f407d98052f6865287818b2e327a3c040100ef53298003cac68e7c⟩,
⟨6546,0x1bd6cd103841ba0cd06081ac0b802000f0044010005,24,0x12b807ec6f300a630ae5e5cbc70f8c0cca5ec8bd897ae2d66503807d88eb1dd63bcccae8e921d623a785970024⟩,
⟨6549,0xd646a6c4ce100070836018209f043814409a011,6,0x6818e1a0966351cac68e7c⟩,
⟨6542,0x6b204ce10007083741b00c104f81ac0b802000f0050022008,32,0x1f1837981be895c30ae5ecc139980330085e540f09990332a02a065e9992331c3bac779994a1e0665747490eb11d3c2cb8c9e8f0100403bd4ca6000f⟩,
⟨6546,0xd64099c29810007083601980c104f81ac0b8011,9,0x1e1332a32f4ca50f0300403bd4ca6000f⟩,
⟨6549,0x1bab13384001c20dc06c03041780a004f81ac07c031,12,0x31f63934c600b15288425704c08b2e1cf8563ca15158d⟩,
⟨6550,0x99c22010007083781b80d805f028013e08a02800c0040011,5,0x18fc08da3934ac68e7c⟩,
⟨6551,0x37560e106f827c0ec06b,3,0x37dca1d8dfe⟩,
⟨1085,0x13384001c20c104c02400d605c,56,0x10044f30a2110f231826260c7e0e4d332e04accca86650644658cb018f17331a2f74cc719873304153c2a4942a1b8c0a0806b81b0173e10f417c81120b1e1dd8777035c32a26538ca50f031dee39f04f90b2e2b1e56340b2844b327664f44f480201dea3c04ca6000f⟩,
⟨3037,0x8003841bc0dc06c02f814009f04c825810e060,5,0x1898205663f070e8e4d⟩,
⟨6530,0x1e107903841b40d605c0280132096,5,0x13382db06218c7b98fc⟩,
⟨6535,0x4700b803c0100074022005,3,0xdd40530113⟩,
⟨6541,0x1bab13384001c20dc06c030413e0900358170060020,58,0xb14126c249c61acb789239310451088eb96dd325616048ee13280cc41994cc3960315f43e3458806d216423e50ccb98602fce5ed0cb18eec1de62cb877b85f51bfc50ec7249982287050d85ee942a215e10f4ac7958d1dfe0594225993b327a27a40100ef51e0265300078e7c⟩,
⟨6542,0x1bd713384001c20dc06c030413e0900358170060020,56,0x1aa218186000649186e49c8b38840917fc664805a180c300a5e687760ef3191e2f605970dfe1a8e3924cc10eff1a066550a198d7b3126620499c16de32b86634a1c143617ba50a873e194e32943c0c857958f2b1a10f40b2844b327664f44f480201dea3c04ca6000f⟩,
⟨6552,0x36f9a9c070834419a07f035817807c030,17,0x1839068624545dd8c371e3659c4b550ad7118a23ac1ae1951329c65287818b2e⟩,
⟨6541,0x13384001c20dc06c030413e0900358170060020,56,0x178c4e74b3b8343186e5ffccc99992333028107c9998e23b24ca8b6f195432a46570cc68ad7118a23ac1ae195d1d243ac474f194e32943c0c5970ef71bfc50ec7249982287050d85ee942a215e10f4ac7958d1dfe0594225993b327a27a40100ef51e0265300078e7c⟩,
⟨6541,0x99c2000e106e036018209f04801ac0b8030,56,0x307e24b07c98f1b33305aa8927123828846238c35995223b8501cc410b150e8611dc394873c331a65747490eb11d3c6544ca7194a1e062cb877b8dfe2876351c7249982287050d85ee942a215e10f4ac7958d1dfe0594225993b327a27a40100ef51e0265300078e7c⟩,
⟨6542,0x1a6e13384001820a004c82400d6031,6,0x4be893f15ae2cb87808ef5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨6546,0x1a6e13384001c20dc06c03041520a004f026412006b,39,0x4020a7396572e72599411502252afe4a2ca608bd123ec62a0c3818b12d763fa4c419884310239248b90e1d323263f0c6594d7220e40a48ef8eff165c3bdc01200201cf842bc77a958d⟩,
⟨711,0x22c08003841b00d106482f81700b704b02400d605c01c00c0052020,18,0xcaa02c72158663cb3b8eff1e0a05bc0100ef505f4112cc9d993d1e026530007835c⟩,
⟨6552,0x3380d605e028013c092030010007c022005,7,0x60181f1979407d403487760c8f⟩,
⟨711,0x26711604001c20df06e03601a20c105f02400d605c,45,0x15a01ec63b4016403242f9c658ccae19541a06666061b82c7323c3bfcca50f0313e4563c857958d0d401d10597016f05f42004cc9198d331c10f40b289e900403bd4225993b327a3c04ca6000f06b8351c6ff16bb⟩,
⟨6553,0x334419806c02e014009904381700a00410180080022008,12,0x2f2e5ec41398375014c19e828286652134160401005f5⟩,
⟨6554,0x4ce11107f01ac0bc03e01800a4048008,18,0x3e882b8161a5f28c2d0f932f2c5e50bcd0eec1de665747490eb11d3c27c84f48b2e⟩,
⟨6555,0x19a20ce03701820a004c804401a005,4,0xcca48e005303c6⟩,
⟨711,0x4ce10007083701b00d106082400d605c,39,0x5670ccd02c71bfc09cc726999b31f26238c419885310466646a38e7c2b1e56343a206b20d402cb80b782fa10026648cc6998e087a05944f480201dea112cc9d993d1e026530007835c⟩,
⟨711,0x26708003841b80d806082400d605c,44,0x1c45f285f417b0186e010c1ba81130cf4666cccc91e00cc46248c4318fc1c920b1c17d016f100266483a2198d06b83c0c77b8e7c13e42cb8ac7958d331c10f40b2844b327664f44f480201dea3c04ca6000f⟩,
⟨6541,0x353819807083601700b705002640d605c02880e00600290100044018008,22,0x7117ca17d05ec002183750cf4141461b86652134435c2c08f03165c64f478085f502de008077a994c⟩,
⟨6556,0x35381c806c01ac0b805101c00c005202000e8044018008,19,0x30dc8998be81da00388be50bfd2f60010c1ba81130cf43c0c5970d4702de008077a994c⟩,
⟨6532,0x4ce24a08003841ba0d805c028013209003581700a20300148080018008,54,0x9d30f631e3830dccc219540dda12d46818c9304e4666835906a02df85afca1b16e42dba5040a070665333837f87230e4a31f26478c67988631066214c421882331a05bc77f994a1e063bdc0100ef52b1a39f04f909e9165c112cc9d993d1e0265300078d47⟩,
⟨66,0xd4e099c2000e106e83601a00c1054828013206b0180080022008,55,0x24545e30f1a186e60e86fb913300844290a4107a30cca4e24b7693352ca05040b6e96fc1e9c4294abf94cc17a02f448fb18b11bfc3fa4c41988231023918725117231f86344a6b902923be3bfcca7194a1e062cb877b993d1e02008073e158f215e3bd4ca6158d⟩,
⟨66,0x99c2000e106c030412006b02e0144040008,50,0xbdd83ce0d64658c32486a032b837f83308e3b32a839288eb8cbd31f84ca0a08140e280e198833283a9014c02a01e31984100201086a3994a1e063bdc5ec0b2e1cf8563cac6998e087a0594225993b327a27a40100ef51e02653000782c7⟩,
⟨5869,0x69b84ce221070837c1ae0d406601ac0a00300148080022008,21,0xc9301500fa813980b433341ac835016bf286c5b906ff0eff32943c0c5970f0113d205bc0100ef5⟩,
⟨6532,0x19a208883841ba06b02e0140022005,6,0xcaa195c3320658cbca979a⟩,
⟨5869,0x34dc26711808843c01c00d8067833410007083741b00c1050026412008c0358140098029010007001e008,37,0x16bd255a324ca92954228840fa89ea93d60d4019848228e4a2dda5b74a081414281c501c3328eff32943c0c77a8bd8165c39f0ac7958d089664ecc9e8f01331c62382048894⟩,
⟨66,0x4ce10007083601820900358170040008,49,0xbb332b83d8ccaa14d7197a2004a0c140e2dda199405300a8078c09cc05a198431f26300c57188731266218c41988531086208c40999900843bfcca50f03165c563cac6998e087a0594225993b327a27a40100ef51e02653000782c7⟩,
⟨66,0x26708003841b00c104801ac0b8008,46,0x1371984015010246a38cbd208a3928caa143632b85b746f198f931265040a0c1414281c6218c4198810e8611dc3a2073c00843bfcca50f03165c563473e198e087a0594225993b327a27a40100ef51e02653000782c7⟩,
⟨66,0x13384001c20d806082400d605c,36,0x2ca0468080e900a2010633cc5414ea310c6210c408801186e45c804102fb06400108163835c1e063bfcac78165089664ecc9e89e900403c04857843d1dea6530007958d⟩,
⟨711,0x34dc0e106e836c1b20900358170092030,9,0x19930e86662cb5814142e282cb8c9e8f01⟩,
⟨711,0x69b81c20dd06c826412006b0300170092030,23,0x3f4b5998051766658c7b1995c1c5a4ebc1638eeb191e6538ca50f03165c008077a844b327664f478093b5⟩,
⟨5869,0xd646a702000e106c83301820b704c82400d6030,44,0x27724f34a1c07d8275c03b47678f2f32b85fd0cb1942a300260143a18744020632f407e99931ddc23144758eeb191e6578782194e32942cb8ca480201dea563c225993b327a3c04ca60dc6276a30dc9d20f03⟩,
⟨6539,0xd6483e01ac0d402e0160092005,8,0x3a835e4cb18d591ec665706d19954⟩,
⟨6541,0x6f5c0f205c02c0154092005,2,0xea0d79⟩,
⟨6553,0x2000ff07e83c41c20dc06d8334140060,7,0x649cc7c16b21c985c64b8b16aa⟩,
⟨6554,0x6eaf64626708003841b80d9066830414009904501ac092030,27,0x57b890396b228846498c5e16dc2758666478e159c2c0624285138bb31ec63bfc59709e91cf8563cac693b527544e9cc1f9963⟩,
⟨6556,0xda807f02000ff07e83e81bc0dc06682f81780b805b825810e06b,15,0x64b8c59960c215256c4ac28e8d2bf857d074f0eb132a26538ca50f03⟩,
⟨6556,0x6eac4ce10007083701b60cd060828012c08703c81ac092030,33,0x15362d4a54f0ad88e4c2c165830a2118fb32586424c60992a324c64accce0f2033325c64b8b159c2c0624285138bb31e0a2cb84f48e7c2b1e5634c1f9963⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6557,0xdebe9b81b80c105b82801320710358124060011,20,0x311e666c86602751da01cf04008d27122a06382578b2e327a3c0404180201dea5e68be7183f⟩,
⟨6558,0x3591a6e08803841be0db04801ac092030,15,0x34868187440d405b04a1c194a1e062cb80100ef5089664ecc9e8f01⟩,
⟨6559,0x35919a20e7066023811006f036c1a00cd06082dc14009904381ac0b80300100044018008,15,0xdd433d05050cca45a07f28cef2d32340c139194a1e062cb8ac790af⟩,
⟨6554,0xdd5899c2000e106082400d605c,59,0x43c89e6942a0e861d10ccf999b31ba6248c4c188631ee63f0726199e2d543c6ccce8f2d33384eb8ccd17b42f34658c7770eff32a26538ca50b2e1dee42bc04182c71cf85bb4cc58c3727483c0c9d393aa276a3718021198e02ca112cc9d993d13d2008077a8f01329810f4ac6800f⟩,
⟨6560,0xdeb899c2000e106082400d605c,54,0x87913cd28541d0c3a2199f33366374c491898310c63dcc7e0e4c2d543c5cccf199d2f685e687771951165c020c1638e7c2dda662c61b93a4274e4ea89da8dc6331c0594225993b327a27a40100ef51e026530ac6800f275c6570ccd194e32943c0c21e8042⟩,
⟨6561,0x67401c20db06082dc14009904b0240082021,11,0x6238c4a13742678501c9e6943828541d0c3a2193d⟩,
⟨6562,0xdd56a701f00e106883341900c103581680b0037,13,0x1848307628486938bc61e343b3cb550d47329c65287818b2e⟩,
⟨6563,0x6eab5380f807803200d605a02c00dc060011,17,0x183c309224ac2578a12178c3c68767994e32942cb861b8f031e5e65787820eee⟩,
⟨6559,0xdeb6eab5902210e7066022010007883841bc0db06b03501a00cd06082dc14009903c81ac0b80300100044018008,35,0x3e30afa9332176a44e48b4185719f233bcb4c84092f64340c136199f04e43bac7798eff32943c0ccaf0f0432ba3a487588e9e165c64f4780958f215e3bd4ca6000f⟩,
⟨711,0x13384001c20de06082400d605c,73,0x12072ab657acafa96b72c063e305da98542f2a667cccd9911324e6374c49188631f663e8c7c18f731f839307758ef31dfe65747490eb11d3c3bdc04182c71cf83cbccaf0f041ddc6680cd090af165c6688b76998b186e4e9c9d5158d334637749d7195c329c6528781999a27484ed46e30042331c10f40b280201dea112cc9d993d1e0265304f4800f⟩,
⟨66,0x99c2000e106082400d605c,38,0xccc04ad1a061a80b6094381bfc0b1ccd093ae32b86668cc58c3727484e9c9d513b51b8c0108cc710af087a0594225994e32943c0c59700201dea64ecc9e8f013298003c4f4958d⟩,
⟨357,0x2220fe03c81ac0bc03e,14,0x5e083431f265e50bcd0ad7118a23ac1ae195d1d243ac474f0b2e⟩,
⟨711,0x7f03c81ac0bc05801f00dc060020,14,0x57f0a9d0db06118bf0834314a62f0456b88c511d60d704f90b2e⟩,
⟨1085,0xdd56a701c20df06d836413206b02e00dc060020,40,0xa7214b451c8c001ab066347c982c7186e3cbc9d213b51b8c3bb8caf0f0432ba3a487588e9e329c008077a96eb2df4655c6ff17161a065b04caa195c32943c0c35906a028703c04ca60b2e⟩,
⟨6554,0x359026708003841b80d806082640d605c,44,0x54600405681c803c232f497d0d4705fc05bc61b8e490226200470b18f930f219947f498863106621082a0bd522e43f2c1ae194a1e0664f4780802017b02cb873e12d3215e563496210231dea65300078042⟩,
⟨1085,0x6ea84ce100070837c1b60c104c81ac0b8030,27,0x6238c4113741fca19943bf0666087a666835013ee2e2650e0c9e8f0117b02cb84f4958d2588408c77a994c001e0108caa195c⟩,
⟨6559,0xce806642000db06082dc140099048821c082021,15,0x199482a066628841a64c601893310a6204c9e958f215e1df85ec12c4⟩,
⟨6560,0x33a010006d830416e0a004c824410e01e,8,0x22de624ca1506990d4042bc9621023⟩,
⟨6559,0x67402000db06082dc140099048821c082021,6,0x332905c0ccc667cc9e99a0⟩,
⟨6562,0x24a080030416e0a004e8264122087,10,0xc601442310a41507f294072b1e42bc9621023⟩,
⟨6564,0x1baad4e03f81c20d904c81ac09e03701800a404001f,25,0x2c70d7c3e4cbe70335186e3cbc9d213b51b8c3bb81ae0f0332bc3c10cae8e921d623a783590b2e02de008077a994c⟩,
⟨6564,0x6eab53819908003841bc0db06082dc132091035818006e030,45,0x19881a4e3b3478d13001a8e5c5070b0e4a1c3a6690681943f20cc3f5c40098f9318061e4c358fe9310c620cc429884310462044f910af2588408c35919a0333e4b4c77a8f0132982cb8ca9194e32943c0ccaa195c⟩,
⟨6565,0xfe03c81ac0b004901b80c0052005,14,0x4260bc130923e4cbe597ce066a05bc1ae195d1d243ac474f0b2e⟩,
⟨6566,0x7f03c81ac0b004f01b80c004001f,4,0x58e1af83590b2e⟩,
⟨6567,0x6ea84ce10007f03841b60c104c81ac0b8030,64,0x208001f85e30080078c35603340375331a5fe0bf397b41f266698681906620f02004cd2995d1d243ac474f194e32944b1033d01130cca66885ec193d00405bacb7d19a0333e3c04597195732a8657061b90d71e06371879793b522e4669021e8e7c13d2408c8578ef53298003cac692d3008465787820eee⟩,
⟨1085,0x375426708003841b60c104c81ac0b8030,60,0x1600bb41ba97f62f5e5f30be48d03066a419843202fe02de61e840098c0217e50fcace19a71e5e4cc89da8dc6186e45a08b910d7334810f4caa195c1ddc0d70ca50f0332bc3c104f48e7c2b1e42bc96210230cf4044c33299a217b064f4010199f25a60108ac68ef51e0265300078b2e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨6564,0x4ce10007f83841b60c104c81ac0b8030,62,0xc3d9040240a4c0065e8f131da00cd4cc5818e05ac30dc9e0880127484ed46e3116f217e4194ace0eee06b83bfcca7194a1e063bdc4f909e9215e4b1081196eb2df45f3832484cd078c020005700ad06ea5ed0cb1843d333e19e808980200cca668896980422b1a2f605970ef5327a3c04ca6000f⟩,
⟨6567,0x4ce10007c03841b60c104c81ac0b8030,55,0x556cafa8ca830ee4e90b5b9040333432f498019541e263d8c7770eff329c652878192c42dd65be81e300ad06ea5ed0ccf867a022600805138bbb2c065c507c68bc31f28669033417e732c627a4cd0066533444b4c021158d17b03bd4c9e8f013298003c597043d⟩,
⟨1085,0x26708003841b60c104c81ac0b8030,32,0x1e386550980199a1c904ed4cd397141f1a2eec5e18f94334819a0bf39963087a27a473e066533442f60597193d33404b4c021158d1dea3c04ca6000f⟩,
⟨6564,0x26708003e41c20c104c81ac0b8031,31,0x378c78d1398276e6478c43188514dc45c87e593b51dfe6538ca50f0313d242bcac692c42046257049e097d25a601087808ef5165c65300078ad7⟩,
⟨6567,0x2000f8070836c1b00c105b826412208703801ac0c0037,19,0x289c7898f1a26003918c7c98832b3845c87e58eee329c65287818b2e25a642bc9621023⟩,
⟨6568,0x1f00f004001c00d605a02c012406e029,11,0x28ecc26086432c63c4c78d0f1c1ddc6538ca50f03⟩,
⟨6569,0x1bab13384001f00f1070836c18206b02e016009203e018809003a008,32,0x129a3d387b18b17144e3e50ccc8cbd2e28580c02c18601bc6658c7760ef332943c0c4f4958d1cf84b4c021095c165c662cb7596fa00403bd4ca6000f⟩,
⟨1085,0x13384001c20db06082640d605c,59,0x10f017680b1015a02c01ba98102fea5ebcc24984714762190797995c335266a017f0c3727483718cd399a402de24f0400897d12b810f4ccf86b23340377456b8eee06b86578782194e32943c0c4f48e7c098219e8089866533444b4c021158d17b02cb8c9e8f0100403bd4ca6000f⟩,
⟨6567,0x26708003e01c20da06c83041600a004c825811006b,14,0x5ea94501ec665708b798bc1c5a4eb077f994e32943c0c5970e7c⟩,
⟨6569,0x1bab13387f03e01c008003e81f00e106082f01600ad04001c00d605c,17,0x155b2a624c00ba20f131e5a54c0a280de31ddc3bfcca8994e32943c0c9698042⟩,
⟨6564,0x13384001c20c104c81ac0b8031,69,0x17b30c0a133430a86bc18b8340c4a6995432b866a461b8f701c2c6444c9399201df21a80833188631086208c4095932a7a50a8ace0a6e17aa3fb87f791721f96669c49e19a412fa1c884ae0ad71de6323c77f994e32943c0c4f48e7c2b1e42bc96210230cf4044c33299a225a60108ac68bd8165c64f478080201dea6530007843d⟩,
⟨6569,0x1baa07f03e019c06b02e012406e030014807c03a005,23,0x185430106bc18b85f2068199a505906550797995c1ddc3bcc647995e1e086538ca50f03165c05bc17f035c⟩,
⟨6554,0x13384001f00e106082640d605c,56,0x2d6632f4ccd0f8d32a81b487b180582fce3e50a28196333520bf80b78c370ccc200470b06a020cc3fa4c43142a2b382f547f70fef22e43f2ccd3835c1dfe6528781802013d239f0ac790af2588408c33299a225a60108ac68bd8165c3bd4c9e8f013298003c21e99a4⟩,
⟨1085,0x99c2000e106082640d605c,57,0xf26122a5f38cc4018003024e603330c371da020049db991e0d4056f0ae28fe9310c6214a15159c14dc2c908b90fcb1c586668cd2043d0cca668881192c4215e3bfccae8e921d623a78ca7194a1e0664f478080201dea65300078bd81cf827c84f48b2e2b1e56349698042⟩,
⟨6554,0x13389282000fe07c83d81740ad03580f8060029010006402c005,42,0xaf19531324e648078b991b32342eecad90b141f181f4476806d205700248bf297cb30b45e94bd217a1009e3e4ccb182fc065c05bc777035c32ba3a487588e9e32a26538ca50f032b1a27c84f48b2e⟩,
⟨6554,0x69b84ce10007c830417e09804881ac0b8030,46,0x5770af930a83e30bd117a71a8c3d306e315a32a10535cc8e9504315462a0c529086100266682978ef90e941a80ac9953d285456705370b241dd63bcc77f995d1d243ac474f00201dea2f6059709e92b1a163cc9e8f01⟩,
⟨6564,0x4001f20f206082f816e0b00548280122087,2,0x87e9077⟩,
⟨6567,0xd37099c2000fe07c83841820be05e02c014009803580c005201f,58,0xafa8f172dd256c0ae20bbb289656c8bc00b141f181f4476806d205700248bf297cb30b43e4ccb197a52f485e84197029a0d6416747770eff32ba3a487588e9e32a26538ca50f0317b039f04f909e9165c04480b780201dea0bf02c7993d1e020d70c5e991c317c5108ac7958d⟩,
⟨6569,0x99c38210007c83841820b0035817006001e,46,0xc0001e12f9230f80490d03197a0cc87681433186e389cae0104520845b7083a10460d321a801ae194a1e06008073e158f0b1e64f478088013348666821e92d30084563477a8eff3298003cc609893317861e8c7d98c0⟩,
⟨6567,0x4ce10007c83841820bc05801ac0b8030,54,0xb9c97552ea0557c98015d51d9a3b4004919522b785f2ccb195b32f480cb8cd3829a0b3a66a4c88991c318262fcc5f18bc28846538ca50f0317b039f04f909e9165c563c089002005f82004cd2199a25a60108ac68ef51dfe163c21e993d1e026530007835c⟩,
⟨6569,0x3755ac708003fc1ec0f407882f81700b0057829811c078,3,0x4a14aa50f5e⟩,
⟨6570,0x334409c04c02000fa06b02e00f8070030,7,0x6150bf10de611f83bac7798b2e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6567,0x26708003e41c20c105801ac0b8030,52,0x335256cc78b8f9317742f0ccd50f8c32c644248240129065c3be43bf15e6280e5498b019606334e2004cd20eee06b83bfccae8e921d623a78ca8994e32943c0c0100ef517b027c84f48b2e2b1e5634969858f327a3c047b5199a087a0108ca6000f⟩,
⟨6569,0x3e81c40d605c01f00e0060020,9,0x18542fc4379836c0bba15f23bac7798b2e⟩,
⟨6571,0x4ce20d01c00c00520240100064028008,5,0x54005040ae0bd197ca⟩,
⟨6572,0x1a9c12505c028010007e83e41c20a004c02000e206b03000f8070030,15,0x3920b430d47186e5060496891511f83bac7760f03165c64f4780994c⟩,
⟨6573,0xdd56b1c2000ff07e83e81f20e106e03041780b7,8,0x323856b0c94154c2bf856847b51780⟩,
⟨893,0x37ac26708003e41c20c10358170060020,60,0x197a02b433296b306fa5060cd695ee1f262eecbd819ac30765f8ccd58f8c335204a4cae8e921d623a785ec158d1cf827c84f492d302242f405970ef925c64b800b780201dea0bf021204c1329223ac462858f087a64f4780994c001e0d7078d194e32943c0c97599a700846550cae1963⟩,
⟨6572,0x8943f019c08003f41f60f907903841780bb05b828013a09a,7,0x4cb8b6d13082b4a57b0a0c1780⟩,
⟨893,0x1bd613384001f20e106081ac0b8030,64,0x21585a1876680922f9461546f30f8c33584ef0c471897312a6250c8f92720ee44f3085887490e7a1d2839e037d32a4658c1ae0eeb1de63bfccae8e921d623a78ca7194a1e06008077a958f25a6163cc9e8f01333410f45e80b2e25d64b7421204c1329223ac462957f1df24b8cca6000f25c0669c021158d⟩,
⟨893,0x13384001f20e106081ac0b8030,47,0x57387a6191f09c01dc885887c71da037183a4873d0e941c9c15c009200cc04acbe7037d05f805bc21212e325c0669cccd08c511d60d70ca48bd813e427a4597158f2b1a130402101120b1e10f4c9e8f0100403bd4ca6000f⟩,
⟨4268,0x37ae24a0f004001f00f0070828013e09d04c02000d606002e00f8060029,25,0xe4d28302c547c688911b8c3798049006630b25f387758ef3329c652878180201dea0bf02c7993d1e026530007835c⟩,
⟨4268,0x99c2000e106082b815809d0358170060021,51,0x60f8be689340124224478d19632158109097594423180625c93913cc31f83be43b908c511d60d707758eec329c6528781994900402f6073e158f09824b4c021058f327a0df4a03873c0e521cf48588ef528541d28780994c001e10f4597158d⟩,
⟨6554,0x19d008003c81c20c105b82b413e09d048823810e01e,21,0x123d2d965b68820104520e81a64c3d188e31266300c5e98be3178510892892e02b1e4b4ca03942a⟩,
⟨4268,0x267080038418209d0358170060021,79,0x2914c2306060c0435440a38f2f32b857dc6bd85ed186e192458a8dfe2db43dc01a1104224e4411483a069924f661e8c93992031266300c5e98be31785108971954221586668a1510b10e7a1d282ce87290e782b5c77708c511d60d707798c8f1dfe6578782195d1d243ac474f1951329c652878180201dea2f6059709e92b1e563496980420b1e10f4c9e8f013298003c1be9407⟩,
⟨711,0x6f5b5380fe07c03200d605e01b80c0040019,15,0xb1c50205ed1e5e3e4ccb18eee1e066578782195d1d243ac474f0b2e⟩,
⟨711,0x4ce100070830416009f04e81ac0b8030,45,0xf63026c349030317a7058e30dc3248dfe208449c8822869924f661e8c4998c0317851087798c8f1e063bdc0100bd8165c27a4ac792d30b1e10f4c9e8f0106fa501c85606c7208c01088588ef53298003ca15158d⟩,
⟨6567,0x34dc26707c030416209103580c0040019,28,0x1268224478d0bc63076658ccd5832e05f805bc21212eb118a23ac1ae0eeb1dd86538ca50f03329227c84f48b2e098204480100ef5⟩,
⟨6572,0x6f5b4dc26708003e01c20c104c024410006b01800a404001f,52,0x1da051140490f8c2b384c00be58bb506840b48bd21855053466ac17e016f15ae2314475835c1dd63bcc77f995d1d243ac474f1951329c65287818bd81cf827c8ac7958d25a604480100ef5334e163cc9e8f010d6427a45970f2f32c665787820eee⟩,
⟨6574,0x6eab58fa9c08003e01c20c105b82c015209d048822810e069,17,0xecf207e41c49289201288462fcc5418a6231e3b40ac79407204841e09699107⟩,
⟨6575,0x19808003881ac0d005c0278134060005,7,0x60000f0983a198624d07758eec⟩,
⟨6572,0x37ac267080038418209d04001ac0b8030,48,0x288462fc90098a8314c463c83895031e2e66bccd70d03197a3f64838110720f0409040099ac1ddc654477b80201dea563cac692d3280e1a8016399a721580df42c7843d327a0108780994c001e6548ca7194a1e066550cae1963⟩,
⟨6572,0x1bd613384001c20c104e81ac0b8030,50,0xaf216e41df23930838909131f661e8c9398bf318062f4a1f8f93260050605e08bc6178e66b079799631ddc3bfccaf0f0432ba3a487588e9e32a26538ca50f03165c3bd4ac68e7c25a6501ccd390ac06fa163c21e993d1e020108ca6000f⟩,
⟨711,0x13384001c20c104e81ac0b8030,47,0x53b48189954186e0e8c83811071b8c0bf404580801002049414d012b300a5e9ccd606a0058e669c856140706b83bfcca50f031dee2f6073e09f213d22cb8ac7958d25a60108089058f087a64f478080201dea6530007837d⟩,
⟨4268,0x6f5f4dc26708003041600a004c02440d606002e00c004001d,23,0x1a5814d1078204802001e3080106ea04acbda17a717b056344f909e90224163cc9e8f0100403bd433d0b2e⟩,
⟨6572,0x12504001820bc05b82c014009f04e0244110087,7,0x453ca9294421fa850a8823158f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6575,0x6eab5381c107c02e016e0b0054826011006b01b80c003e01d,23,0x2f18156150305fa465061b98a723dc6304c5f035c1dfe65445970ef70b1e64f4780994c32a46538ca50f03⟩,
⟨6575,0xdeb6a702000f807083041780b705802a413809804881ac06e030,42,0xbf0834311f81af85e08f93287e66bc35906a03358340c7ec907820482b5c46288eb06b86528781995d1d243ac474f0ef517b027c8597158f25a61994c9e8f0132983cbccaf0f041ddc6550cae1963⟩,
⟨6576,0x13384001c20c105e01ac0b8030,55,0x62fcc3c943f20803e4c98003c617822f181ba88fc2f605f8ccd5812905f805bc40099af06b865747490eb11d3c6538ca50f032b1a27c84f4811200403bd433d0f2f32c642b0cd3858f0cca1d241638b2e327a3c0421e92d3008439f0ca6000f32bc3c10777037d⟩,
⟨711,0x99c2000e106081ac0b8030,37,0x129335420047c60bc720ee580ccd810ac334e19943a482c706fa65747490eb11d3c6544ca7194a1e06008077a958d1cf827c84f48b2e25a601082c7843d327a3c04ca6000f⟩,
⟨893,0xdd503e016e07d03580f006e0240100064028008,16,0x504150cbd184dc30aa3d285da8eeb1de63bfc4f90b2e1e5e65787820eee⟩,
⟨4268,0x69b841a0c105b81e40d603c01b80a4040019,17,0x4dc0a8636fc141012c01285e8cbe50ef713e42cb8089016f00403bd417e035c⟩,
⟨4268,0x37ac26708003e01c20c105401ac0b801d,62,0xb9c955b2bf26448c9396b72d6661e8c3b9876197a410005683c606f45ec085616031f180df498019541e2e3cbccae19631ddc3bfccaf0f0432ba3a487588e9e32a26538ca50f0313d25634969804202242604391094812782cb81638ad702de008077a82fc1002163c21e993d1e026530007835c⟩,
⟨4268,0x26708003e01c20c105401ac0b801d,55,0x4c008200f1330f236fcc4b04e024e450a88230649078c150c2a806a0099a0de814b028205560ca8be717b42f4e42b017e016f1278200456b8eee06b86538ca50f0317b056344f909e925a60108089058f087a64f478080201dea653000789810e4425201638b2e⟩,
⟨6570,0x6f5f3440c104c0170082037018807c03a005,9,0x8006f40aacbda17a713e404482c78722⟩,
⟨1287,0xd37047413007903580f807002000f807402c010,20,0x1a96177030a815d0a0e0824bd1978e2f6a5ec0bd70eee11d62cb801200201dea163cc9e8f01⟩,
⟨1287,0x13384001f00e106082700d605c,46,0x97d0cbd208002b41e3037a0a0e6550797995c32c666a829786a0335841dc83c102421583bb8ca50f0332bc3c105ec158d13e427a426092d3008404482c7843d00403bd44c0872212960b1c5970665327a3c04ca6000f⟩,
⟨4268,0x267080038418209c035817003e00d,55,0x57d0ad7992712ce61dcc3b0dc620803920b0196b325f43e3065e8de632a86150cae17a232c60a68cd50eeb1de66528781995d1d243ac474f0bd82b1a39f04f909e925a60108089058f087a26044ae02c7165c141c1e30080015a008077a8665327a3c04ca6000f⟩,
⟨6576,0x4ce19f08003841820be04601c00d605c,24,0x1bc63c68b01930028844100c601879312e6258ca7194a1e063bd4ca6000f2b1e56349698042130225701638b2e⟩,
⟨4268,0x13384001c20c104e01ac0b800d,35,0x3c64ae00b1520e81a6482299b012786690a1510460d301a8085603c615ae3bfcca7194a1e063c0477a994c001e2f60ac7958d25a601084c0895c12960b1c5970507⟩,
⟨5568,0x6eab4dc11808003e41820bc05b828013e09c04881ac070031,28,0x2b943c646e315af317824f0c8f86ff12bc5108cd20698335850a83638ad71dfe6538ca50f031dea64f47808bd82b1e26043910b2e⟩,
⟨1287,0x99c2000e106082700d605c,56,0x23e830dc40082fd05f8371814d01ab0d405700bc016031f183798c2b97a332c65ec8bd817b406ea42b0283866506b83bac7798f031dfe65747490eb11d3c3bdc5ec158d1cf827c84f492d3008404482c7843d327a3c040100ef53298003c4c0895c0e4425201638b2e⟩,
⟨4268,0x1baad3704001f20c105e02dc1520a004401ac06e031,16,0x315425fc8c78a6e1ea843f47b50eff32a26538ca50f031e0226048838ef5⟩,
⟨5568,0x69b81820bf05e02dc1520a004401ac06e031,10,0x7fd98aa1df225fcac9953d14dc3c0477a8981⟩,
⟨4268,0x1baad4e04001c20c105b82a413a09103580dc062019,36,0x2f4c612c6920da80bda30dc7a711ee12bc51088c395c0335c3cbc856110720483bb877f995e1e086538ca50f031e023bdc0100ef53298563c969898112b81c885971407⟩,
⟨6576,0xdd5099c2000e106081ac0b801f,79,0x29ccafc85ed12bc649cb48975c318262f4a22943f2b3850607c98f8c068637981fb820430a80f28bc717a22f425e9c14d052f118a23ac7758ef31dfe65747490eb11d3c00905ec0e7c13e4563c26092d30224008077a898112b81c884a58689280e6570ca902fc10020d709800f17127842b0283858f087a64f4780958d13d22cb8163994c001e2b5cca8994e32943c0c7770042⟩,
⟨4268,0x6ea84ce10007083040d605c,59,0x5bd4b74927f1c923be4b6e925c279829a0820107424f649c834c895e31f661e8c8a1893318262fcc6018bc28846668a1510b1208c1a80cd813001e2e24f08560ad71ddc3bfcca8994e32943c0c5970ef513d239f0ac7958d25a601082c7843d327a3c04ca6000f13020b1ca038507⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5230,0x6eaf4dc10007e83841b80c105f02f016e0a0035818006e031,39,0x51b872696dd29245cb8b8c95fb2c4e5d44b9f15a821563e5058b8a6114d63d384af18fb324e62c4c6098c0317a62f8c5e14421dd83bcc77f8f011dea563c4c0895c12962cb8c301963⟩,
⟨66,0x4ce10007083040d605c,50,0x60d878605fa021c361099505342c4058a01ab0d40289c5088f9428545670a37141830c05e9c6f199632158501c283894b1290257016381120b1e10f4969804213e439f0ac689e91ddc0d707760ef3327a3c040100ef53298003c5ec0b2e⟩,
⟨711,0x69b81820bf05e02dc14006b0308124062019,27,0x2c5cc2d0f931e9c5e84bd38967012e17581ae0eec1de665747490eb11d3c008077a895c1296657035d06a028543c04597159c⟩,
⟨1085,0x1a9c08003841b80c105f82dc14009d04881ac0c2031,50,0x80892032d2254b491f8f17247a48ec49e18ce31866238c43907830f661e0c3b9876207e409497a0c37058e163c92899a215ae3bb877f99511dea3bdcc9e8bd81302501c77c95932a7a654835d06a028543c04ca60b2e2b386538ca50f03⟩,
⟨1287,0xd4e04001c20c105f82dc14009d04801ac0c2031,45,0x17562e7254b0a8e967712fe644061b98aa314e629416394680b1e540c85b8f172902441c250093f08962b5c7770eff32a23bd4c9d993d1302501c77c95932a7a654835d06a028543c04ca60b2e2b386538ca50f03⟩,
⟨1085,0x6a702000e106082fc16e0a004e81ac0c2031,36,0x1e3424f084b107830f630dc82002c7282839d4739058f087a4944cd105070d743be435015932a7a50a8ace0ad71dfe6538ca50f031dea64f4780994c17b02cb84c09407⟩,
⟨1287,0xd3707041c20c905f02e016e0a004e81ac06c031,21,0x157f1df227509289048209c412c81f9042127e47b856b8eff165c3bd477b8981316262f0c3d18c0⟩,
⟨4268,0x7f02000f707083201780b704e82000d606102e00f8070019,42,0x6d40ecf1e5e57e4a0c15b31f183e4c5398de616286570c25185430b4658cbd297a22f425e9c04b85d61ddc0d707758ef332bc3c10cae8e921d623a78ca7194a165c008077a994c1e9c30dc781800f⟩,
⟨1085,0x100070830416e0a004e81ac0b8031,30,0x49f90c53344163c856050712bc649cc6098bd317c510821e940715ae3bd4c9e8f013298003c72e8bd8130225704a58939165c29bc021158f⟩,
⟨1287,0x69b844a1b60c804001c20c105f02dc140099035818406c031,18,0x82709d422b44cc0738916820ca408c49f90c5215e2b5c5970f011dea2604ac79883⟩,
⟨1287,0x4001c20c105f02f016e0a00358170092031,46,0x97d1040197a0f18225995402b40de8219195c2f5e658cbd1032a012e17582c7850730f462c4c6018be317851081ae194a1e0664ec72e8bd813021c8849c8b2e14de0108ac781130cca10f4c9e8f0100403bd4ca6000f⟩,
⟨4268,0x3755a6e11283841820bc05b8280132088035812406c031,30,0xfe8da810c83d38797896705fc05bc9da8dc6100245c886298831ddc23ac1ae0eb132bc3c107808024004026044ae0939165c42bc77a995c⟩,
⟨4268,0xdd569b81c20c105e02dc15a0a004c82440d606102480d806201f,34,0xc0303e32f5c1af462081670812340c820115b20cc61e0856130020463bb0647993d1e02008077a89810e4425205970f171cce6544ca7194a1e063bb8caa195c⟩,
⟨711,0x2000e106082f016e0a00358170092031,52,0x1fa600890317b12a06438ccc3893f089642b0caa0f1732a4657073386ba0b1e3be435002c72b2654f4a15159c0a0e2b5c7770eeb191e3bfcca8994e32943c0c77b80201dea64ec72e8bd813021c884a40b2e14de0108332843d327a3c04ca6000f⟩,
⟨1287,0x1a6e08003841920c105e02dc14009c04c81ac0c2031,30,0x35d06a01e3466b0841143f127e6300c3c98d11fd26214c42188123c040a89d210d71cce2b5c77f994e32943c0c7808ef51dee2f605970981⟩,
⟨4268,0x6eac2000e106082f016e0a0035817006201f,49,0x17602b5a3c707b1893c323835448f718be0bd03718268815c287e048419517b42f4e1ae8cb18ad706b83bfc782994e32943bdc4c089481272563c089866500403bd42c78507186e0b1c781843d1cba01085ec0b2e327a3c04ca6000f⟩,
⟨6554,0xdd569b81fe0e106483041780b705002440d606102e00c403a019,32,0x2f465ec0cbb03751e5e0f1817e097c207e20044af187a23dc6304c60143f2b383bb81ae0eff32bc3c107808ef713021c884a40b2e2b1e044c0100ef5⟩,
⟨6576,0xfe04001e40d606102e00f807001f00e8064010005,16,0x6861b0c7c997a1065465d82f40ad7118a23ac1ae195d1d243ac474f0b2e⟩,
⟨6576,0xdd504001fc0e106482e016e0a8050024410006b030817007c038018807c03a019,30,0xad8173d2d1057288e790812d0c3d88cd816911e2e0bf049e080115ae3bb81ae0eff32a22cb877b80201dea6530007898132a46538ca50f03⟩,
⟨4268,0x2000e106082f016e0a004881ac0b8031,53,0x3431f265eb8bda03750d7a0f18681903f1fb241e0cd8199a32a8657085606a03358409456b88c511d60d70ca5195d1d243ac474f098112b81c884a4094b1272563c089866500403bd42c78507186e0b1c781843d1cba01085ec0b2e327a3c04ca6000f⟩,
⟨711,0x10007083041780b705001ac0b8031,47,0x36dc5cf83432f463e4ca1f97b02f5c5ed08f71987127e112c8560507186e0b1c56b88c511d60d707818eff32ba3a487588e9e1dee008077a993b1cba01085ec098112b81c884a4094b165c563c332843d327a3c04ca6000f⟩,
⟨1287,0x11d07e02000d605c,11,0x3798c2b8f8c2f645ed07758ef332ba3a487588e9e⟩,
⟨4268,0x197608003c81e20e106683241740b0056028013808e046022810e010,6,0x901987b207e4540224044b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨711,0x8003841820b705001ac0b8031,63,0x5528b7b13692eb827504e491d3322862c4c3d9876246240f89800f171278412083b8cbd078c112c0ad037a0864141ccaa110932b83be473115e617aa5498b019582058e044c332843d15ae3bb877f9951329c65287818ef700403bd4c9d993d1e0265300078e5d17b026044ae0722165c29bc021158f⟩,
⟨711,0x4001c20c105b81ac0b8031,52,0x225840dc8928c37012e552cbd1950332a4141cbd80f17220e658ccc384a0127e163c3328e6f03f2113c73692d3270a50085e61462058e2b5c777035c1dfe6544ca7194a1e063bdcc9e8f0100403bd4ca6000f1cba01085ec098112b81c884a40b2e⟩,
⟨1085,0x47419806b030817003a011,10,0x65e997d32943c0cc0117b132a86570cb197b4⟩,
⟨4151,0x7c42000fd07603a01b80bc05c02c0152087,7,0x524cafd90fe324e62a8c879913⟩,
⟨4158,0x23a100070830417806b02e00c403a011,31,0x5578b5510372d6e5acc21e950329bc3c5c49f84a009822b5c77719511dea65300078e5d00842f604c0850712b82cb8ca919632f686538ca50f03⟩,
⟨6554,0xdeb69b840a10007e83c41d00e106683041780a004881ac0c2031,36,0xd860d0c7c986a02a86509c77c95e825e2577492a15fb2080649cc3d990f322655589728ad7118a23ac1ae195d1d243ac474f0f011dea26044ae094b165c4c00b5996b7⟩,
⟨6554,0x37ada9c10285e023010007e83c41c20cd06082f0140091035818406e031,42,0xc9591ce2c504eb87a60ddd27262a6851d858f18bc025c7978c372ebc5a44768199a2d6e5acc777035c32bc3c10ca88ef7327a3c040100ef5329826044ae0939165c6570ca91963329c65287819300⟩,
⟨6554,0xdeb08142f014c09804602000fd07883841820bc0358170062010,42,0x84a96912748340c61b8160198430fc69701e1197a66682118f2a118a23acca880201dea39740210bd813021c8849c8b2e13580b1cca9194e32943c0ccaa195c32c6113c225993b327a3c04ca6000f⟩,
⟨4158,0x11d08003841820bc035817006201d,61,0x3e01a06102483f903025e840e461b821f012e1be02c794de1cce24f078d199a0896113c81f195432b85f48c0118482f465fb0c0319630a0e5ec4bd817ae2f682b5c1ae0eb11dd8323c77f994e32943c0c77b993b327a3c0401200201dea39740210bd8130225703910b2e13580b1cca6000f⟩,
⟨6554,0xdd56a701e00e1060828012208c0358184098031,33,0xf5402a2421c61b98a7207261ecc3c114b25f4163c81214de197a399c49e19541e34657056b8eff32a26538ca50f03165c3bdcc9e8f0100403bd4ca60981⟩,
⟨6572,0x8743f01a80cc05e01e00e707083041600a9050026411008704001c00d6037,16,0x147637747898ed0275837188c110c81fd83bb877f994e32943c0c9c98f1c⟩,
⟨6576,0x7e03d00fd07803a41ce0e10640304150099,3,0x4e60baa14bc⟩,
⟨4315,0x3f019808003e41d00e105c0280132087,2,0x86d93b5⟩,
⟨6572,0xdd5ea7023810007e83c01c20c806082f01600a0048823010006b03080f006e01d,57,0x4d10d4066a0a168c5e144e3c4c86d99b0100266b074694422be86300c8e18ff314e620cc93987a30f061dcc3b10402d664be865e99541e403c708118e672726163c04b8c371ddc3a781ae0eb11e0a6544ca7194a1e0664f4780811302b4008077a994c165c5e9cc261963⟩,
⟨6576,0x1babd3706442000fd07083241820bc04c81ac0c2010,25,0x17190d7457f0b8a06a0266c3fb885e12b627484e4c77f8b2e1dea113c2258448327664f47808ef7324e61dcc419878⟩,
⟨6570,0x2000fd07803841820bc035817006201d,46,0x9398b15208c1540350004f3354163ccd8189330ec40fccd6098112b8252c49c89ac058e020032484cd12905e9ccb1999a078c0de8225993b327a113c219072202263c040ad103e00403bd4ca60e5d00842f60597000f⟩,
⟨6570,0x10007803841820bc035817006201d,24,0x1bc666a8ccd095c02b439740210bd8089e112c2190722327664f478083c606f440f808980201dea65300078b2e⟩,
⟨6577,0x36f9a6e11287c02000f107083341920b004c02000d603e01c00dc040010,37,0x16006843718400968822cc47d4bab17552cd05d10aaf955108905a4456b88c511d60d70cae8e921d623a78ca8994e32943c0c77b80201dea4c00225993b327a3c04c67191c⟩,
⟨6578,0x11907e02000d605c,11,0x3798c2a0f8c2f445e9c7758ef332ba3a487588e9e⟩,
⟨6577,0x6df35382250f804602000f10708334160080035818407c03801b8080032010,10,0x61b99b1012e17d41ae0f03165c008077a994c⟩,
⟨6579,0x1b7cd9087c0390100078838419a0c90580264122088,8,0x2cd04598ba2155f27485544b489300⟩,
⟨6580,0x6442000f207083601a00cd06402e0140099046022010e04c,14,0xb29963d196232a4b4f14512d605bac7f718c331b061dcc7d1879⟩,
⟨6577,0x4001f80f1070830411806b02e0130062010,67,0x3798c2a0f8c308e613050908641bba3cbc9d613b51b8c66d061b99b31002432481193930b1e66c4cd90cbd32a86548cae0de31ddc3bac7798eff32bc3c10cae8e921d623a78ca8994e32943c0c72e804217b02570391094b12722cb84d602c730ec6338c3c191230f4410098009811dea113c225993b327a3c04ca6000f⟩,
⟨6579,0x11807f03e010007e83c81e20e106803341780b0,5,0x173e2ab657d0b5b96b3⟩,
⟨6580,0xd6483841b20d404c8170092005,4,0x33164ea89da8dc6⟩,
⟨6580,0xd64e7404cc2300e206602380fd07883901c20d006603201700b0050022010e06b0308170092018,20,0x2ab05d7035d198b0d4031607f88fe70ade66d086c963c2e7c3bfc597002032b865502c7993d⟩,
⟨5618,0x35921fc0fd07c02000fd07883941c20d005f82f016007a,7,0x3dc0af417142be457fcafc955a⟩,
⟨5618,0x359219108e04001fa0f107083041780b00358170030010,38,0x61b99b4336057c896290232726163c7798f031dea39740210bd8165c113cc9018763186620cc3c18c033666448c3d192730ee61ec980044b327664f4780994c001e3bfccae1954⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨4158,0x8003841820bc035817006201d,49,0xddd212c30dc2f08dc6012e0ca8af917a732c66570caa0cbd336666c4c89192730f661e8c3b9040260066a81e3044b089e05681bd0432207c044c1ae0eff32943c0c0100ef5327664f4780994c001e39740210bd813021c8849c8b2e⟩,
⟨6570,0x6c8c3e010007e83c41ce0d00660324160080035818409803e,16,0x1a222c406498f942aa455887760ef332943c0cc30196332b83aa47828eb1⟩,
⟨6580,0x197611688743901c407903c41d00e407083301920b0050022810e010,6,0xb3d9011210211202259677⟩,
⟨6570,0x1b23d3704001fa0f107083701980c905e028010006b030813007c031,24,0x100212208fa99b4319c6310c891910321c66a8ba0154b1d5259dc7588eff1e0a2cb877a8ef7327664f47808981⟩,
⟨6581,0xd64ea702000fd07083701980c105e02800d606102600dc062019,36,0x1a8c17a08398f6320724bd08b194de0890112c49e04a01e3866a861b80970bea2b5c1ae0f031dfe3bdc0100ef5327664f4780994c130225704a58b2e2f4e658ccae1954⟩,
⟨6570,0x359210007083301820bc0358170098031,54,0x304142d27be621c324944231024c208ee058123b44ebc6ee8d52331a317861b8a2733543d8c78e137e2650399c9c9858f336a3c0c77f8ef700403bd472e804217b026044a589ac058e50086d199632830378ccae195412b82cb8332903e327a3c04ca6000f⟩,
⟨6581,0x3647a6e08003f41c20cd06082f013a099035818406e031,23,0x40dcaae9501144e24fcb5b96aa1ec6414c78e137e2650399c9c98ad71dfe3bd45ec0b2e13025008cae1418⟩,
⟨6582,0x3647a6e08003f41e20dc06803341920bc05002740d6031,19,0x24fc83791f530f66440c8997402abc552c75496b715ae3ac477f8f05165c3bd477b8981⟩,
⟨6570,0x1ac908003841820bc0358170098031,45,0x114b24a440e4a6f0448089624f02500f1c336c59c461b80970b1e66d4cd514182f4e378ccb1995c32a82b5c1ae0f031dfe3bdc0100ef5327639740210bd81302257059709ac058e5008332903e327a3c04ca6000f⟩,
⟨6581,0x3647a9c08003f41e00e1066830417809d035818406e031,30,0x827103025e830dc83814de0896025cbd3893c0940163ccb18f1c336a657056b835c1e063bfc5970ef700403bd4c9d993d1e0265304c09402⟩,
⟨6582,0x1a9c08c03701a00cd06082c01520a004e82440d6061,19,0x25c61b858f20724ca0820105224a40d707818eff165c3bdcc9e8f0100403bd4ca614de⟩,
⟨4482,0xd9169b844a178078039c1c20c105802a413a08003801ac06e018,23,0x28ec6ee8f131da04eb86e3118221901604c8e18a731063bb8ca7194a1e065008a6f10290b1e64f47808ef5⟩,
⟨6583,0x3757a6e11204001c20cd06082f01700b004e82500d6061,15,0x1ae83501543284e3be49ef944226124c20c5f188f165c3c04a01140e⟩,
⟨4482,0x3757b22d3704001e00e106683041780b00548274100070035818406e018,28,0x231252448598e8d219045a08c118a7310666dc81493280b1e3a787589951329c65287818ef5327a3c04a01184c32c653787900f05⟩,
⟨6584,0xdd5ec8b53810007803841a00cd06082f015209d035818406e031,34,0x8fa0bb41e26371861b996e0118025c8c104a0089666d8777035c1dfe6538ca50f031dee008077a993b327a3c04ca6098112b81c8849c8b2e28045038bd39963⟩,
⟨6584,0x6eaf645a9c08003c01c20d0066830417809d035818406e031,39,0x56dc7898c370bd0371804b81600b1e61ec9941336266241008291252127824fc40099b815ae3bb81ae0eff329c6528781993d1e02008077a994c13021c8849c8b2e28045038bd39963⟩,
⟨6584,0x3757b22d4e04001e00e1066830417809d035818406e031,19,0x460804b81f1186e24fcb3892fa33705e9ccb18ad706b83c0c0100ef5329826044ae0b2e⟩,
⟨6581,0x353810007e83c01c20cd06082f013a06b030813006e031,16,0x3334494822584a01e3466e0cda994e32943c0c597193b327a3c04ca61402⟩,
⟨4179,0x4001fa0f106e03341820b00500274122087,7,0x649cb141877266c41bc82996b7⟩,
⟨4151,0x8003f41e20ec07403701a00bc05c02c0152087,2,0x81b955e⟩,
⟨694,0x1a9c08003f41c20cd06082f013a06b030813006e031,42,0x15b17a7336e317804199632e763cb461b995229f653f4a8114e92a0640dca6f093f0896414cb5b96aa336a2b5c7770eff32a26538ca50f0300403bd4c9d993d1e0265304c0872212722cb8a01140e⟩,
⟨6581,0x1a6e11884602000e806082f01600a905002400d6037,14,0x77c9427285852040d8144221fc4328c6098aa1e02008077a94de⟩,
⟨6584,0x35381ee0e404601fc0ef074034015c0a904c02400d6061,15,0x443861b8dc6012e2e7c2c7835c1e062cb877b993d1e02008077a994c⟩,
⟨6584,0xdbe6c8b53811808003c41c20cd06082f013a090035818406e031,38,0x7f593ae310a4df4c54988f231e432481499b81df25520baa91082e7c5ad4a95155e2aae644cc8698d1336a540ca6f093f15ae3bfcca8994e32943c0c5970ef532982604a0116aa⟩,
⟨6584,0x10007883841820bc0358170098031,27,0x66c492904c1337066c8cae19521bc60ad865e99aa0cca40f8c9e8f0113580b1cca60e5d00842f60007895c165c6538ca50f03⟩,
⟨6570,0x8003841820bc0358170098031,28,0x3334494822584a01e3466e06f182b6197a66a8ca7194a1e0664ec72e804217b0257059709ac058e5008332903e327a3c04ca6000f⟩,
⟨6584,0xfc078033010006b030817009a005,18,0x6f318571f18600cc0281e119923c686f18eeb1de665747490eb11d3c6538ca50f03⟩,
⟨6585,0x35380e106081c40d606102e013406e031,40,0x35641cc2f412f420721fdc61b8d27012e60f4c1597a3300660040f0858f29bc112c6648e67127820f82500ad71d3c0d707588f031dfe3bdc0100ef5327664f4780994c130233a05ec0b2e⟩,
⟨6584,0x8003c01c20c105e01ac0b8031,52,0x2c02004cd8103020fe41286818c370896330861f84b41a5c351c0f098052f4e6550cb18f1c1e2e66e07770eff32a26538ca50f031dee008077a993b1302257039109392804199481f193d1e0233a0cdc99aa13580b1cca60e5d00842f60597000f⟩,
⟨6586,0x6eaf4dc10007e83c41c20c906082f01600990358184038010,17,0x108231a2620433112b6274866c099413931dfe3bd4a010665089664ecc9e8f01⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6587,0xdd584001c20c105e01ac0b8031,41,0xcc8208c20040d58160337430dc2258c3f096834b80f098052f4e378ccb18f031dee008077a993b1cba01084c0895c0e4424e44d602c72804199481f193d1e0265300078ce833542f6059719b8⟩,
⟨6588,0x1b7cd646a701e20e106082c014008003581840a204d01f00e006e020,44,0x2d8c0d0867e816031ba200473b1686274861d8818109520fe44d482516911a0630dc2258cc2187e12d06970d4715ae2314475835c1dfe65747490eb11d3c6544ca7194a1e063bdc0100ef5327664f4780994c⟩,
⟨6589,0xdeb6eab53820508c03f41e20e106082c014009804001ac0c203e01c00dc052020,36,0x285a3e4ca2596910d400d0c7b10c37053036dc2f40dc6012e0bf008901600b1e2b5c46288eb06b865747490eb11d3c6544597193d1e02008077a994c32a46538ca50f03⟩,
⟨6590,0xdbe04001fa0f107083701920bc05c02c014009904a024410e06b,14,0x80e96eb2a96436895b13a42d223bfcca8994e32943c0c9801023⟩,
⟨6591,0x334410007883841b80d806082f0160099048822810e01c,21,0xfcf27dc4f7cc3c945126104b14c42188131f8475c8ee05810cc4500898005f527264ca03329023⟩,
⟨6589,0x1bd6dd56a7040a14809804602000fd07883841820bc04881c00d606102680dc06201c,39,0x21907978071276a3718cdf82fe186e66f89941393337a108c2608eee118a23ac1ae195e1e083bdc0100ef513022570391094b12722cb8a011952329c652878194180cca64f4780994c⟩,
⟨6592,0x10007e83c81e20e807083301820bc05802a414c09d04c824010e061,17,0x10371ce249948b5124d310a48e0c54988f30d8463c864902926505008a0c14de⟩,
⟨711,0x4001c20c105e01ac0b8031,74,0xb128f621b8c65b85cf858f33804420c8f973e336a4454a8194de127e112ccde94181f183798c2b97d42fe85e8cc01980430025ffcc0281e133786550ca9195c337666e0cdc8ce833545008332903e15ae0d707758ef31dfe65747490eb11d3c6544ca7194a1e063bdc0100ef5327664f47808e5d00842f604c0895c0e44252c49c8b2e13580b1cca6000f⟩,
⟨711,0x2000e106081ac0b8031,29,0x19b133340f181bd044b02260568cc386650a0e3988a038bcc2c060b1c4a4072212b8008077a993b327a3c04ca6000f1cba01085ec0b2e⟩,
⟨4158,0x1baad4e04001f80f107083341740b00560280138091035818406000d,41,0x184917325f2cbe70c5e066a3cbc400975e2a063b409028c3730f661d88561040015c0f18777035c1dfe65787821951165c3bdc010193b327a3c04ca9194e32943c0c26090481dea3be4ca61300⟩,
⟨4268,0x11d07e01ac0c205c,9,0xbae1f18141cbda195d1d243ac474f0b2e⟩,
⟨4158,0x1baad4e04001f80f107082e81600ac050027012206b030813006000d,6,0x65e9954207c6570ca50f03⟩,
⟨4158,0x4001e20e106082f40d605c,31,0x2eb87c68de3207c112ccc3837502b442b033a01130cca5798a038bd017985498b018b0000403bd4c9d993d1e0265300078e5d00842f6059702c7⟩,
⟨6570,0x1bab07e01ac0c205c,4,0x175c3e346f18b2e⟩,
⟨6577,0x7e033010007e038418208103801ac0b801d,36,0xb1e436c78c95d806543e307b10dbd175c2aa87b4835c32ba3a487588e9e32a26538ca50f03327a66a82279987215819d072e804217b019e859700201dea3c04ca6000f⟩,
⟨6581,0xd3704602000fc07883a01a00cd058028013409104001f00d606101e00c004000d,38,0x1dc09ac24e441185020b240d401b6035508521f0c2004baa90892e7c5ad4aaf15571dfe2cb8c9e8f0130f6624cc3b18a730f06448c3d1040078c3bd4bf38f8c32ba3a487588e9e⟩,
⟨6581,0xdbe69b823010007e03c41a00cd058028013409104001f00d606101e00c004000d,21,0x2c610a42004a818ed0336a5f387c6195d1d243ac474f1951329c65287818b2e010002b80100ef5⟩,
⟨6584,0x1b7cd3704a01e20e903580c0048008,10,0x16308521002540c7681951329c65287818b2e⟩,
⟨6577,0x8003f01e20e106081ac0b801d,77,0x21a0da40ae04290f9310025d54844973e2d6a5578aab99b82fcc5f28be1185830aa614cc2c8de6336a66c8cd88cbd32246470c53988330f661e8c3c104026004bac0570080078c1924225844f06ea13340ad19870ce8044c33d0eeb1de63bfccae8e921d623a78c9d993d1e0200900100ef53298003c1638f2a21586548ca7194a1e066550cae19aa1cba01085ec0b2e⟩,
⟨6581,0x3645ac7cd108c41c20c105e026411801c,8,0x275c48d43311328272650083329892⟩,
⟨6585,0x10681c00d60690308064010005,9,0xc2132ec025c74f035c1d622cb8bd1982b⟩,
⟨6587,0x3f010007c83c81d00e105e02e014009d04c8230114087,6,0x91a91d72b8a4ed486d9328⟩,
⟨6588,0x3755a9c08003c41d00e106082f013208c03581a405201c,28,0x246a475c86d13a42cee30dc4320f2f3376647ccda932827263bb877f995e1e086538ca50f031dea3bdccae14020cca64f4780994c⟩,
⟨6589,0x26612503f00f206b02e0064010005,5,0x19b232ec3da45970e5d⟩,
⟨6593,0x11907e01ac0c205c,9,0xbae1f1866c8bd3995d1d243ac474f0b2e⟩,
⟨6594,0x9404001f80f1074038418206b02e00e005200d,53,0x29804341830be38649305c180c6108db71aa2025c173816000be66f4bd519b90edc163ccde02c605702b5c74f035c1d623bcc647994e32943c0cc9e8f0100480b1c795103e32b866a8cd899c11cba01085ec0b2e078c02ac04000ae00403bd4ca6000f⟩,
⟨6595,0x12907e01ac0c205c,13,0xde6175c61507c617c92f9c3bac779995d1d243ac474f0b2e⟩,
⟨6596,0x35381c108c03c41700b005482800d6061,16,0x12e163c61b90c923dc62f81ae0f031dfe2cb877b993d1e02008077a994c⟩,
⟨6597,0x353826612503f01e20e807082c01520980358170070008,29,0x11202cee377461b8f621b8c354404b99bd05ce018002f876e0b1e0d70ca8994e32943c0c597193d1e02008077a994c32b866a8ce08e5d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨6594,0x2000fc07883a01c20c1035817007000d,40,0x26ea4f7c73a92350cc248e0c4790c926506714a2119c429bc1f6040099c201000f1846288eb1dfe65240100ef5327464ec81f14020cca66c4c9e8f013298003cce099c31cba01085ec0b2e⟩,
⟨6598,0x2300d403c81d00b805802a4110087,4,0x22105cf88c7911b⟩,
⟨6599,0xd9169b82000f1074038417e0bc05c02c01520a004e82640d6061,24,0x1df25510932923526fa557caaf13ae1ce24268c4298a9338c6440c4790ca219240a49940eff329c65287818ef5⟩,
⟨6597,0x2000fc07883a01c20c10358170070028,69,0x70f304639b03628cc230006014350167d2d0c371868183a3197a41cc83c907f20de40e4b3b844b186e0be40458097338a1db82c799c728846710a6f07d810022314475835c1dfe65747490eb11d3c6544ca7194a1e06652477b80201dea64ec81f195732a86570cd514020cca66c4c9e8f013298003cce08e5d00842f6059719c2⟩,
⟨6589,0x2000fc07883a01c20c104c01ac0b8038,69,0xf8520e44bac1a1828504ee37986ee95d83052180cbcb18551aa230dc7b10c2133720ae06db8dbd1a5c176c6e3004f012e0240cde809205f804480b0076e0b1e2b5c46288eb1d3c0d707588eeb1de6323cca8994e32943c0cc9d82c71e546570cd50665336264f478099c1338639740210bd8165c67080b799c500403bd4ca6000f⟩,
⟨6600,0x3e01ec0e404001f80f107403841b00c9058026411a087,8,0x2a2c4994b2992692abc46848151677⟩,
⟨6600,0x1baad4e04a02000fc07883a01c20d806082f016009903581840700300148070018008,48,0xdb609cc257074408964f34cdf9374282857147b102c8186e6720cde02c61dfe65747490eb11d3c6544ca7194a1e062cb8c9d816f0040160477a85f523ae4ca0c68990832261988592144223b83bdc9c994020cca64f4780994c⟩,
⟨6600,0xdd56a7025010007e03c41d00e106c03041780b004c81ac0c203801800a403800c,23,0x420061b844b05fc0208ce41879310863442c0866206b83c0c0100ef532765008332993d1e0265302fa9393⟩,
⟨6601,0x1baad4e04a01c20d904c81ac060029,16,0x5900bf87978c37276a4e90777035c1e0665787820b2e02de008077a994c⟩,
⟨6589,0x10007e03c41d00e106081ac0b8038,52,0x21b430dcb550335249c3cbccde15c501c44df4225986b240e4bacc4298823390475c2c099c926504e4c2fa99bd02de6714ce10eee06b83c0c77f995e1e083bdc0100ef532760b1c81f19aa28041994cd8993d1e02653000799c31cba01085ec0b2e⟩,
⟨6577,0x8003f01e20e807083040d605c,28,0x21964ed44d6058f1ec420044f905c615522148cde9951329c65287818ef5335439740210bd8165c500833299b1327a3c04ca6000f⟩,
⟨6577,0x4001f80f107083040d605c,23,0x60061b88012d22540c76819b133866548cd51951329c652878180201dea65300078e5d00842f6059702c7⟩,
⟨6589,0x1baa08003c41d20e106081ac0b8029,68,0x6ea19d01e306652296414cc3d902325d664ac22595fb01d85adcb5516b31e982bf82810cbd0b1e2a6803881bd012e6124bfb17a52f5e5f2cbe617c918bc0cd417f0f69186e3cbcb4899542ebc6548cae0eee06b865787821951329c6528781993b327a3c0472e804217b00b1c81f19b110a42cb80b780201dea65300078ed0⟩,
⟨6589,0x8003c41d20e106081ac0b8029,37,0x3750ce819e8cdd12eb186e0200042058f08960600163009201c45f38bda1963337a3b401ae0f03327664f47808e5d00842f60163903e33622148597016f00403bd4ca6000f⟩,
⟨6586,0x375610007883841920c103581a00b8029,32,0x6ea19d033d19ba25d60200042058f08960b1804900e206b864ecc9e8f011cba01085ec02c7207c66c44290b2e02de008077a994c001e5ed0be71963⟩,
⟨6594,0x6eaf3a010007e83c41d00dc06c03401920bc05c02c014009904381ac0c205c,25,0x44b22b2661c33d06ba0d46199482586a00b0245c87f3901d2a962cb8010193b327a5ed0cb185f520545bac86d0eff⟩,
⟨6597,0x4700b80410100074022005,2,0xcc3867a⟩,
⟨6594,0x375610007883a01c20c906082640d605c,35,0x475c9be93280cca671423b0ef908965480a9d92eb33845c5086d13a427263bfc77b993b327a397481f19b12f6807e4cb18f0100403bd4ca6000f17b02cb80211677⟩,
⟨6586,0x1bab08003c41c20c10358170090029,60,0xd12183047e06490a780a6030102181a9e5f1cc14982d305c3084bd50db71b7a0b9ccbb02b83372013c02a009005f804483b7058f338466e861b8ad71ddc23ac74f035c1d623bcc6478f03327a3c040120e5d00842f601638f2a10a42cb80b780201dea653000799bd2f4e5f38bf39963⟩,
⟨5618,0x8e04402000f1070830414006b02e012403a018,36,0x336632f4c8919272be461ecc3d187720804c0097583c603480dd4219015a0ce8044c33d06891dfe6528781993d1e02008077a994c001e39740210bd8165c0b1c81f19b1⟩,
⟨6594,0xa604001e20e10608280132091035817009201c,28,0x187e078465e998b274e4ea89da8dc620a666fc975994a1e063bdc0100ef51cba01085ec0b2e207c5060332993d1e02653000799b1⟩,
⟨6600,0x22010007883841820a004e826412006b02e0124040008,42,0xb5b8cac332658f4cc59417274e4ea89da8e711b8c64a8c6d18c423ae6244c48188f33360f1813986ed1dee008077a82c7190a4e4ca0c19b1265012b8225993b327a3c04ca6000f1cba01085ec0b2e⟩,
⟨5618,0xdd584001e20e106081ac0b8029,28,0x8ec672022599c20cca57c82c7809705fc66e80fc98052f685e9cbcd196306b8008077a993b327a3c04ca6000f1cba01085ec0b2e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6586,0x3755a6e07e83c41c20c104c82400d606102480c005201c,26,0x331192b276a65dc7b10864332603b023b044b32a26538ca50f03165c008077a993b32a86570a0114180cca64f47809393⟩,
⟨6591,0x2000f1070830413206b02e012405201c,24,0x2f9a6010ce499c2337e4baccdd0ef51dee39740210bd8165c0b1c81f15f228045060332993d1e02653000799b1⟩,
⟨6594,0xd64053019806b0308170092005,5,0xc3f03c232f4ca50f03⟩,
⟨6591,0x100078838418206b02e012405201c,64,0x24740f189e98273095c3be422595202a764bacb82955e2c4a6444c8e1892325264a0c93192b32ee5adcb5519c21ec40cd4bcb97cb30005e90bd100970edc163ccdf82fe06b83bfcca8994e32943c0cc9d8e5d00842f6059702c7207c05bc0100ef5337a6550cae15f228045060332993d1e02653000799b1⟩,
⟨3480,0x37540e106c83240d605c02800e006002000c8044010005,27,0x132c0580d7904e63544bcb8ddd1b305e98bd217a12dbc3cbc149167d2cf65a186e30eee32bc3c10ca7194a1e0665702fa8112⟩,
⟨6602,0x10007c03c41d80e106081ac0b80500148070032011,47,0x65aca2883c61bfc09cc3879796304866e42f400e71ed204b47978eee32bc3c10ca8994e32943ca881f140228301994c9e8f01336259dc6cc02fa06b811d872e804217b030dccdf8f032be4214859702c700403bd4ca6000f⟩,
⟨6602,0x8003c41c20cd06081ac0b80500148070032011,26,0xc8e19282c4a65dcce50d9800403bd4ca602c710a466f4af90c37337e3c0c00784761cba01085ec0b2e05f40d70b5b99b1⟩,
⟨6603,0xf207403841a00c905e02ec1700a004e8264114087,6,0x9e9937423ae436899413a4⟩,
⟨6604,0x10007e83b01c20db067833417609d,8,0x278c64a8b6096992bd64f4caf61418⟩,
⟨6605,0x1baad6387f42000f107603a01b00d00678334192087,8,0x2e845900b53913332226338c949928⟩,
⟨6606,0x1baa0fe04001fa0f807883a01b80cf06683181780a604e82000d60580100064028008,13,0xf4e052a527c7a617422bf6505cca8994e32943c0c59716b7⟩,
⟨6602,0x4001e20e1066830416206b02e00a4038011,64,0x2cfe6734c9319ce33983da861087d2058c0ae0c1617cb226a5e906818292096c34f069719ca2d6e3a78758994e32940b1c795085202de6550cae15f2283066c423b0e5d00842f6017d035c0224163cce58ef92a7654805e78b2e2cee30dccdf8f0328041994cde903e1dee3bfcc9e8f0100403bd4ca6000f⟩,
⟨6604,0xd64053019806b0308170022005,5,0x4b403c232f4ca50f03⟩,
⟨6602,0x2000f1070833418206b02e00a4038011,39,0x509c9ea920027e057a0984140328844cd8a4995dd2bf6649cc6098923118643cc89955e2aac6728b5b8ef717b02cb881f19bd28045060332993d1e026530cd89677186e66fc781800f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<104 then (if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x7a00f001d803a007200e001b8036006a00d00198032006200c0017802e005a00b0015802a005200a00138026004a009001180220042008000f8e61003c007400e001b003400646f08018002e005800a801400260048008801033060038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xf201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba663c02e005b00b4016402c005700ac66e4cbb005500a8014c029005100a0013c027004d009865c8025804a009201200238046008a01100218041008000fc01f0d98 else 0x16c662405a80b4016602c805880b0015e02b805680ac0156666c05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d32dc0230045808a011202200438086010a021004180820102020003f807e00fa01f003d807a)) else (if page<4 then 0x1e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d23330034406800cf019c033406619c5330e032c06500c90190031c06300c5018865b406180c20182030005f80be017a02f005d80ba017202e005b8432 else (if page<5 then 0x25c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434086010b02140424084010733980418cc81984020a041008181020202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f2 else 0x2dc05b40b6016b02d405a40b4016702cc05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a181420282050009f813e027a04f009d813a027204e009b8136026a04d0099813202623490098012f))) else (if page<9 then (if page<7 then 0x35a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e334a05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f else (if page<8 then 0x3d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec19c203ae07580ea998b331a07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae else 0x45208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f266280fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb)) else (if page<11 then (if page<10 then 0x4d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e045a08b0115822a else 0x5480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200df414799ab051c0a34146028b05140a241440287050c0a14142028305040a04cb88280332809fc13f027d04f809eccba827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a) else (if page<12 then 0x5c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d533700b5016982d205a20b4016782ce059a0b3016582ca05920b2016302c505880b0c16102c105800afc15f02bd05780aec15d02b90570672015b82b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a5 else 0x6420c80cb9997432f20c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e5)))) else (if page<19 then (if page<16 then (if page<14 then 0x6c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c901918322 else (if page<15 then 0x7400e7c1cf039d07380e6c1cd03991bc82c301cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b18362 else 0x7c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a1)) else (if page<17 then 0x840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e1 else (if page<18 then 0x8b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304453368111022199b008841104cb20440087e10f821e043b087410e421c0437086c10d421a0433086210c0217842e085a10b0215842a1a6065a02148428084e1098212842408461088cb30421 else 0x3346124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fccbd047e08fa11f023d847a08f211e023b847608ea11d06f2847308e411c4238198c1c8411bc237199608da11b0235846a08d211a0233843d32fa1198232846408c6118823099ca08c0117c22f045d))) else (if page<22 then (if page<20 then 0x9a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c1254cce8494 else (if page<21 then 0xa26144828885100a1e1438286850c0a16142828485080a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d3 else 0xaa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a8514)) else (if page<24 then (if page<23 then 0xb2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b230415a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa8554 else 0xba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d399a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca0593) else (if page<25 then 0xc221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d2 else 0x337e66e8327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a18503098612))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0x32f0660434506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d0679335819e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca19903318662336a1984330065f0cbc197432e065b0cb4196432c06570cac195432a06530ca4194432819bc else (if page<28 then 0xd901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a1334c1a8034f869e0d3a1a7034d869a0d321a60cd006970d2c1a5434a06930d241a44348068f0d1c1a34346068b else 0xe081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f132d21bc037786ee33261bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b84370198833521b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c9)) else (if page<30 then 0xe861d083a087400e7e1cf8cd0999f0e7a1cf039d873a0e721ce039b87360e6a1ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c3830705 else (if page<31 then 0xf061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a28744 else 0xf861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c28784))) else (if page<35 then (if page<33 then 0x1006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c4 else (if page<34 then 0x10842104420083f107c20f441e083b107420e441c0837339220d841a8834106620c84188830105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e20184028804 else 0x10fe21f843e887c10f621e843c887810ee21d843a887410e621c843895f2337a21c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130cd4084b109421244240847108c21144220843)) else (if page<37 then (if page<36 then 0x117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e22184428884110622084408880 else 0x11fc23f447e08fb11f423e447c08f711ec23d4cd788f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0) else (if page<38 then 0x12705700a3702b6126e24d849a96ed126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b199e3338245448a091312242444488090f121c2434486090b121424244840907120c241448209031204240448008ff else 0x12e825cc4b9097112e025bc4b7096d331c25b04b5896a058e25a44b4096712cc25944b2096312c466684b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a499951290251c4a309451288250c4a10941128024fc49f093d127824ec49d0939)))) else (if page<45 then (if page<42 then (if page<40 then 0x136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb0975 else (if page<41 then 0x13e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5 else 0x146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f5)) else (if page<43 then 0x14e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298e4b14a429445280a4f149c29345260a4b149429245240a47148c29145220a431a8c659c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35 else (if page<44 then 0x15622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a72 else 0x15e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab2))) else (if page<48 then (if page<46 then 0x16622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a05945858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af2 else (if page<47 then 0x16e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b32 else 0x17622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b72)) else (if page<50 then (if page<49 then 0x17e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb2 else 0x186230c06178c2e185a30b0615997e185430a46140c27184c30946120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf3) else (if page<51 then 0x18e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c413322310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32 else 0x195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b330c65fc64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c71)))))) else (if page<78 then (if page<65 then (if page<58 then (if page<55 then (if page<53 then 0x19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf else (if page<54 then 0x1a5c34b46960d2b1a5434a46940d271a4c34946918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d0232ca34046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef else 0x1ae035bc6b70d6d1ad835ac6b50d691ad065c06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d31)) else (if page<56 then 0x1b6036bc6d70dad1b5836ac7228daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b32365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d71 else (if page<57 then 0x1bd237a06f38de6001e0108cd8903e1bc6141ccd90de23354670c85619c11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db1 else 0x1c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e1817ba385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380ccb50e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea))) else (if page<61 then (if page<59 then 0x1ccc39947320e633388671ccdb99b61cc4398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307250e491c90391c7230e443332390c7208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e28 else (if page<60 then 0x1d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda67007360e6b1cd439a47340e67 else 0x1dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd335c3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea6)) else (if page<63 then (if page<62 then 0x1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be439a0ef833243bdc77b19be1dea3bd07798ef21de23bc0cc014501dde665c7770eed1dd83bac7750ee91dd03b9c7730ee5 else 0x1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f) else (if page<64 then 0x1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec255307b00f5f else 0x1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee8cbd8fb91f703edc7db19851f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e)))) else (if page<71 then (if page<68 then (if page<66 then 0x2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff338c3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc else (if page<67 then 0x20b4416482c105720ac415482a105220a24140827904e209a4130825904a209241208239046208a411082190422082410081f903d207840ec81d1039207065bc81b10352068672c8199032206240c0cdd902f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b else 0x212e425884a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f212a41f883e907c20f641e883c9078334841dc83b107520e841cc839107120e041bc837105320da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba4170cd1105b)) else (if page<69 then 0x21b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098 else (if page<70 then 0x222e445888a90372228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d9 else 0x22ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118))) else (if page<74 then (if page<72 then 0x2330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac9158 else (if page<73 then 0x23b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd1199 else 0x242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f0996c23c0477c8ef11dd23b8476c8ed11d9)) else (if page<76 then (if page<75 then 0x24ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c65ac91e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218 else 0x252a4a5094992921a5e4a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c1257) else (if page<77 then 0x25aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296 else 0x262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d6))))) else (if page<91 then (if page<84 then (if page<81 then (if page<79 then 0x26a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133933044ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316 else (if page<80 then 0x27284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab1355 else 0x27a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb1395)) else (if page<82 then 0x2828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d5 else (if page<83 then 0x28aa5150a29945228a2513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b1415 else 0x292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b9456))) else (if page<87 then (if page<85 then 0x29ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497 else (if page<86 then 0x2a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d7 else 0x2aac5554aaa15532aa45544aa8154f2a9c5534aa599b32a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c1517)) else (if page<89 then (if page<88 then 0x335a5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac1557 else 0x2baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b8256fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565ccbe1596) else (if page<90 then 0x2c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d6 else 0x2caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c4265dcb10161f2c3c5874b0e161b2c345864b0c1617)))) else (if page<97 then (if page<94 then (if page<92 then 0x2d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b9656 else (if page<93 then 0x2daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b9696 else 0x2e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d6)) else (if page<95 then 0x2eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c1717 else (if page<96 then 0x2f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac1757 else 0x2fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc1797))) else (if page<100 then (if page<98 then 0x302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d7 else (if page<99 then 0x30ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817 else 0x312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c1857)) else (if page<102 then (if page<101 then 0x31ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897 else 0x322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d7) else (if page<103 then 0x32ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917 else 0x196332c46584cb0195f32bc6574cae195b32b46564cac1957))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 13, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank49700]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6605) : wantedMask i=outRhs i := by
  by_cases hh52 : i<3328
  · by_cases hh26 : i<1664
    · by_cases hh13 : i<832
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
          · by_cases hh11 : i<704
            · by_cases hh10 : i<640
              · have h := outPg576 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg640 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases hh12 : i<768
              · have h := outPg704 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := outPg768 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
      · by_cases hh19 : i<1216
        · by_cases hh16 : i<1024
          · by_cases hh14 : i<896
            · have h := outPg832 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · by_cases hh15 : i<960
              · have h := outPg896 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := outPg960 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
          · by_cases hh17 : i<1088
            · have h := outPg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · by_cases hh18 : i<1152
              · have h := outPg1088 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · have h := outPg1152 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
        · by_cases hh22 : i<1408
          · by_cases hh20 : i<1280
            · have h := outPg1216 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · by_cases hh21 : i<1344
              · have h := outPg1280 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := outPg1344 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases hh24 : i<1536
            · by_cases hh23 : i<1472
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := outPg1472 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
            · by_cases hh25 : i<1600
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
    · by_cases hh39 : i<2496
      · by_cases hh32 : i<2048
        · by_cases hh29 : i<1856
          · by_cases hh27 : i<1728
            · have h := outPg1664 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · by_cases hh28 : i<1792
              · have h := outPg1728 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := outPg1792 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
          · by_cases hh30 : i<1920
            · have h := outPg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · by_cases hh31 : i<1984
              · have h := outPg1920 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := outPg1984 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
        · by_cases hh35 : i<2240
          · by_cases hh33 : i<2112
            · have h := outPg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · by_cases hh34 : i<2176
              · have h := outPg2112 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := outPg2176 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
          · by_cases hh37 : i<2368
            · by_cases hh36 : i<2304
              · have h := outPg2240 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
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
      · by_cases hh45 : i<2880
        · by_cases hh42 : i<2688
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
        · by_cases hh48 : i<3072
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
          · by_cases hh50 : i<3200
            · by_cases hh49 : i<3136
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases hh51 : i<3264
              · have h := outPg3200 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := outPg3264 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
  · by_cases hh78 : i<4992
    · by_cases hh65 : i<4160
      · by_cases hh58 : i<3712
        · by_cases hh55 : i<3520
          · by_cases hh53 : i<3392
            · have h := outPg3328 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · by_cases hh54 : i<3456
              · have h := outPg3392 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := outPg3456 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
          · by_cases hh56 : i<3584
            · have h := outPg3520 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · by_cases hh57 : i<3648
              · have h := outPg3584 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := outPg3648 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
        · by_cases hh61 : i<3904
          · by_cases hh59 : i<3776
            · have h := outPg3712 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · by_cases hh60 : i<3840
              · have h := outPg3776 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
          · by_cases hh63 : i<4032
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
              · have h := outPg4096 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
      · by_cases hh71 : i<4544
        · by_cases hh68 : i<4352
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
        · by_cases hh74 : i<4736
          · by_cases hh72 : i<4608
            · have h := outPg4544 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · by_cases hh73 : i<4672
              · have h := outPg4608 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := outPg4672 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
          · by_cases hh76 : i<4864
            · by_cases hh75 : i<4800
              · have h := outPg4736 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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
    · by_cases hh91 : i<5824
      · by_cases hh84 : i<5376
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
          · by_cases hh89 : i<5696
            · by_cases hh88 : i<5632
              · have h := outPg5568 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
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
      · by_cases hh97 : i<6208
        · by_cases hh94 : i<6016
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
        · by_cases hh100 : i<6400
          · by_cases hh98 : i<6272
            · have h := outPg6208 ⟨i-6208,by omega⟩
              rw [show 6208+(i-6208)=i by omega] at h
              exact h
            · by_cases hh99 : i<6336
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
          · by_cases hh102 : i<6528
            · by_cases hh101 : i<6464
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases hh103 : i<6592
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6500, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank49135) j)) : ∀ i<6605, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
